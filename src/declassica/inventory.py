from __future__ import annotations

import re
from dataclasses import dataclass
from enum import Enum
from pathlib import Path

from .graph import DeclarationId


class EvidenceStatus(str, Enum):
    SUPPORTED = "supported"
    PARTIAL = "partial"
    UNSUPPORTED = "unsupported"


class SettingKind(str, Enum):
    REQUIRE_IMPORT = "require_import"
    REQUIRE_EXPORT = "require_export"
    IMPORT = "import"
    EXPORT = "export"
    SET_OPTION = "set_option"
    UNSET_OPTION = "unset_option"
    ARGUMENTS = "arguments"
    HINT = "hint"
    INSTANCE = "instance"
    CLASS_REGISTRATION = "class_registration"
    SCOPE = "scope"
    NOTATION = "notation"
    REGISTER = "register"


@dataclass(frozen=True)
class SourceSpan:
    path: Path
    start: int
    end: int
    line: int
    column: int


@dataclass(frozen=True)
class PublicDeclaration:
    id: DeclarationId
    kind: str
    span: SourceSpan
    header: str
    module_path: tuple[str, ...]
    module_type_path: tuple[str, ...]
    section_path: tuple[str, ...]
    section_variables: tuple[str, ...]
    universe_binders: tuple[str, ...]
    opacity: str


@dataclass(frozen=True)
class PublicSetting:
    kind: SettingKind
    text: str
    span: SourceSpan


@dataclass(frozen=True)
class SourceInventory:
    logical_module: str
    declarations: tuple[PublicDeclaration, ...]
    settings: tuple[PublicSetting, ...]
    typed_ast: EvidenceStatus = EvidenceStatus.UNSUPPORTED
    opaque_proof_bodies: EvidenceStatus = EvidenceStatus.UNSUPPORTED
    source_spans: EvidenceStatus = EvidenceStatus.SUPPORTED
    section_contexts: EvidenceStatus = EvidenceStatus.PARTIAL


DECLARATION_LINE = re.compile(
    r"^\s*(?:(?:Polymorphic|Monomorphic|Local|Global)\s+)*"
    r"(Definition|Theorem|Lemma|Fact|Remark|Corollary|Proposition|Example|"
    r"Inductive|CoInductive|Fixpoint|CoFixpoint|Record|Class|Instance|Parameter|Axiom)\s+"
    r"([A-Za-z_][A-Za-z0-9_']*)(?![A-Za-z0-9_'])"
)
SECTION_LINE = re.compile(r"^\s*Section\s+([A-Za-z_][A-Za-z0-9_']*)\s*\.")
MODULE_TYPE_LINE = re.compile(
    r"^\s*Module\s+Type\s+([A-Za-z_][A-Za-z0-9_']*)\b"
)
MODULE_LINE = re.compile(
    r"^\s*Module\s+(?!Type\b)([A-Za-z_][A-Za-z0-9_']*)\b"
)
END_LINE = re.compile(r"^\s*End\s+([A-Za-z_][A-Za-z0-9_']*)\s*\.")
UNIVERSE_LINE = re.compile(r"^\s*Universe(?:s)?\s+([^.]*)\.")
VARIABLE_LINE = re.compile(r"^\s*(?:Context|Variable|Variables)\s+(.+)\.")


def _without_comments(text: str) -> str:
    """Blank nested comments while preserving every source offset."""
    result = list(text)
    depth = 0
    index = 0
    while index < len(text):
        pair = text[index : index + 2]
        if pair == "(*":
            depth += 1
            result[index : index + 2] = "  "
            index += 2
            continue
        if pair == "*)" and depth:
            depth -= 1
            result[index : index + 2] = "  "
            index += 2
            continue
        if depth and text[index] != "\n":
            result[index] = " "
        index += 1
    return "".join(result)


def _span(path: Path, text: str, start: int, end: int) -> SourceSpan:
    line_start = text.rfind("\n", 0, start) + 1
    return SourceSpan(
        path=path,
        start=start,
        end=end,
        line=text.count("\n", 0, start) + 1,
        column=start - line_start + 1,
    )


def _setting_kind(line: str) -> SettingKind | None:
    stripped = line.strip()
    prefixless = re.sub(r"^#\[[^]]+\]\s*", "", stripped)
    prefixless = re.sub(r"^(?:Local|Global)\s+", "", prefixless)
    if re.match(r"^(?:From\s+\S+\s+)?Require\s+Import\b", prefixless):
        return SettingKind.REQUIRE_IMPORT
    if re.match(r"^(?:From\s+\S+\s+)?Require\s+Export\b", prefixless):
        return SettingKind.REQUIRE_EXPORT
    if prefixless.startswith("Import "):
        return SettingKind.IMPORT
    if prefixless.startswith("Export "):
        return SettingKind.EXPORT
    if prefixless.startswith("Set "):
        return SettingKind.SET_OPTION
    if prefixless.startswith("Unset "):
        return SettingKind.UNSET_OPTION
    if prefixless.startswith("Arguments "):
        return SettingKind.ARGUMENTS
    if prefixless.startswith("Hint "):
        return SettingKind.HINT
    if prefixless.startswith(("Instance ", "Existing Instance ")):
        return SettingKind.INSTANCE
    if prefixless.startswith("Existing Class "):
        return SettingKind.CLASS_REGISTRATION
    if prefixless.startswith(("Declare Scope ", "Open Scope ", "Close Scope ")):
        return SettingKind.SCOPE
    if prefixless.startswith(("Notation ", "Infix ")):
        return SettingKind.NOTATION
    if prefixless.startswith("Register "):
        return SettingKind.REGISTER
    return None


def _binder_names(body: str) -> tuple[str, ...]:
    names: list[str] = []
    for group in re.findall(r"[({[]\s*([^:)}\]]+)\s*:", body):
        names.extend(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", group))
    if not names:
        before_type = body.split(":", 1)[0]
        names.extend(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", before_type))
    return tuple(names)


def _top_level_assignment(text: str) -> bool | None:
    """Find a declaration body :=, ignoring nested Ltac/type expressions.

    An unbalanced fragment is inconclusive; the later AST/inventory check must
    reject it rather than treating it as a proof header.
    """
    stack: list[str] = []
    quoted = False
    escaped = False
    closing = {"(": ")", "[": "]", "{": "}"}
    for index, char in enumerate(text):
        if quoted:
            if escaped:
                escaped = False
            elif char == "\\":
                escaped = True
            elif char == '"':
                quoted = False
            continue
        if char == '"':
            quoted = True
        elif char in closing:
            stack.append(closing[char])
        elif char in ")]}":
            if not stack or stack.pop() != char:
                return None
        elif char == ":" and text[index:index + 2] == ":=" and not stack:
            return True
    return None if quoted or stack else False


def inventory_source(path: Path, logical_module: str) -> SourceInventory:
    text = path.read_text()
    clean = _without_comments(text)
    declarations: list[PublicDeclaration] = []
    settings: list[PublicSetting] = []
    module_path: list[str] = []
    module_type_path: list[str] = []
    section_path: list[str] = []
    section_variables: list[str] = []
    universes: list[str] = []
    # kind, name, previous variable count, previous universe count
    frames: list[tuple[str, str, int, int]] = []

    offset = 0
    for clean_line, original_line in zip(
        clean.splitlines(keepends=True), text.splitlines(keepends=True), strict=True
    ):
        line_end = offset + len(original_line.rstrip("\r\n"))
        setting_kind = _setting_kind(clean_line)
        if setting_kind is not None:
            settings.append(
                PublicSetting(
                    kind=setting_kind,
                    text=original_line.strip(),
                    span=_span(path, text, offset, line_end),
                )
            )

        match = SECTION_LINE.match(clean_line)
        if match:
            name = match.group(1)
            frames.append(("section", name, len(section_variables), len(universes)))
            section_path.append(name)
            offset += len(original_line)
            continue
        match = MODULE_TYPE_LINE.match(clean_line)
        if match:
            name = match.group(1)
            frames.append(("module_type", name, len(section_variables), len(universes)))
            module_type_path.append(name)
            offset += len(original_line)
            continue
        match = MODULE_LINE.match(clean_line)
        if match:
            name = match.group(1)
            frames.append(("module", name, len(section_variables), len(universes)))
            module_path.append(name)
            offset += len(original_line)
            continue
        match = END_LINE.match(clean_line)
        if match and frames:
            kind, name, variables_at_entry, universes_at_entry = frames.pop()
            if name == match.group(1):
                if kind == "section":
                    section_path.pop()
                elif kind == "module":
                    module_path.pop()
                else:
                    module_type_path.pop()
                del section_variables[variables_at_entry:]
                del universes[universes_at_entry:]
            offset += len(original_line)
            continue
        match = UNIVERSE_LINE.match(clean_line)
        if match:
            universes.extend(
                re.findall(r"[A-Za-z_][A-Za-z0-9_']*", match.group(1))
            )
        match = VARIABLE_LINE.match(clean_line)
        if match and section_path:
            for name in _binder_names(match.group(1)):
                if name not in section_variables:
                    section_variables.append(name)

        match = DECLARATION_LINE.match(clean_line)
        if match:
            kind, name = match.groups()
            owner = ".".join((logical_module, *module_type_path, *module_path))
            declaration_start = offset + match.start()
            tail = clean[declaration_start:]
            command_end = re.search(r"\.(?=\s*(?:\n|$))", tail)
            header_end = (
                declaration_start + command_end.end() if command_end else line_end
            )
            proof_start = re.search(r"\bProof\s*\.", tail)
            if proof_start and declaration_start + proof_start.start() < header_end:
                header_end = declaration_start + proof_start.start()
            next_command = re.search(r"\b(Qed|Defined|Admitted|Abort)\s*\.", tail)
            opacity = "transparent"
            declaration_end = line_end
            # A Definition with a ProveBody is a proof declaration. The AST
            # span and the actual kernel object are checked separately before
            # native materialization; this scanner only supplies an inventory
            # boundary to compare against them. An inline := body remains a
            # transparent definition even when a later proof has a Qed.
            proof_definition = (
                kind == "Definition"
                and proof_start is not None
                and _top_level_assignment(tail[: proof_start.start()]) is False
            )
            if proof_definition or kind in {
                "Theorem",
                "Lemma",
                "Fact",
                "Remark",
                "Corollary",
                "Proposition",
                "Example",
            }:
                if next_command and (
                    not proof_definition or next_command.start() > proof_start.start()
                ):
                    closing = next_command.group(1)
                    opacity = "opaque" if closing == "Qed" else "transparent"
                    declaration_end = offset + next_command.end()
                else:
                    opacity = "unknown"
            elif kind in {"Parameter", "Axiom"}:
                opacity = "abstract"
            declarations.append(
                PublicDeclaration(
                    id=DeclarationId(owner, name),
                    kind=kind,
                    span=_span(path, text, declaration_start, declaration_end),
                    header=text[declaration_start:header_end].strip(),
                    module_path=tuple(module_path),
                    module_type_path=tuple(module_type_path),
                    section_path=tuple(section_path),
                    section_variables=tuple(section_variables),
                    universe_binders=tuple(universes),
                    opacity=opacity,
                )
            )
        offset += len(original_line)

    return SourceInventory(
        logical_module=logical_module,
        declarations=tuple(declarations),
        settings=tuple(settings),
    )

