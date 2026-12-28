"""Portable restricted kernel trees and parser-bound proof replacement."""

from __future__ import annotations

from dataclasses import dataclass, field
import json
import re

from .native_protocol import MAX_TERM, canonical, digest


NATIVE_CODEC = "native-term-v2"


class MaterializationError(ValueError):
    pass


def qualified_name(value: str) -> str:
    if not value or len(value) > 512:
        raise MaterializationError("NATIVE_IDENTIFIER")
    if not all(part and part[0] != "'" and part.replace("'", "_").isidentifier()
               for part in value.split(".")):
        raise MaterializationError("NATIVE_IDENTIFIER")
    return value


def _name_hex(value) -> str:
    if type(value) is not str or not re.fullmatch(r"(?:[0-9a-f]{2})+", value):
        raise MaterializationError("NATIVE_IDENTIFIER_ENCODING")
    return qualified_name(bytes.fromhex(value).decode("utf-8"))


@dataclass(frozen=True)
class Reference:
    kind: str
    user: str
    canonical: str
    indexes: tuple[int, ...] = ()


@dataclass(frozen=True)
class NativeTerm:
    tree: tuple
    references: frozenset[Reference]
    gallina: str
    codec: str
    raw_tree: tuple | None = field(default=None, compare=False, repr=False)

    @property
    def sha256(self) -> str:
        return digest(canonical(self.tree if self.codec == "native-term-v1"
                                else [self.codec, self.tree]))


@dataclass(frozen=True)
class NativeDeclaration:
    user: str
    canonical: str
    public_type: NativeTerm
    body_type: NativeTerm
    body: NativeTerm
    constraints: tuple = ()


def _level(raw):
    if type(raw) is not list or not raw:
        raise MaterializationError("NATIVE_UNIVERSE_LEVEL")
    if raw == ["set"]:
        return ("set",)
    if len(raw) == 4 and raw[0] == "global":
        if (type(raw[1]) is not str or type(raw[2]) is not str
                or not re.fullmatch(r"(?:[0-9a-f]{2})+", raw[1])
                or not re.fullmatch(r"(?:[0-9a-f]{2})*", raw[2])):
            raise MaterializationError("NATIVE_UNIVERSE_LEVEL")
        try:
            library = bytes.fromhex(raw[1]).decode("utf-8")
            process = bytes.fromhex(raw[2]).decode("utf-8")
        except (ValueError, UnicodeError) as error:
            raise MaterializationError("NATIVE_UNIVERSE_LEVEL") from error
        if (not library or len(library) > 512 or len(process) > 512
                or type(raw[3]) is not int or not 0 <= raw[3] <= 65535):
            raise MaterializationError("NATIVE_UNIVERSE_LEVEL")
        return ("global", library, process, raw[3])
    raise MaterializationError("NATIVE_UNIVERSE_LEVEL")


def decode_term(tree: list, *, codec: str = "native-term-v1",
                initial_scope: tuple[str, ...] = (),
                named_scope: tuple[str, ...] = ()) -> NativeTerm:
    if codec not in {"native-term-v1", NATIVE_CODEC}:
        raise MaterializationError("NATIVE_TERM_SCHEMA")
    if any(not name.isidentifier() or "." in name for name in initial_scope):
        raise MaterializationError("NATIVE_SECTION_BINDER")
    if (len(named_scope) != len(set(named_scope))
            or any(not name or name[0] == "'" or "." in name
                   or not name.replace("'", "_").isidentifier()
                   for name in named_scope)):
        raise MaterializationError("NATIVE_NAMED_BINDER")
    references: set[Reference] = set()
    fuel = 120000

    def int_value(item, minimum=0):
        if type(item) is not int or not minimum <= item <= 65535:
            raise MaterializationError("NATIVE_INTEGER")
        return item

    def relevant(value):
        if type(value) is not int or value != 1:
            raise MaterializationError("NATIVE_RELEVANCE")
        return 1

    def presentation(raw, prefix):
        if type(raw) is not str or not re.fullmatch(r"(?:[0-9a-f]{2})+", raw):
            raise MaterializationError("NATIVE_UNIVERSE_PRESENTATION")
        try:
            result = bytes.fromhex(raw).decode("utf-8")
        except UnicodeError as error:
            raise MaterializationError("NATIVE_UNIVERSE_PRESENTATION") from error
        if (len(result) > 2048 or not result.startswith(prefix)
                or not re.fullmatch(r"[A-Za-z0-9_.'@{}(),+ ]+", result)):
            raise MaterializationError("NATIVE_UNIVERSE_PRESENTATION")
        return result

    def instance(raw):
        if (type(raw) is not list or len(raw) != 3
                or type(raw[0]) is not list or type(raw[1]) is not list):
            raise MaterializationError("NATIVE_UNIVERSE_INSTANCE")
        qualities = []
        for quality in raw[0]:
            if quality not in ("prop", "sprop", "type"):
                raise MaterializationError("NATIVE_UNIVERSE_QUALITY")
            qualities.append(quality)
        levels = tuple(_level(item) for item in raw[1])
        if not qualities and not levels and raw[2] == "":
            return (tuple(), tuple(), ""), ""
        if not qualities and not levels:
            raise MaterializationError("NATIVE_UNIVERSE_INSTANCE")
        written = presentation(raw[2], "@{")
        if not written.endswith("}"):
            raise MaterializationError("NATIVE_UNIVERSE_PRESENTATION")
        return (tuple(qualities), levels, written), written

    def binder_name(scope):
        index = len(scope)
        while f"d{index}" in scope or f"d{index}" in named_scope:
            index += 1
        return f"d{index}"

    def binders(items, scope):
        names = []
        for item in items:
            relevant(item)
            name = binder_name(scope)
            names.append(name)
            scope = (*scope, name)
        return tuple(names)

    def go(raw, scope, depth=0):
        nonlocal fuel
        fuel -= 1
        if fuel < 0 or depth > 256:
            raise MaterializationError("NATIVE_TERM_BUDGET")
        def child(value, bind=()):
            return go(value, (*scope, *bind), depth + 1)

        if type(raw) is not list or not raw or type(raw[0]) is not str:
            raise MaterializationError("NATIVE_NODE")
        tag, *args = raw
        if tag in {"prop", "set"} and not args:
            return (tag,), tag.capitalize()
        if codec == NATIVE_CODEC and tag == "type" and len(args) == 2:
            if type(args[0]) is not list or not args[0]:
                raise MaterializationError("NATIVE_UNIVERSE")
            expressions = []
            for expression in args[0]:
                if type(expression) is not list or len(expression) != 2:
                    raise MaterializationError("NATIVE_UNIVERSE")
                expressions.append((_level(expression[0]), int_value(expression[1])))
            written = presentation(args[1], "Type@{")
            if not written.endswith("}"):
                raise MaterializationError("NATIVE_UNIVERSE_PRESENTATION")
            return (tag, tuple(expressions), written), written
        if tag == "rel" and len(args) == 1:
            index = int_value(args[0], 1)
            if index > len(scope):
                raise MaterializationError("NATIVE_OPEN_TERM")
            return (tag, index), scope[-index]
        if tag == "var" and len(args) == 1 and named_scope:
            name = _name_hex(args[0])
            if name not in named_scope:
                raise MaterializationError("NATIVE_OPEN_NAMED_TERM")
            return (tag, name), name
        ref_length = {"const": 2, "ind": 3, "ctor": 4}[tag] if tag in {"const", "ind", "ctor"} else None
        if ref_length is not None and len(args) == ref_length + (codec == NATIVE_CODEC):
            name, canonical_name = map(_name_hex, args[:2])
            indexes = tuple(map(int_value, args[2:ref_length]))
            references.add(Reference(tag, name, canonical_name, indexes))
            if codec == NATIVE_CODEC:
                inst, written = instance(args[-1])
                return (tag, name, canonical_name, *indexes, inst), "(@" + name + written + ")"
            return (tag, name, canonical_name, *indexes), "(@" + name + ")"
        if tag in {"prod", "lambda", "let"} and len(args) == (4 if tag == "let" else 3):
            rel = relevant(args[0])
            typ_raw, body_raw = args[-2:]
            typ, typ_text = child(typ_raw)
            name = binder_name(scope)
            body, body_text = child(body_raw, (name,))
            if tag == "let":
                value, value_text = child(args[1])
                return (tag, rel, value, typ, body), f"(let {name} : {typ_text} := {value_text} in {body_text})"
            operator, delimiter = ("forall", ",") if tag == "prod" else ("fun", "=>")
            return (tag, rel, typ, body), f"({operator} ({name} : {typ_text}) {delimiter} {body_text})"
        if tag == "app" and len(args) == 2 and type(args[1]) is list and args[1]:
            fn, fn_text = child(args[0])
            children = [child(part) for part in args[1]]
            if fn[0] in {"const", "ind", "ctor"}:
                fn_text = fn_text[1:-1]
            return (tag, fn, tuple(node for node, _ in children)), "(" + " ".join(
                [fn_text, *(written for _, written in children)]
            ) + ")"
        if tag == "cast" and len(args) == (3 if codec == NATIVE_CODEC else 2):
            if codec == NATIVE_CODEC:
                kind, value_raw, typ_raw = args
                symbol = {"default": ":", "vm": "<:", "native": "<<:"}.get(kind)
                if symbol is None:
                    raise MaterializationError("NATIVE_CAST_KIND")
            else:
                kind, symbol, value_raw, typ_raw = "default", ":", *args
            value, value_text = child(value_raw)
            typ, typ_text = child(typ_raw)
            if codec == NATIVE_CODEC:
                return (tag, kind, value, typ), f"({value_text} {symbol} {typ_text})"
            return (tag, value, typ), f"({value_text} {symbol} {typ_text})"
        if tag == "fix" and len(args) == 4:
            recursive = int_value(args[0])
            rel = relevant(args[1])
            typ_raw, body_raw = args[2:]
            fix_index = len(scope)
            while f"f{fix_index}" in scope or f"f{fix_index}" in named_scope:
                fix_index += 1
            fix_name = f"f{fix_index}"
            typ, _ = child(typ_raw)
            body, _ = child(body_raw, (fix_name,))
            type_scope = scope
            body_scope = (*scope, fix_name)
            parameters = []
            for i in range(recursive + 1):
                if typ_raw[0] != "prod" or body_raw[0] != "lambda":
                    raise MaterializationError("NATIVE_FIX_TELESCOPE")
                name = binder_name(body_scope)
                _, parameter_type = go(typ_raw[2], type_scope, depth + i + 2)
                parameters.append(f"({name} : {parameter_type})")
                type_scope = (*type_scope, name)
                body_scope = (*body_scope, name)
                typ_raw, body_raw = typ_raw[3], body_raw[3]
            _, result_type = go(typ_raw, type_scope, depth + recursive + 2)
            _, result_body = go(body_raw, body_scope, depth + recursive + 2)
            parameters_text = " ".join(parameters)
            return (tag, recursive, rel, typ, body), (
                f"(fix {fix_name} {parameters_text} {{struct {name}}} "
                f": {result_type} := {result_body})"
            )
        if tag == "case" and len(args) == (12 if codec == NATIVE_CODEC else 11):
            name, canon = map(_name_hex, args[:2])
            index, npar = map(int_value, args[2:4])
            parameters, ret, rel, predicate, scrutinee, branches, counts = args[4:11]
            inst, inst_text = instance(args[11]) if codec == NATIVE_CODEC else (None, "")
            if any(type(x) is not list for x in (parameters, ret, branches, counts)):
                raise MaterializationError("NATIVE_CASE_FIELDS")
            if len(parameters) != npar or not ret or len(counts) != len(branches):
                raise MaterializationError("NATIVE_CASE_ARITY")
            references.add(Reference("ind", name, canon, (index,)))
            named = binders(ret, scope)
            params = tuple(child(part)[0] for part in parameters)
            pred, pred_text = child(predicate, named)
            scrut, scrut_text = child(scrutinee)
            rows, clauses = [], []
            for num, (branch, decl_count) in enumerate(zip(branches, counts, strict=True), start=1):
                if type(branch) is not list or len(branch) != 3 or type(branch[1]) is not list:
                    raise MaterializationError("NATIVE_CASE_BRANCH")
                constructor, bindings, body = branch
                ctor = _name_hex(constructor)
                references.add(Reference("ctor", ctor, canon, (index, num)))
                if int_value(decl_count) != len(bindings):
                    raise MaterializationError("NATIVE_CASE_BRANCH_ARITY")
                variables = binders(bindings, scope)
                pattern = " ".join(("@"+ctor, *("_",)*npar, *variables))
                branch_body, branch_text = child(body, variables)
                rows.append((ctor, tuple(bindings), branch_body))
                clauses.append(f"| {pattern} => {branch_text}")
            index_pattern = ""
            if len(named) > 1:
                # Kernel predicate binders are the indices followed by the scrutinee.
                patterns = " ".join(("_",) * npar + named[:-1])
                index_pattern = f" in @{name}{inst_text} {patterns}"
            semantic = (tag, name, canon, index, npar, params, tuple(ret), relevant(rel), pred,
                        scrut, tuple(rows), tuple(counts))
            if codec == NATIVE_CODEC:
                semantic = (*semantic, inst)
            return semantic, (
                f"(match {scrut_text} as {named[-1]}{index_pattern} return {pred_text} with "
                + " ".join(clauses) + " end)"
            )
        raise MaterializationError("NATIVE_TERM_SHAPE")

    semantic, gallina = go(tree, initial_scope)
    if len(gallina.encode("utf-8")) > MAX_TERM:
        raise MaterializationError("NATIVE_RENDER_LIMIT")
    def freeze(value):
        return tuple(map(freeze, value)) if type(value) is list else value
    return NativeTerm(semantic, frozenset(references), gallina, codec, freeze(tree))


def read_declaration(log: str, label: str, *, codec: str = NATIVE_CODEC) -> NativeDeclaration:
    prefix = f"DECLASSICA_NATIVE_TERM {label} "
    encoded = [line[len(prefix):] for line in log.splitlines() if line.startswith(prefix)]
    if len(encoded) != 1 or len(encoded[0]) > MAX_TERM:
        raise MaterializationError("NATIVE_TERM_RECORD")
    try:
        record = json.loads(encoded[0])
        expected_length = 7 if codec == NATIVE_CODEC else 6
        if type(record) is not list or len(record) != expected_length or record[0] != codec:
            raise MaterializationError("NATIVE_TERM_SCHEMA")
        name, canonical_name = map(_name_hex, record[1:3])
        if codec == NATIVE_CODEC:
            raw_constraints = record[3]
            if type(raw_constraints) is not list:
                raise MaterializationError("NATIVE_UNIVERSE_CONSTRAINT")
            constraints = []
            for row in raw_constraints:
                if (type(row) is not list or len(row) != 3
                        or row[1] not in {"lt", "le", "eq"}):
                    raise MaterializationError("NATIVE_UNIVERSE_CONSTRAINT")
                constraints.append((_level(row[0]), row[1], _level(row[2])))
            if len(constraints) != len(set(constraints)):
                raise MaterializationError("NATIVE_UNIVERSE_CONSTRAINT")
            return NativeDeclaration(name, canonical_name,
                                     *(decode_term(tree, codec=codec) for tree in record[4:]),
                                     tuple(constraints))
        return NativeDeclaration(name, canonical_name,
                                 *(decode_term(tree, codec=codec) for tree in record[3:]))
    except (UnicodeError, RecursionError, json.JSONDecodeError) as error:
        raise MaterializationError("NATIVE_TERM_ENCODING") from error


def specialization_paths(expected: tuple, actual: tuple,
                         application: tuple, specialization: tuple) -> list[tuple[int, ...]]:
    """Explain exact structural deltas using a kernel-emitted closed specialization."""
    if application[0] != "app" or application[1][0] != "const":
        raise MaterializationError("NATIVE_SPECIALIZATION_APPLICATION")
    _, constant, prefix = application
    paths = []

    def compare(before, after, location):
        if before == after:
            return
        if isinstance(before, tuple) and len(before) == 3 and before[:2] == ("app", constant):
            args = before[2]
            if args[:len(prefix)] == prefix:
                rest = args[len(prefix):]
                predicted = ("app", specialization, rest) if rest else specialization
                if predicted == after:
                    paths.append(location)
                    return
        if isinstance(before, tuple) and isinstance(after, tuple) and len(before) == len(after):
            for index, (left, right) in enumerate(zip(before, after, strict=True)):
                compare(left, right, (*location, index))
            return
        raise MaterializationError(f"NATIVE_SPECIALIZATION_DRIFT at {location}")

    compare(expected, actual, ())
    return paths


@dataclass(frozen=True)
class SectionBinder:
    name: str
    start: int
    end: int
    command_sha256: str
    kind: str = "assumption"


@dataclass(frozen=True)
class ProofSpan:
    declaration: str
    source_sha256: str
    header_sha256: str
    proof_sha256: str
    header_start: int
    header_end: int
    start: int
    end: int
    section_binders: tuple[SectionBinder, ...] = ()
    section_context_unknown: bool = False


def _section_type_in_local_context(term: tuple,
                                   processed: tuple[SectionBinder, ...]) -> tuple:
    """Reindex discharged assumptions past preserved Section definitions."""
    assumptions = tuple(i for i, binder in enumerate(processed)
                        if binder.kind == "assumption")

    def walk(node, depth):
        if type(node) is not tuple or not node:
            raise MaterializationError("NATIVE_SECTION_BINDER_TYPE")
        tag = node[0]
        if tag == "rel" and len(node) == 2:
            if node[1] <= depth:
                return node
            index = node[1] - depth
            if index > len(assumptions):
                raise MaterializationError("NATIVE_SECTION_BINDER_TYPE")
            return ("rel", depth + len(processed) - assumptions[-index])
        if tag in {"prod", "lambda"} and len(node) == 4:
            return (tag, node[1], walk(node[2], depth), walk(node[3], depth + 1))
        if tag == "let" and len(node) == 5:
            return (tag, node[1], walk(node[2], depth), walk(node[3], depth),
                    walk(node[4], depth + 1))
        if tag == "app" and len(node) == 3:
            return (tag, walk(node[1], depth), tuple(walk(arg, depth) for arg in node[2]))
        if tag == "cast" and len(node) == 4:
            return (tag, node[1], walk(node[2], depth), walk(node[3], depth))
        if tag == "fix" and len(node) == 5:
            return (tag, node[1], node[2], walk(node[3], depth), walk(node[4], depth + 1))
        if tag == "case" and len(node) == 13:
            branches = tuple((ctor, annotations, walk(branch, depth + len(annotations)))
                             for ctor, annotations, branch in node[10])
            return (*node[:5], tuple(walk(arg, depth) for arg in node[5]), node[6],
                    node[7], walk(node[8], depth + len(node[6])),
                    walk(node[9], depth), branches, *node[11:])
        return node

    return walk(term, 0)


def render_section_body(body: NativeTerm, public_type: NativeTerm,
                        binders: tuple[SectionBinder, ...],
                        source_body: NativeTerm | None = None, *,
                        local_references: tuple[SectionLocalReference, ...] = (),
                        target_span: ProofSpan | None = None,
                        target_canonical: str | None = None) -> str:
    """Render a kernel-typed outer telescope under parser-identified Section binders.

    Rocq compilation and the strict post-discharge body comparison remain mandatory.
    """
    if body.raw_tree is None or public_type.raw_tree is None:
        raise MaterializationError("NATIVE_SECTION_RAW_TERM")
    proof, typ = body.raw_tree, public_type.raw_tree
    full_type = typ
    original = source_body.raw_tree if source_body is not None else None
    names = []
    processed: list[SectionBinder] = []
    for binder in binders:
        if not binder.name.isidentifier() or binder.name in names:
            raise MaterializationError("NATIVE_SECTION_BINDER_TYPE")
        if binder.kind == "assumption":
            if (len(proof) != 4 or proof[0] != "lambda"
                    or len(typ) != 4 or typ[0] != "prod"
                    or proof[1] != typ[1]
                    or proof[2] != _section_type_in_local_context(typ[2],
                                                                  tuple(processed))):
                raise MaterializationError("NATIVE_SECTION_BINDER_TYPE")
            if original is not None:
                if len(original) != 4 or original[0] != "lambda" or original[1:3] != proof[1:3]:
                    raise MaterializationError("NATIVE_SECTION_ORIGIN")
                original = original[3]
            proof, typ = proof[3], typ[3]
        elif binder.kind == "definition":
            if (len(proof) != 5 or proof[0] != "let" or original is None
                    or len(original) != 5 or original[:4] != proof[:4]):
                raise MaterializationError("NATIVE_SECTION_DEFINITION")
            proof, original = proof[4], original[4]
        else:
            raise MaterializationError("NATIVE_SECTION_BINDER_KIND")
        names.append(binder.name)
        processed.append(binder)
    if local_references or target_span is not None or target_canonical is not None:
        if target_span is None or target_canonical is None:
            raise MaterializationError("NATIVE_SECTION_REFERENCE_ORIGIN")
        proof = _localize_section_references(proof, full_type, tuple(binders),
                                             local_references, target_span,
                                             target_canonical)
    def thaw(value):
        return list(map(thaw, value)) if type(value) is tuple else value
    return decode_term(thaw(proof), codec=body.codec,
                       initial_scope=tuple(names)).gallina


@dataclass(frozen=True)
class SourceDeclaration:
    name: str
    kind: str
    start: int
    end: int
    proof: ProofSpan | None


@dataclass(frozen=True)
class SectionLocalReference:
    """Earlier source declaration and its independently read kernel object."""

    source: SourceDeclaration
    external: NativeDeclaration


def _localize_section_references(proof: tuple, target_type: tuple,
                                 binders: tuple[SectionBinder, ...],
                                 references: tuple[SectionLocalReference, ...],
                                 target_span: ProofSpan,
                                 target_canonical: str) -> tuple:
    """Remove verified discharged Section arguments from same-source references.

    This operates on the kernel term tree. Rocq must then typecheck the source,
    and the discharged real opaque body must equal the unmodified candidate.
    """
    qualified_name(target_canonical)
    suffix = "." + target_span.declaration
    if not target_canonical.endswith(suffix):
        raise MaterializationError("NATIVE_SECTION_REFERENCE_ORIGIN")
    module = target_canonical[:-len(suffix)]
    if not module:
        raise MaterializationError("NATIVE_SECTION_REFERENCE_ORIGIN")
    configured = {}
    for reference in references:
        source, external = reference.source, reference.external
        prior = source.proof
        if (prior is None or source.kind != "proof" or "." in source.name
                or prior.declaration != source.name
                or prior.header_start != source.start or prior.end > source.end
                or source.end > target_span.header_start
                or prior.source_sha256 != target_span.source_sha256
                or prior.section_context_unknown
                or prior.section_binders != binders[:len(prior.section_binders)]
                or external.canonical != module + "." + source.name
                or external.public_type.raw_tree is None
                or external.public_type.codec != NATIVE_CODEC
                or external.constraints):
            raise MaterializationError("NATIVE_SECTION_REFERENCE_ORIGIN")
        if external.canonical in configured:
            raise MaterializationError("NATIVE_SECTION_REFERENCE_DUPLICATE")
        # Compare each generalized parameter with the actual target telescope.
        # Local definitions are checked by render_section_body and do not
        # become declaration arguments at Section discharge.
        external_type = external.public_type.raw_tree
        local_type = target_type
        parameters = []
        for index, binder in enumerate(prior.section_binders):
            if binder.kind == "definition":
                continue
            if (len(external_type) != 4 or external_type[0] != "prod"
                    or len(local_type) != 4 or local_type[0] != "prod"
                    or external_type[1:3] != local_type[1:3]):
                raise MaterializationError("NATIVE_SECTION_REFERENCE_TYPE")
            parameters.append(index)
            external_type, local_type = external_type[3], local_type[3]
        configured[external.canonical] = (source.name, tuple(parameters))

    def walk(node, depth):
        if type(node) is not tuple or not node:
            raise MaterializationError("NATIVE_SECTION_REFERENCE_SHAPE")
        tag = node[0]
        if tag == "app" and len(node) == 3:
            head, args = node[1:]
            if type(head) is tuple and len(head) == 4 and head[0] == "const":
                canonical_name = bytes.fromhex(head[2]).decode("utf-8")
                if canonical_name.startswith(module + ".") and canonical_name not in configured:
                    raise MaterializationError("NATIVE_SECTION_REFERENCE_UNLISTED")
                if canonical_name in configured:
                    name, parameters = configured[canonical_name]
                    if (head[3] != ((), (), "") or len(args) < len(parameters)):
                        raise MaterializationError("NATIVE_SECTION_REFERENCE_UNIVERSE")
                    expected = tuple(("rel", depth + len(binders) - index)
                                     for index in parameters)
                    if args[:len(parameters)] != expected:
                        raise MaterializationError("NATIVE_SECTION_REFERENCE_BINDER")
                    local = ("const", name.encode("utf-8").hex(), head[2], head[3])
                    remaining = tuple(walk(arg, depth) for arg in args[len(parameters):])
                    return ("app", local, remaining) if remaining else local
            return ("app", walk(head, depth), tuple(walk(arg, depth) for arg in args))
        if tag == "const" and len(node) == 4:
            canonical_name = bytes.fromhex(node[2]).decode("utf-8")
            if canonical_name in configured:
                raise MaterializationError("NATIVE_SECTION_REFERENCE_ARITY")
            if canonical_name.startswith(module + "."):
                raise MaterializationError("NATIVE_SECTION_REFERENCE_UNLISTED")
            return node
        if tag in {"prod", "lambda"} and len(node) == 4:
            return (tag, node[1], walk(node[2], depth), walk(node[3], depth + 1))
        if tag == "let" and len(node) == 5:
            return (tag, node[1], walk(node[2], depth), walk(node[3], depth),
                    walk(node[4], depth + 1))
        if tag == "fix" and len(node) == 5:
            return (tag, node[1], node[2], walk(node[3], depth),
                    walk(node[4], depth + 1))
        if tag == "cast" and len(node) == 4:
            return (tag, node[1], walk(node[2], depth), walk(node[3], depth))
        if tag == "case" and len(node) == 13:
            branches = tuple((ctor, annotations, walk(branch, depth + len(annotations)))
                             for ctor, annotations, branch in node[10])
            return (*node[:5], tuple(walk(arg, depth) for arg in node[5]), node[6],
                    node[7], walk(node[8], depth + len(node[6])),
                    walk(node[9], depth), branches, *node[11:])
        return node

    return walk(proof, 0)


def source_declarations(source: bytes, log: str) -> dict[str, SourceDeclaration]:
    """Read command and proof ranges emitted by the pinned Rocq AST hook."""
    prefix = "DECLASSICA_NATIVE_SPAN "
    begun = None
    active = None
    sections = []
    section_context: list[SectionBinder] = []
    section_starts: list[int] = []
    unknown_context = False
    section_unknown_starts: list[bool] = []
    modules = []
    segments = []
    end_before = 0
    result = {}
    source_sha = digest(source)
    for line in log.splitlines():
        if not line.startswith(prefix):
            continue
        fields = line[len(prefix):].split()
        if len(fields) != 4:
            raise MaterializationError("NATIVE_SPAN_RECORD")
        kind, name, start, end = fields
        if not start.isdecimal() or not end.isdecimal():
            raise MaterializationError("NATIVE_SPAN_OFFSET")
        start, end = int(start), int(end)
        if not end_before <= start < end <= len(source):
            raise MaterializationError("NATIVE_SPAN_ORDER")
        end_before = end
        if kind == "scope":
            raise MaterializationError("NATIVE_COMPLEX_SOURCE_SCOPE")
        if kind == "unsupported":
            raise MaterializationError("NATIVE_UNSUPPORTED_VERNACULAR")
        if kind == "section_start":
            if begun is not None or active is not None:
                raise MaterializationError("NATIVE_SECTION_BALANCE")
            segment = _name_hex(name)
            sections.append(segment)
            section_starts.append(len(section_context))
            section_unknown_starts.append(unknown_context)
            segments.append(("section", segment))
        elif kind == "module_start":
            if begun is not None or active is not None:
                raise MaterializationError("NATIVE_SCOPE_BALANCE")
            segment = _name_hex(name)
            modules.append(segment)
            segments.append(("module", segment))
        elif kind in {"section_end", "segment_end"}:
            if begun is not None or active is not None or not segments:
                raise MaterializationError("NATIVE_SECTION_BALANCE" if kind == "section_end"
                                           else "NATIVE_SCOPE_BALANCE")
            segment_kind, segment_name = segments.pop()
            if (segment_name != _name_hex(name)
                    or (kind == "section_end" and segment_kind != "section")):
                raise MaterializationError("NATIVE_SECTION_BALANCE" if kind == "section_end"
                                           else "NATIVE_SCOPE_BALANCE")
            if segment_kind == "section":
                if not sections or sections.pop() != segment_name:
                    raise MaterializationError("NATIVE_SECTION_BALANCE")
                del section_context[section_starts.pop():]
                unknown_context = section_unknown_starts.pop()
            elif not modules or modules.pop() != segment_name:
                raise MaterializationError("NATIVE_SCOPE_BALANCE")
        elif kind == "context" and sections and begun is None and active is None:
            if name == "-":
                unknown_context = True
            else:
                for encoded in name.split(","):
                    section_context.append(SectionBinder(_name_hex(encoded), start, end,
                                                         digest(source[start:end])))
        elif kind == "local_definition" and sections and begun is None and active is None:
            section_context.append(SectionBinder(_name_hex(name), start, end,
                                                 digest(source[start:end]), "definition"))
        elif kind == "definition" and begun is None and active is None:
            declaration = _name_hex(name)
            key = ".".join((*modules, declaration))
            if key in result:
                raise MaterializationError("NATIVE_DUPLICATE_DECLARATION")
            result[key] = SourceDeclaration(key, kind, start, end, None)
        elif kind == "start":
            if begun is not None or active is not None:
                raise MaterializationError("NATIVE_NESTED_PROOF")
            declaration = _name_hex(name)
            begun = (declaration, ".".join((*modules, declaration)), start, end)
        elif kind == "proof" and begun is not None:
            active = (*begun, end)
            begun = None
        elif kind == "qed" and active is not None:
            declaration, key, header_start, header_end, proof_start = active
            if key in result:
                raise MaterializationError("NATIVE_DUPLICATE_DECLARATION")
            span = ProofSpan(declaration, source_sha,
                digest(source[header_start:header_end]), digest(source[proof_start:start]),
                header_start, header_end, proof_start, start,
                tuple(section_context), unknown_context)
            result[key] = SourceDeclaration(key, "proof", header_start, end, span)
            active = None
        elif kind == "tactic" and active is not None:
            continue
        elif kind == "setting" and begun is None and active is None:
            continue
        else:
            raise MaterializationError("NATIVE_UNSUPPORTED_PROOF_BOUNDARY")
    if begun is not None or active is not None:
        raise MaterializationError("NATIVE_UNCLOSED_PROOF_BOUNDARY")
    if sections:
        raise MaterializationError("NATIVE_SECTION_BALANCE")
    if modules or segments:
        raise MaterializationError("NATIVE_SCOPE_BALANCE")
    return result


def proof_spans(source: bytes, log: str) -> dict[str, ProofSpan | None]:
    """Retain existing span API; transparent definitions have no proof span."""
    return {name: declaration.proof
            for name, declaration in source_declarations(source, log).items()}


def match_source_inventory(source: bytes, inventory, parsed: dict[str, SourceDeclaration]
                           ) -> dict[str, ProofSpan | None]:
    """Reject AST/inventory identity or range drift before native materialization."""
    expected = {".".join((*decl.module_path, decl.id.name)): decl
                for decl in inventory.declarations}
    if parsed.keys() != expected.keys():
        raise MaterializationError("NATIVE_AST_INVENTORY_MISMATCH")
    result = {}
    for name, record in parsed.items():
        decl = expected[name]
        if (not 0 <= decl.span.start <= record.start < record.end <= len(source)
                or source[decl.span.start:record.start].strip()):
            raise MaterializationError("NATIVE_AST_DECLARATION_LOCATION")
        if record.kind == "definition":
            if decl.kind != "Definition" or record.proof is not None:
                raise MaterializationError("NATIVE_AST_DECLARATION_KIND")
        elif record.kind == "proof":
            if (record.proof is None or decl.opacity != "opaque"
                    or record.end != decl.span.end):
                raise MaterializationError("NATIVE_AST_PROOF_BOUNDARY")
        else:
            raise MaterializationError("NATIVE_AST_DECLARATION_KIND")
        result[name] = record.proof
    return result


def replace_proofs(source: bytes, updates: list[tuple]) -> bytes:
    actual_hash = digest(source)
    last = len(source)
    for update in sorted(updates, key=lambda item: item[0].start, reverse=True):
        if len(update) not in {2, 3, 4, 6}:
            raise MaterializationError("NATIVE_SECTION_REPLAY_ARGUMENTS")
        span, body = update[:2]
        public_type = update[2] if len(update) >= 3 else None
        source_body = update[3] if len(update) >= 4 else None
        local_references = update[4] if len(update) == 6 else ()
        target_canonical = update[5] if len(update) == 6 else None
        if len(update) == 6 and not span.section_binders:
            raise MaterializationError("NATIVE_SECTION_REFERENCE_ORIGIN")
        if (span.source_sha256 != actual_hash
                or not 0 <= span.header_start < span.header_end <= span.start <= span.end <= last
                or digest(source[span.header_start:span.header_end]) != span.header_sha256
                or digest(source[span.start:span.end]) != span.proof_sha256):
            raise MaterializationError("NATIVE_STALE_SPAN")
        if span.section_context_unknown:
            raise MaterializationError("NATIVE_SECTION_CONTEXT_UNKNOWN")
        for binder in span.section_binders:
            if (not 0 <= binder.start < binder.end <= span.header_start
                    or digest(source[binder.start:binder.end]) != binder.command_sha256):
                raise MaterializationError("NATIVE_SECTION_CONTEXT_STALE")
        rendered = (render_section_body(body, public_type, span.section_binders, source_body,
                                        local_references=local_references,
                                        target_span=span if len(update) == 6 else None,
                                        target_canonical=target_canonical)
                    if span.section_binders and public_type is not None
                    else body.gallina)
        if span.section_binders and public_type is None:
            raise MaterializationError("NATIVE_SECTION_PUBLIC_TYPE")
        proof = f"\n  exact ({rendered}).\n".encode("utf-8")
        source = source[:span.start] + proof + source[span.end:]
        last = span.header_start
    return source
