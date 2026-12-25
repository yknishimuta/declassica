from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Callable, Iterable


@dataclass(frozen=True, order=True)
class DeclarationId:
    module: str
    name: str

    @property
    def qualified(self) -> str:
        return f"{self.module}.{self.name}" if self.module else self.name


class DependencyKind(str, Enum):
    FILE_IMPORT = "file_import"
    DECLARATION_USE = "declaration_use"
    AXIOM_TRANSITIVE = "axiom_transitive"
    CONTRACT_REQUIRED = "contract_required"
    CANDIDATE_OBLIGATION = "candidate_obligation"
    BODY_TERM = "body_term"
    BODY_TYPE = "body_type"
    PUBLIC_TYPE = "public_type"


class EvidenceOrigin(str, Enum):
    SOURCE_SYNTAX = "source_syntax"
    ROCQ_DEP = "rocq_dep"
    COMPILED_GLOB = "compiled_glob"
    PRINT_ASSUMPTIONS = "print_assumptions"
    CONTRACT = "contract"
    CANDIDATE = "candidate"
    NATIVE_KERNEL_TERM = "native_kernel_term"


@dataclass(frozen=True)
class DependencyEdge:
    source: str
    target: str
    kind: DependencyKind
    origin: EvidenceOrigin


class LazyDependencyGraph:
    """Dependency evidence whose potentially expensive providers run on demand."""

    def __init__(self) -> None:
        self._edges: set[DependencyEdge] = set()
        self._providers: dict[str, Callable[[], Iterable[DependencyEdge]]] = {}
        self._resolved: set[str] = set()

    def add(self, edge: DependencyEdge) -> None:
        self._edges.add(edge)

    def register(
        self, key: str, provider: Callable[[], Iterable[DependencyEdge]]
    ) -> None:
        if key in self._providers:
            raise ValueError(f"dependency provider already registered: {key}")
        self._providers[key] = provider

    def resolve(self, key: str) -> None:
        if key in self._resolved:
            return
        try:
            provider = self._providers[key]
        except KeyError as error:
            raise KeyError(f"unknown dependency provider: {key}") from error
        self._edges.update(provider())
        self._resolved.add(key)

    def edges(
        self, *, kind: DependencyKind | None = None
    ) -> tuple[DependencyEdge, ...]:
        selected = self._edges
        if kind is not None:
            selected = {edge for edge in selected if edge.kind == kind}
        return tuple(
            sorted(
                selected,
                key=lambda edge: (
                    edge.kind.value,
                    edge.source,
                    edge.target,
                    edge.origin.value,
                ),
            )
        )

