"""Research capture of a kernel-typed local goal and its replacement term.

The bridge checks convertibility in the live proof state. This reader binds its
open variables to that captured state and rejects incomplete or ambiguous data.
"""

from __future__ import annotations

from dataclasses import dataclass
import json

from .native_materialize import MaterializationError, NativeTerm, decode_term
from .native_protocol import MAX_TERM


@dataclass(frozen=True)
class GoalContext:
    names: tuple[str, ...]
    goal: NativeTerm
    constraints: tuple


@dataclass(frozen=True)
class LocalReplacement:
    goal: NativeTerm
    candidate: NativeTerm
    transported: NativeTerm
    constraints: tuple


def _record(log: str, marker: str, schema: str, label: str, size: int) -> list:
    prefix = marker + " "
    rows = [line[len(prefix):] for line in log.splitlines() if line.startswith(prefix)]
    if len(rows) != 1 or len(rows[0]) > MAX_TERM:
        raise MaterializationError("NATIVE_LOCAL_RECORD")
    try:
        record = json.loads(rows[0])
    except (ValueError, TypeError) as error:
        raise MaterializationError("NATIVE_LOCAL_RECORD") from error
    if (type(record) is not list or len(record) != size or record[0] != schema
            or record[1] != label.encode().hex()):
        raise MaterializationError("NATIVE_LOCAL_RECORD")
    return record


def read_goal(log: str, label: str) -> GoalContext:
    record = _record(log, "DECLASSICA_NATIVE_GOAL", "native-goal-v1", label, 5)
    if type(record[2]) is not list or type(record[4]) is not list:
        raise MaterializationError("NATIVE_GOAL_CONTEXT")
    names: list[str] = []
    for row in record[2]:
        if type(row) is not list or len(row) not in (3, 4):
            raise MaterializationError("NATIVE_GOAL_CONTEXT")
        if (row[0] == "assumption" and len(row) != 3
                or row[0] == "definition" and len(row) != 4
                or row[0] not in ("assumption", "definition")):
            raise MaterializationError("NATIVE_GOAL_CONTEXT")
        try:
            name = bytes.fromhex(row[1]).decode("utf-8")
        except (ValueError, UnicodeError, TypeError) as error:
            raise MaterializationError("NATIVE_GOAL_CONTEXT") from error
        if name in names:
            raise MaterializationError("NATIVE_GOAL_CONTEXT")
        for tree in row[2:]:
            decode_term(tree, codec="native-term-v2", named_scope=tuple(names))
        names.append(name)
    goal = decode_term(record[3], codec="native-term-v2", named_scope=tuple(names))
    return GoalContext(tuple(names), goal, tuple(map(_freeze, record[4])))


def _freeze(value):
    return tuple(map(_freeze, value)) if type(value) is list else value


def read_replacement(log: str, label: str, context: GoalContext, *,
                     allow_constraint_growth: bool = False) -> LocalReplacement:
    record = _record(log, "DECLASSICA_NATIVE_LOCAL_TERM", "native-local-term-v1", label, 6)
    if type(record[5]) is not list:
        raise MaterializationError("NATIVE_LOCAL_UNIVERSE")
    goal, candidate, transported = (
        decode_term(record[i], codec="native-term-v2", named_scope=context.names)
        for i in (2, 3, 4))
    constraints = tuple(map(_freeze, record[5]))
    valid_constraints = (constraints == context.constraints or
                         (allow_constraint_growth and
                          set(context.constraints).issubset(set(constraints)) and
                          len(constraints) == len(set(constraints))))
    if goal.tree != context.goal.tree or not valid_constraints:
        raise MaterializationError("NATIVE_LOCAL_GOAL_DRIFT")
    if any(ref.canonical.startswith(("B31.", "B75.", "B81.")) for ref in transported.references):
        raise MaterializationError("NATIVE_LOCAL_RESEARCH_DEPENDENCY")
    return LocalReplacement(goal, candidate, transported, constraints)


def unique_changed_subtree(original: tuple, generated: tuple) -> tuple[int, ...]:
    """Require a single local kernel-tree change, preserving every sibling subtree."""
    path: list[int] = []
    left, right = original, generated
    while left != right:
        if (type(left) is not tuple or type(right) is not tuple
                or not left or not right or left[0] != right[0]
                or len(left) != len(right)):
            return tuple(path)
        differences = [i for i, (a, b) in enumerate(zip(left, right)) if a != b]
        if len(differences) != 1:
            raise MaterializationError("NATIVE_LOCAL_MULTIPLE_CHANGES")
        index = differences[0]
        path.append(index)
        left, right = left[index], right[index]
    raise MaterializationError("NATIVE_LOCAL_NO_CHANGE")
