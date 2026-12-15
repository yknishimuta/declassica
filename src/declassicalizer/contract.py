from __future__ import annotations

import json
import re
from dataclasses import dataclass
from pathlib import Path


class ContractError(ValueError):
    pass


@dataclass(frozen=True)
class ContractInventory:
    declarations: tuple[str, ...]
    metadata: tuple[str, ...]


DECLARATION = re.compile(
    r"(?m)^(?:Polymorphic\s+|Monomorphic\s+)?(?:Definition|Theorem|Lemma|Fact|Remark|Corollary)\s+([A-Za-z_][A-Za-z0-9_']*)\b"
)


def validate_contract(contract_path: Path, source_path: Path) -> ContractInventory:
    contract = json.loads(contract_path.read_text())
    source = source_path.read_text()
    observed = tuple(DECLARATION.findall(source))
    required = tuple(contract["required_declarations"])
    missing = [name for name in required if name not in observed]
    extras = [name for name in observed if name not in required]
    if missing:
        raise ContractError(f"missing required declarations: {', '.join(missing)}")
    if extras:
        raise ContractError(f"uncontracted public declarations: {', '.join(extras)}")

    required_metadata = tuple(contract["public_metadata"])
    missing_metadata = [command for command in required_metadata if command not in source]
    if missing_metadata:
        raise ContractError(f"missing public metadata: {', '.join(missing_metadata)}")
    return ContractInventory(declarations=observed, metadata=required_metadata)

