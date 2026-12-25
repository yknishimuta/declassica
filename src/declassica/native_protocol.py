"""Validate the native worker envelope before inspecting its proposed term.

A valid proposal still needs independent decoding, type checking, and actual
target readback. The worker has no path access or publication authority here.
"""
from __future__ import annotations

from collections.abc import Mapping
import hashlib
import json
import re

SCHEMA = "declassica.native.v1"
MAX_WIRE = 1_000_000
MAX_TERM = 4_000_000
MAX_SITES = 4096
MAX_PATH = 128
HASH_FIELDS = frozenset("""
    source_generation target_prefix_generation source_vo_sha256 source_file_sha256
    source_body_sha256 source_type_sha256 universe_context_sha256 public_interface_sha256
    contract_sha256 profile_sha256 load_path_sha256 dependencies_sha256 toolchain_sha256
    native_engine_sha256 native_plugin_sha256 codec_sha256 route_policy_sha256 budget_sha256
""".split())
_ROUTES = {"Mixed", "Equality", "Literal", "Image", "Motive", "Bridge", "Dependent", "Copy"}
_STATES = {"PROPOSED", "REJECTED", "UNSUPPORTED", "UNKNOWN", "BLOCKED"}
_SITE_KINDS = {"ExNegative", "ExDirect", "EqTransport", "DropEqualityLet", "Other"}
_SINGLE_CHILD = {"binder_type", "binder_body", "let_type", "let_value",
                 "let_body", "app_function", "cast_term", "cast_type"}
_INDEXED_CHILD = {"app_arg", "other_child"}


class Refused(ValueError):
    """Malformed, stale, or unexpected native worker data."""


def digest(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def canonical(value: object) -> bytes:
    try:
        return json.dumps(value, ensure_ascii=False, sort_keys=True,
                          separators=(",", ":"), allow_nan=False).encode("utf-8")
    except (TypeError, ValueError, RecursionError) as error:
        raise Refused("BAD_CANONICAL_JSON") from error


def strict_json(raw: bytes) -> object:
    if type(raw) is not bytes or len(raw) > MAX_WIRE:
        raise Refused("WIRE_LIMIT")

    def unique_object(entries):
        result = dict(entries)
        if len(result) != len(entries):
            raise Refused("DUPLICATE_KEY")
        return result

    def reject_constant(_):
        raise Refused("NONFINITE_JSON")

    try:
        value = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object,
                           parse_constant=reject_constant)
    except Refused:
        raise
    except (ValueError, RecursionError) as error:
        raise Refused("BAD_JSON") from error
    canonical(value)
    return value


def _fields(data, keys) -> None:
    if type(data) is not dict or data.keys() != keys:
        raise Refused("SCHEMA_FIELDS")


def _check_hash(value) -> None:
    if type(value) is not str or not re.fullmatch("[0-9a-f]{64}", value):
        raise Refused("HASH_FORMAT")


def _enum(value, choices, reason: str) -> None:
    if type(value) is not str or value not in choices:
        raise Refused(reason)


def _text(value, limit: int = 512) -> None:
    if type(value) is not str or not 0 < len(value) <= limit or not value.isprintable():
        raise Refused("TEXT_FORMAT")


def _qualified_name(value) -> None:
    _text(value)
    if not all(part and part[0] != "'" and part.replace("'", "_").isidentifier()
               for part in value.split(".")):
        raise Refused("IDENTITY_FORMAT")


def _token(value) -> None:
    if type(value) is not str or not re.fullmatch(r"[A-Za-z0-9_:-]{1,128}", value):
        raise Refused("TOKEN_FORMAT")


def _declaration(value) -> None:
    _fields(value, {"user", "canonical", "kind"})
    for key in ("user", "canonical"):
        _qualified_name(value[key])
    if value["kind"] != "opaque_prop_qed":
        raise Refused("UNSUPPORTED_DECLARATION")


def validate_binding(binding: dict) -> str:
    _fields(binding, HASH_FIELDS | {"strategy", "declaration_id"})
    for key in HASH_FIELDS:
        _check_hash(binding[key])
    if binding["strategy"] != "native-typed":
        raise Refused("STRATEGY")
    _declaration(binding["declaration_id"])
    return digest(canonical(binding))


def _path(steps) -> tuple:
    if type(steps) is not list or len(steps) > MAX_PATH:
        raise Refused("PATH_LIMIT")
    path = []
    for step in steps:
        _fields(step, {"role", "index"})
        role, index = step["role"], step["index"]
        _enum(role, _SINGLE_CHILD | _INDEXED_CHILD, "PATH_ROLE")
        if type(index) is not int or not 0 <= index <= 65535 or (role in _SINGLE_CHILD and index != 0):
            raise Refused("PATH_INDEX")
        path.append((role, index))
    return tuple(path)


def _sites(source, target) -> None:
    if any(type(sites) is not list or len(sites) > MAX_SITES for sites in (source, target)):
        raise Refused("SITE_LIMIT")
    identified = {}
    source_paths = set()
    for site in source:
        _fields(site, {"id", "kind", "path", "type_sha256", "motive_sha256", "endpoints_sha256",
                       "witness_origin"})
        _token(site["id"])
        _enum(site["kind"], _SITE_KINDS, "SITE_KIND")
        path = _path(site["path"])
        if path in source_paths or site["id"] in identified:
            raise Refused("DUPLICATE_SOURCE_SITE")
        source_paths.add(path)
        identified[site["id"]] = site["kind"]
        _check_hash(site["type_sha256"])
        for key in ("motive_sha256", "endpoints_sha256"):
            if site[key] is not None:
                _check_hash(site[key])
        if (origin := site["witness_origin"]) is not None:
            _fields(origin, {"binder_path", "relative_index"})
            _path(origin["binder_path"])
            if type(origin["relative_index"]) is not int or not 1 <= origin["relative_index"] <= 65535:
                raise Refused("BINDER_INDEX")

    target_paths = set()
    for site in target:
        _fields(site, {"source_id", "kind", "path"})
        _token(site["source_id"])
        _enum(site["kind"], _SITE_KINDS, "SITE_KIND")
        path = _path(site["path"])
        if site["source_id"] not in identified:
            raise Refused("UNBOUND_SOURCE_SITE")
        if site["kind"] != identified[site["source_id"]]:
            raise Refused("TARGET_SITE_KIND")
        if path in target_paths:
            raise Refused("DUPLICATE_TARGET_SITE")
        target_paths.add(path)


def _diagnostic(data, declaration) -> None:
    _fields(data, {"reason", "stage", "declaration_id", "source_path", "path_missing_reason",
                   "dependency_id", "retryable", "detail"})
    _token(data["reason"])
    _token(data["stage"])
    if data["declaration_id"] != declaration:
        raise Refused("DIAGNOSTIC_WRONG_DECLARATION")
    if data["source_path"] is None:
        _text(data["path_missing_reason"])
    else:
        _path(data["source_path"])
        if data["path_missing_reason"] is not None:
            raise Refused("PATH_REASON_CONFLICT")
    if data["dependency_id"] is not None:
        _qualified_name(data["dependency_id"])
    if type(data["retryable"]) is not bool:
        raise Refused("RETRYABLE_FORMAT")
    _text(data["detail"], 4096)


def _proposal(data, interface, artifacts, codec) -> None:
    _fields(data, {"codec_id", "term_sha256", "artifact_handle", "source_sites", "target_sites",
                   "root_dependencies", "expected_interface_sha256"})
    _token(data["codec_id"])
    if data["codec_id"] != codec:
        raise Refused("CODEC_MISMATCH")
    _check_hash(data["expected_interface_sha256"])
    if data["expected_interface_sha256"] != interface:
        raise Refused("INTERFACE_MISMATCH")
    handle = data["artifact_handle"]
    _token(handle)
    if handle not in artifacts:
        raise Refused("UNKNOWN_ARTIFACT")
    term = artifacts[handle]
    if type(term) is not bytes or not 0 < len(term) <= MAX_TERM:
        raise Refused("TERM_LIMIT")
    _check_hash(data["term_sha256"])
    if digest(term) != data["term_sha256"]:
        raise Refused("TERM_HASH")

    _sites(data["source_sites"], data["target_sites"])
    dependencies = data["root_dependencies"]
    if type(dependencies) is not list or len(dependencies) > MAX_SITES:
        raise Refused("DEPENDENCY_LIST")
    for name in dependencies:
        _qualified_name(name)
    if len(dependencies) != len(set(dependencies)):
        raise Refused("DUPLICATE_DEPENDENCY")


def validate_response(raw: bytes, binding: dict, artifacts: Mapping[str, bytes],
                      expected_codec: str) -> dict:
    """Check a response against trusted request fields and host-owned bytes.

    Site completeness and actual binder identity require native readback.
    """
    request = validate_binding(binding)
    data = strict_json(raw)
    _fields(data, {"schema", "request_digest", "state", "route", "payload", "diagnostic"})
    if data["schema"] != SCHEMA:
        raise Refused("SCHEMA_VERSION")
    _check_hash(data["request_digest"])
    if data["request_digest"] != request:
        raise Refused("STALE_BINDING")
    _enum(data["state"], _STATES, "WORKER_STATE")
    if data["route"] is not None:
        _enum(data["route"], _ROUTES, "ROUTE")
    if data["state"] == "PROPOSED":
        if data["route"] is None or data["diagnostic"] is not None:
            raise Refused("PROPOSAL_FIELDS")
        _proposal(data["payload"], binding["public_interface_sha256"], artifacts, expected_codec)
    else:
        if data["payload"] is not None:
            raise Refused("FAILURE_HAS_PAYLOAD")
        _diagnostic(data["diagnostic"], binding["declaration_id"])
    return data
