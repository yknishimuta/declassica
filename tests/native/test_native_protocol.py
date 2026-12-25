import copy
import json
import unittest

from declassica import native_protocol as wire


class NativeProtocolTest(unittest.TestCase):
    def setUp(self):
        self.term = b"synthetic codec payload"
        self.binding = {field: wire.digest(field.encode()) for field in wire.HASH_FIELDS}
        self.binding.update(
            strategy="native-typed",
            declaration_id={"user": "Example.補題", "canonical": "Example.補題",
                            "kind": "opaque_prop_qed"},
        )
        self.source_site = {
            "id": "s1", "path": [{"role": "app_arg", "index": 0}], "kind": "ExNegative",
            "type_sha256": wire.digest(b"synthetic expected type"),
            "motive_sha256": None, "endpoints_sha256": None,
            "witness_origin": {"binder_path": [], "relative_index": 1},
        }
        self.payload = {
            "codec_id": "test-codec", "term_sha256": wire.digest(self.term),
            "artifact_handle": "term:1", "expected_interface_sha256": self.binding["public_interface_sha256"],
            "source_sites": [self.source_site],
            "target_sites": [{"source_id": "s1", "kind": "ExNegative", "path": []}],
            "root_dependencies": ["Corelib.Init.Logic.ex_ind"],
        }
        self.response = {
            "schema": wire.SCHEMA, "request_digest": wire.validate_binding(self.binding),
            "state": "PROPOSED", "route": "Mixed", "payload": self.payload, "diagnostic": None,
        }

    def validate(self):
        return wire.validate_response(
            wire.canonical(self.response), self.binding, {"term:1": self.term}, "test-codec",
        )

    def test_unicode_declaration_and_proposal(self):
        self.assertEqual(self.validate(), self.response)

    def test_stale_plugin_binding(self):
        self.binding["native_plugin_sha256"] = wire.digest(b"changed")
        with self.assertRaisesRegex(wire.Refused, "STALE_BINDING"):
            self.validate()

    def test_worker_cannot_publish_or_supply_gate_results(self):
        self.response["state"] = "VERIFIED"
        with self.assertRaisesRegex(wire.Refused, "WORKER_STATE"):
            self.validate()
        self.response["state"] = "PROPOSED"
        self.response["gates"] = {"G-TYPE": "PASS"}
        with self.assertRaisesRegex(wire.Refused, "SCHEMA_FIELDS"):
            self.validate()

    def test_non_app_children_have_no_sibling_index(self):
        self.source_site["path"] = [{"role": "binder_body", "index": 3}]
        with self.assertRaisesRegex(wire.Refused, "PATH_INDEX"):
            self.validate()

    def test_site_kind_cannot_change(self):
        self.payload["target_sites"][0]["kind"] = "EqTransport"
        with self.assertRaisesRegex(wire.Refused, "TARGET_SITE_KIND"):
            self.validate()

    def test_worker_cannot_read_arbitrary_artifact(self):
        self.payload["artifact_handle"] = "../baseline/source.vo"
        with self.assertRaisesRegex(wire.Refused, "TOKEN_FORMAT"):
            self.validate()
        self.payload["artifact_handle"] = "term:2"
        with self.assertRaisesRegex(wire.Refused, "UNKNOWN_ARTIFACT"):
            self.validate()
        self.payload["artifact_handle"] = "term:1"
        self.term = b"modified"
        with self.assertRaisesRegex(wire.Refused, "TERM_HASH"):
            self.validate()

    def test_malformed_json(self):
        for raw, reason in (
            (b'{"key":0,"key":1}', "DUPLICATE_KEY"),
            (b"NaN", "NONFINITE_JSON"),
            (json.dumps("\ud800").encode(), "BAD_CANONICAL_JSON"),
            (b" " * (wire.MAX_WIRE + 1), "WIRE_LIMIT"),
        ):
            with self.subTest(reason=reason), self.assertRaisesRegex(wire.Refused, reason):
                wire.strict_json(raw)

    def test_duplicate_target_path(self):
        self.payload["target_sites"].append(copy.deepcopy(self.payload["target_sites"][0]))
        with self.assertRaisesRegex(wire.Refused, "DUPLICATE_TARGET_SITE"):
            self.validate()
