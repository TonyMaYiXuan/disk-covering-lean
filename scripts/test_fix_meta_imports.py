#!/usr/bin/env python3
"""Regression tests for adding meta imports without altering ordinary imports."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

_SCRIPTS_DIR = Path(__file__).resolve().parent
if str(_SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_DIR))

import check_public_style as style
import fix_meta_imports as fix


class FixMetaImportsTests(unittest.TestCase):
    def setUp(self):
        scratch = TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name).resolve()

    def write(self, relative: str, source: str) -> Path:
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(source.encode("utf-8"))
        return path

    def test_transitive_ir_insertion_preserves_source_and_is_idempotent(self):
        self.write("DiskCovering/N1/Relay.lean", "module\nimport DiskCovering.Exact.Provider\n")
        self.write("DiskCovering/Exact/Provider.lean", "module\npublic def n : Nat := 1\n")
        self.write("DiskCovering/N2/DoNotRead.lean", "not a module")
        source = (
            "module\r\n\r\n"
            "public import DiskCovering.N1.Relay\r\n"
            "import DiskCovering.Exact.Provider /- keep\r\n"
            "/- inner -/ trailing -/ -- note\r\n"
            "\r\n/-! Doc -/\r\n"
            "example : True := by decide +native\r\n"
        )
        path = self.write("DiskCovering/N1/Consumer.lean", source)
        plan = list(fix.needed_imports(self.root, {1}))
        self.assertEqual(plan, [(path, ("DiskCovering.N1.Relay",))])
        fix.write_imports(*plan[0])
        expected = source.replace("-- note\r\n", "-- note\r\nmeta import DiskCovering.N1.Relay\r\n")
        self.assertEqual(path.read_bytes(), expected.encode("utf-8"))
        self.assertEqual(list(fix.needed_imports(self.root, {1})), [])
        fix.write_imports(*plan[0])
        self.assertEqual(path.read_bytes(), expected.encode("utf-8"))

    def test_same_line_doc_stays_after_imports(self):
        module = "DiskCovering.Exact.Provider"
        source = f"module\nimport {module} /-! Module documentation. -/\n"
        path = self.root / "Consumer.lean"
        self.assertEqual(
            fix.add_imports(source, path, (module,)),
            f"module\nimport {module} \nmeta import {module}\n/-! Module documentation. -/\n",
        )

    def test_comment_string_and_existing_meta_import_do_not_trigger_writes(self):
        self.write("DiskCovering/Exact/Provider.lean", "module\n")
        header = "module\npublic import DiskCovering.Exact.Provider\n"
        self.write("DiskCovering/N1/Comment.lean", header + (
            '/- native_decide /- decide +native -/ -/\n#check r#"native_decide"#\n'
        ))
        self.write("DiskCovering/N1/Existing.lean", header + (
            "public meta import DiskCovering.Exact.Provider\nexample : True := by native_decide\n"
        ))
        self.assertEqual(list(fix.needed_imports(self.root, {1})), [])

    def test_invalid_project_edges(self):
        for module, error in (
            ("DiskCovering.N2.DoNotRead", "cross-case"),
            ("DiskCovering.Exact.Absent", "missing"),
            ("DiskCovering.N1.Consumer", "cycle"),
        ):
            with self.subTest(module=module):
                self.write("DiskCovering/N1/Consumer.lean", f"module\nimport {module}\n")
                with self.assertRaisesRegex(ValueError, error):
                    list(fix.needed_imports(self.root, {1}))


class PublicStyleTests(unittest.TestCase):
    def test_import_all_is_distinguished_from_ordinary_and_meta_imports(self):
        code = style.mask_trivia(
            "module\n/- import all Hidden -/\nimport all Init.Data.Array.BinSearch\n"
            "public import DiskCovering.Basic\nmeta import DiskCovering.Basic\n"
        )
        imports, _ = style.imports(code)
        self.assertEqual([name for _, _, all_import, name in imports if all_import],
                         ["Init.Data.Array.BinSearch"])

    def test_foreign_namespaces_and_native_placement(self):
        path = Path("DiskCovering/N30/Lower/NativeKernel.lean")
        code = (
            "namespace DiskCovering.N30.Lower.Classification.NativeKernel\n"
            "namespace N29Sixteen\nend N29Sixteen\n"
            "namespace N001\nend N001\n"
            "end DiskCovering.N30.Lower.Classification.NativeKernel\n"
        )
        issues = []
        style.check_case_namespace(path, code, 30, lambda _, message, *args: issues.append(message))
        self.assertEqual(len(issues), 2)
        self.assertIn("must open exactly", issues[0])
        self.assertIn("N29Sixteen", issues[1])

    def test_completion_checks_apply_to_small_cases(self):
        path = Path("DiskCovering/N1/Completion.lean")
        code = (
            "namespace DiskCovering.N1\n"
            "public theorem covers_optimal : True := trivial\n"
            "end DiskCovering.N1\n"
        )
        issues = []
        style.check_case_contract(path, code, 1, lambda _, message: issues.append(message))
        self.assertEqual(issues, [
            "missing public contract theorem `optimalRadius_1`",
            "`covers_optimal` belongs in Upper/Cover.lean",
        ])

    def test_shared_local_var_allowed_but_decl_and_comment_flagged(self):
        path = Path("DiskCovering/Exact/Helper.lean")
        source = (
            "namespace DiskCovering.Exact.Helper\n"
            "def f : Nat := let B1 := 1\n"
            "  B1\n"
            "def B1 : Nat := 2\n"
            "-- N5\n"
            "end DiskCovering.Exact.Helper\n"
        )
        issues = []
        style.check_shared_names(path, source, style.mask_trivia(source),
                                 lambda _, message, *args: issues.append(message))
        self.assertEqual(len(issues), 2)
        self.assertEqual(
            sorted(issues),
            ["case-specific name `B1` in shared module", "case-specific name `N5` in shared module"],
        )

    def test_case_dotted_prefix_allowed_only_when_declared_in_scope_or_import(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            path = root / "DiskCovering/N1/Lower/Check.lean"
            local_ok = (
                "namespace DiskCovering.N1.Lower\n"
                "def N2Bound : Nat := 1\n"
                "def N2Bound.spec : Nat := 2\n"
                "end DiskCovering.N1.Lower\n"
            )
            issues = []
            style.check_case_namespace(path, style.mask_trivia(local_ok), 1,
                                       lambda _, message, *args: issues.append(message), root=root)
            self.assertEqual(issues, [])

            orphan = "namespace DiskCovering.N1.Lower\ndef N2Bound.spec : Nat := 2\nend DiskCovering.N1.Lower\n"
            issues = []
            style.check_case_namespace(path, style.mask_trivia(orphan), 1,
                                       lambda _, message, *args: issues.append(message), root=root)
            self.assertEqual(len(issues), 1)
            self.assertIn("N2Bound.spec", issues[0])

            provider = root / "DiskCovering/N1/Lower/Base.lean"
            provider.parent.mkdir(parents=True, exist_ok=True)
            provider.write_text("namespace DiskCovering.N1.Lower\ndef N2Bound : Nat := 1\nend DiskCovering.N1.Lower\n",
                                encoding="utf-8")
            imported_ok = (
                "import DiskCovering.N1.Lower.Base\n"
                "namespace DiskCovering.N1.Lower\n"
                "def N2Bound.spec : Nat := 2\n"
                "end DiskCovering.N1.Lower\n"
            )
            issues = []
            style.check_case_namespace(path, style.mask_trivia(imported_ok), 1,
                                       lambda _, message, *args: issues.append(message), root=root)
            self.assertEqual(issues, [])


if __name__ == "__main__":
    unittest.main()
