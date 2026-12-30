# Agent & Contributor Quick Reference (`disk-covering-lean`)

[CONTRIBUTING.md](CONTRIBUTING.md) defines the requirements. Start with the target case’s `Configuration.lean` and `Completion.lean` to see the configuration and the two bounds the proof needs.

## Before editing

1. **Match the directory and namespace.** Start files with `module` and use LF. Internal modules follow `DiskCovering.N<n>.<DirPath>`. See the [entry point rules](CONTRIBUTING.md#hard-invariants) for the public interface.
2. **Keep cases independent.** Import the case’s own modules and the shared layers. `import all` is forbidden. Give shards dedicated directories and padded names such as `Part00` or `Block000`.
3. **Avoid large vectors.** The source checker rejects `![...]` literals with 16 or more elements. Use `#[...]`, `CompactStream`, or indexed lookups.
4. **Check the cost of repeated operations.** Decode tables once, and parameterize soundness lemmas over large constant tables (the kernel ignores `attribute [local irreducible]`). For sparse sums, consider accumulating into `Int` arrays. Profile a slow input before splitting work, and test changes to shared layers or `Lower/NativeKernel.lean` in isolation before editing so you avoid repeated full-case rebuilds. See [Performance guidance](CONTRIBUTING.md#performance-guidance).
5. **Respect the soundness boundary.**
   Zero `sorry`, `admit`, custom `axiom`, `Float`, `unsafe`, `@[extern]`, `@[implemented_by]`, monolithic `import Mathlib`, `set_option linter.* false`, bare `open Classical` before `native_decide`, or `fin_cases ... <;> native_decide` fan-outs.

## Edit and verify

Follow the [single-case commands](CONTRIBUTING.md#required-checks). Check imports and style first, then build the affected case with `lake --wfail build` (avoid running concurrent `lake build` processes against overlapping targets in the same checkout) and run `scripts/audit_axioms.py` and `scripts/check_results_consistency.py`. Include all affected cases for shared changes. Report which targets you built and audited.

**Optional shortcut for large refactors.** In a disposable copy, replace expensive `native_decide` calls with `sorry` and run `lake build` on the affected targets. This catches broken names, imports, and types before a long build. Expect only the stub warnings. Run the required checks on the real proofs in the original checkout.
