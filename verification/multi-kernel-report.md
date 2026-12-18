# Independent Multi-Kernel Verification Report — JSP-000626

## Summary

At immutable Proof Commit A **`9632f92056cf15ba6fbba3eb499c356fb5d5154c`** (`https://github.com/haoruilee/jsp-000626-lean`, release [`v1.0.0-proof`](https://github.com/haoruilee/jsp-000626-lean/releases/tag/v1.0.0-proof)), the exported transitive proof cone for `JSP000626.Main` was independently typechecked and accepted by **three distinct Lean 4 kernels** under the three standard Lean axioms `["propext", "Classical.choice", "Quot.sound"]` only:

1. **Lean 4 kernel (`leanprover/lean4:v4.36.0`)**: clean-source build + `lake env lean --trust=0 -DwarningAsError=true` + `lake exe axioms` + `skills/lean-verify/scripts/audit.py` (`exit 0`, `standard_axioms_only`).
2. **`con-ron --verified`** (independent formally verified Rust kernel bundled with Lean `v4.36.0` and used as Palomar Registry's mandatory second kernel): **`con-ron: accepted 41886 declarations (--verified)`** (`exit 0`, `9.8s`).
3. **`nanoda_bin 0.4.17`** (independent Rust kernel with `unpermitted_axiom_hard_error: true`, `permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`): **`Checked 43806 declarations with no typechecker errors, 1 pretty printer errors: [`** (`exit 0`, `12.0s`).

*(Note: this report is committed on `main` after Proof Commit A `9632f92056cf15ba6fbba3eb499c356fb5d5154c`; zero proof, manifest, or build files have changed since `9632f92056cf15ba6fbba3eb499c356fb5d5154c`.)*

## Audited Target Declarations

- `Erdos764.erdos_764`
- `Erdos764.erdos_764.variants.vaughan`
- `JSP000626.erdos_764_quarter_power`
- `JSP000626.exists_weightedEnergy_lower`

## Export Provenance & Reproduction Commands

- **Proof Commit A**: `9632f92056cf15ba6fbba3eb499c356fb5d5154c`
- **Export command**: `lake env leanexport JSP000626.Main -- Erdos764.erdos_764 Erdos764.erdos_764.variants.vaughan JSP000626.erdos_764_quarter_power JSP000626.exists_weightedEnergy_lower > /tmp/JSP-000626.ndjson`
- **Export size**: `263.4 MiB`
- **Export SHA-256**: `f62f9a5a5cf646c6ce859e99c62d9ed1f35a4bd3ba2d63628b4acc90fbc16b03`
- **Verification date**: `2026-12-18` (UTC)

### `con-ron --verified`
```bash
con-ron --verified --jobs=8 /tmp/JSP-000626.ndjson
```
Output (`exit 0`, `9.8s`):
```text
con-ron: accepted 41886 declarations (--verified)

con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
```

### `nanoda_bin 0.4.17`
```bash
nanoda_bin nanoda_config.json
```
(`permitted_axioms: ["propext", "Classical.choice", "Quot.sound"]`, `unpermitted_axiom_hard_error: true`, `nat_extension: true`, `string_extension: true`)

Output (`exit 0`, `12.0s`):
```text
Checked 43806 declarations with no typechecker errors, 1 pretty printer errors: [
    "Unable to print axioms",
]
```
