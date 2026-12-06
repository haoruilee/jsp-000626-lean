# Pre-Submission `lean-verify` Report — JSP-000626 (Erdős Problem #764)

## Verdict

**Verification passed.**

At proof commit **`9632f92056cf15ba6fbba3eb499c356fb5d5154c`** (`https://github.com/haoruilee/jsp-000626-lean`, branch `main`), the Lean 4 (`v4.36.0`) formalization fully proves **both** `@[category research solved]` theorems of **JSP-000626** ([Erdős Problem #764](https://www.erdosproblems.com/764)) in [`FormalConjectures/ErdosProblems/764.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/764.lean):
1. **Vaughan's stronger theorem (`[Va72]`)**: `Erdos764.erdos_764.variants.vaughan` — $\sum_{n \le N} 1_A \ast 1_A \ast 1_A(n) = c N + o(N^{1/4} / \sqrt{\log N})$ is impossible for every $A \subseteq \mathbb{N}$ and $c > 0$.
2. **Erdős's original $O(1)$ problem statement**: `Erdos764.erdos_764` — $\sum_{n \le N} 1_A \ast 1_A \ast 1_A(n) = c N + O(1)$ is impossible for every $A \subseteq \mathbb{N}$ and $c > 0$.
3. **Quarter-power impossibility and weighted energy lower bound**: `JSP000626.erdos_764_quarter_power` ($\sum_{n \le N} 1_A \ast 1_A \ast 1_A(n) - c N \ne O(N^{1/4})$) and `JSP000626.exists_weightedEnergy_lower` ($\sum_{n \ge 0} P_3(A, c, n)^2 e^{-n/N} \gg_c N^{17/9}$).

All modules build cleanly without modification (`lake exe cache get && lake build`), pass `--trust=0` elaboration/import checking, pass `lake exe axioms --root JSP000626` (5 local modules, 113 local declarations, and 11,125 dependency modules audited with 0 duplicate declarations and 0 megatheorems), pass all 19 Mathlib linters (`lake exe runLinter --no-build` across `JSP000626.Defs`, `JSP000626.FourierKernel`, `JSP000626.RadialEstimate`, `JSP000626.Main`, and `JSP000626`, checking 289 declarations) and `lake exe module-system JSP000626`, pass the `skills/lean-verify/scripts/audit.py` target-scoped check from `TheJustinSunPrize/awards`, pass the standalone convolution-free semantic bridge `verification/SemanticBridge.lean`, and depend exclusively on the three standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

*(Note: commits after `9632f92056cf15ba6fbba3eb499c356fb5d5154c` add only `verification/` documentation and semantic-bridge checks; every proof file `JSP000626.lean` and `JSP000626/*.lean`, `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` remain bit-for-bit identical to proof commit `9632f92056cf15ba6fbba3eb499c356fb5d5154c`.)*

## Explicit Conclusions

1. **Does the proof address the specified original problem?** **Yes.**
   - Catalog entry `JSP-000626` asks: *"Can cumulative three-term additive representation counts grow linearly with bounded error?"* and cites `[Va72] On the addition of sequences of integers — J. Number Theory (1972), 1--16` in `Publication details`.
   - `Set.indicatorOne`, `AdditiveCombinatorics.sumConv`, `Erdos764.tripleRep`, `Erdos764.erdos_764`, and `Erdos764.erdos_764.variants.vaughan` in `JSP000626/Defs.lean` and `JSP000626/Main.lean` match `FormalConjecturesForMathlib` and `FormalConjectures/ErdosProblems/764.lean` definitionally (`rfl`).
   - In addition, `verification/SemanticBridge.lean` (`lake env lean --trust=0 verification/SemanticBridge.lean`, exit code 0) machine-checks without modifying any proof file that Commit `9632f92056cf15ba6fbba3eb499c356fb5d5154c` also establishes the convolution-free classical ordered-triple cardinality formulations (`classical_erdos_764_vaughan` and `classical_erdos_764`) counting $(a, b, d) \in A^3$ with $a + b + d \le N$.
2. **Did the specified commit actually pass verification?** **Yes.**
   - Checked exact proof commit: `9632f92056cf15ba6fbba3eb499c356fb5d5154c`.
   - `lake exe cache get && lake build` succeeded across all 18,260 jobs with 0 errors and 0 warnings.
   - `lake env lean --trust=0 JSP000626.lean` and `lake env lean --trust=0 verification/SemanticBridge.lean` exited with code 0.
   - `lake exe axioms --root JSP000626` audited all 5 local modules (113 declarations) and 11,125 dependency modules with 0 duplicate declarations, 0 megatheorems, and `axioms-used: ["propext","Classical.choice","Quot.sound"]`.
   - `lake exe runLinter --no-build` passed across all 5 modules (289 declarations, 19 linters), and `lake exe module-system JSP000626` passed cleanly.
   - `skills/lean-verify/scripts/audit.py` (`script_sha256: 5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`) verified all four exported target declarations (`Erdos764.erdos_764`, `Erdos764.erdos_764.variants.vaughan`, `JSP000626.erdos_764_quarter_power`, `JSP000626.exists_weightedEnergy_lower`) with `mechanical_status = "standard_axioms_only"` and `inputs_stable = true`.
3. **Does it fully solve the original problem?** **Yes.**
   - Both Erdős's `O(1)` problem statement and Vaughan's stronger `o(N^(1/4) / √(log N))` impossibility theorem are completely formalized from standard axioms without unproved assumptions, for arbitrary (finite or infinite) subsets $A \subseteq \mathbb{N}$ and arbitrary $c > 0$.
   - Zero `sorry`, zero `admit`, zero custom `axiom` declarations, zero `@[megatheorem]` assumptions, and zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies exist anywhere in the transitive closure.
4. **Does it meet the Lean completeness requirements for this verification?** **Meets.**

## Verification Levels Completed & Limitations

- **Static & statement review**: Completed against `JSP-000626` (`problems/catalog-0601-0700.md`), `[Va72]`, Yan's radial-derivative weighted mean-square method (`arXiv:2611.30890`), and `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/764.lean`).
- **Actual Lean execution & transitive axiom audit**: Completed with `leanprover/lean4:v4.36.0`, `lake build`, `#guard_msgs in #print axioms` inside `JSP000626.lean`, standalone classical semantic-bridge check, and `skills/lean-verify/scripts/audit.py`.
- **Trust-zero check & external checker note**: `lake env lean --trust=0 JSP000626.lean` and `lake env lean --trust=0 verification/SemanticBridge.lean` passed (exit code 0). Note on `leanchecker`: in `leanprover/lean4:v4.36.0`, invoking `leanchecker` directly on downstream `module`-system `.olean` files crashes with signal 11 (exit 139), a toolchain binary limitation on `module` headers rather than a proof error; transitive axiom inspection (`#print axioms`) and `--trust=0` elaboration both pass cleanly.
- **Cache provenance**: Upstream `.olean` caches for `FormalPapers` (`91adefe6461210c45db016e24d90cbff62062886`), `TauCeti` (`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`), and `mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) were hydrated from Google DeepMind's official `lake exe cache get` release artifacts, and all `JSP000626.*` modules were compiled from clean source.

## Target & File Hashes (Commit `9632f92056cf15ba6fbba3eb499c356fb5d5154c`)

- `lean-toolchain` (`leanprover/lean4:v4.36.0`): `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a`
- `lakefile.toml`: `2d0550200e5e5c8610ca0df403e40731458c9682bd48f2446b4db168ff76c386`
- `lake-manifest.json`: `aef28f2cd3f5930e3c6368a8a2d7828d5133ead0f6aec811aff7e85d22375709`
- `JSP000626/Defs.lean`: `d923309fe3d2617140ac17afee5ea8ce004ed231b6b51a9c3fb595a64563ce8d`
- `JSP000626/FourierKernel.lean`: `e83817cc94be00bcc5e63686d1b908a1f9231a6b1833a011eb1a7f42740b9efd`
- `JSP000626/RadialEstimate.lean`: `0dd4b016dfdd28841049609f6e43c99079e349bb6ad11849531c3892f5bbeb2f`
- `JSP000626/Main.lean`: `616858c56121b5d3f8db0098991d6bd3ece880af5fe1efe6d7c94ef9f1d1778b`
- `JSP000626.lean`: `db5631e3e7eaf0dda9a99ade6f390834c825b83a820ef04406c4e54c0c07bc8d`

| Target Declaration | Status | Transitive Axioms |
| --- | --- | --- |
| `Erdos764.erdos_764` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `Erdos764.erdos_764.variants.vaughan` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000626.erdos_764_quarter_power` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `JSP000626.exists_weightedEnergy_lower` | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
