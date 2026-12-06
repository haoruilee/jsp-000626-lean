/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import JSP000626.Defs
public import JSP000626.FourierKernel
public import JSP000626.RadialEstimate
public import JSP000626.Main

/-!
# JSP-000626: Erdős Problem #764 (Vaughan's Theorem on 3-Fold Additive Convolutions)

Root entry point re-exporting the complete `sorry`-free, standard-axiom-only Lean 4 (`v4.36.0`)
resolution of `JSP-000626` (Erdős Problem #764):
* `Erdos764.erdos_764` (`=O[atTop] fun _ ↦ (1 : ℝ)`)
* `Erdos764.erdos_764.variants.vaughan` (`=o[atTop] fun N ↦ (N : ℝ) ^ (1 / 4 : ℝ) / √(Real.log N)`)
* `JSP000626.erdos_764_quarter_power` (`=O[atTop] fun N ↦ (N : ℝ) ^ (1 / 4 : ℝ)`)
-/

@[expose] public section

/-- info: 'Erdos764.erdos_764' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos764.erdos_764

/-- info: 'Erdos764.erdos_764.variants.vaughan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos764.erdos_764.variants.vaughan

/-- info: 'JSP000626.erdos_764_quarter_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JSP000626.erdos_764_quarter_power
