/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.LocalLanglandsOddUncovered
import Langlands.Local.UncoveredExhaustion

/-!
# The odd local Langlands correspondence for $GL_2$

This file proves the local Langlands correspondence for $GL_2$ over a nonarchimedean local field $K$ with $2 \ne 0$ in the residue field $k_K$. All of the inputs are now proved.

## Main results

* `Langlands.LocalGL2.tameTypeInputs`: the inputs on cuspidal types hold.
* `Langlands.LocalGL2.tameParametrizationGL2`: the tame pairs parametrize the supercuspidal representations of $GL_2(K)$.
* `Langlands.localLanglandsGL2_odd`: `Langlands.LocalLanglandsGL2Odd` holds.

## Proof notes

The last input is `Langlands.LocalGL2.uncoveredParametrization`. We apply `Langlands.localLanglandsGL2_odd_of_uncovered` to it.

## Still open

* Nothing in this file.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Grundlehren 335, Springer, 2006.
-/

universe u

namespace Langlands

namespace LocalGL2

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The inputs on cuspidal types hold for each nonarchimedean local field $K$. -/
theorem tameTypeInputs : TameTypeInputs K :=
  tameTypeInputs_of_uncovered K (uncoveredParametrization K)

/-- **The tame parametrization** (BH 19 and 20.2). Let $2 \ne 0$ in $k_K$. The tame pairs parametrize the supercuspidal representations of $GL_2(K)$, compatibly with central characters, twists and contragredients. -/
theorem tameParametrizationGL2 : TameParametrizationGL2 K :=
  tameParametrizationGL2_of_inputs (tameTypeInputs K)

end LocalGL2

/-- **The local Langlands correspondence for $GL_2$** (Kutzko 1980, BH Chapter 8). Let $K$ be a nonarchimedean local field with $2 \ne 0$ in $k_K$. There is a Langlands family of bijections for $GL_1(K)$ and $GL_2(K)$. -/
theorem localLanglandsGL2_odd : LocalLanglandsGL2Odd.{u} :=
  localLanglandsGL2_odd_of_uncovered fun K _ _ _ _ => LocalGL2.uncoveredParametrization K

end Langlands
