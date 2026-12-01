/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Statements.LocalLanglands

/-!
# The local Langlands correspondence for GL(2), p odd

This file pins the statement `Langlands.LocalLanglandsGL2Odd`. It is the statement of the top theorem `Langlands.localLanglandsGL2_odd` of milestone S5 (spec 14.2). The theorem is proved in `Langlands.Local.LocalLanglandsOdd`.

## Main definitions

* `Langlands.LocalLanglandsGL2Odd`: the local Langlands correspondence for $GL_m(K)$, $m \le 2$, for all nonarchimedean local fields $K$ whose residue characteristic is not $2$.

## Implementation notes

The statement is `Langlands.LocalLanglandsGL 2` with one more hypothesis: $2$ is not zero in the residue field $k_K$. So it asks for the conditions of `Langlands.IsLanglandsFamily`. These conditions have no ε-factors and no uniqueness clause, so they do not determine $\mathrm{rec}_2$. The checks F2, F3 and F4 of spec 06.3 are in `Langlands.Fidelity.LocalLanglandsGL2Odd`.

## Still open

* The case of residue characteristic $2$, which is `Langlands.LocalLanglandsGL 2`.

## References

* P. Kutzko, The Langlands conjecture for GL_2 of a local field, Annals of Math. 112 (1980).
* C. J. Bushnell, G. Henniart, The local Langlands conjecture for GL(2), Grundlehren 335, Springer, 2006, chapter 8.
-/

namespace Langlands

open ValuativeRel

universe u

/-- **The local Langlands correspondence for $GL_2$, $p$ odd** (Kutzko; Bushnell and Henniart, The local Langlands conjecture for GL(2), Chapter 8). For each nonarchimedean local field $K$ whose residue characteristic is not $2$, and each local Artin map $\mathrm{art}_K$, there are bijections $\mathrm{rec}_m : \mathrm{Irr}(GL_m(K)) \to \mathrm{WD}_m(W_K)$ for $m \le 2$ with the conditions of `Langlands.IsLanglandsFamily`. This is `Langlands.LocalLanglandsGL` for $n = 2$, for the fields $K$ with $2 \neq 0$ in $k_K$. The statement asserts existence only. It has no ε-factors and no uniqueness clause, so it does not determine $\mathrm{rec}_2$ on the supercuspidal representations, where all L-factors are $1$. -/
def LocalLanglandsGL2Odd : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (art : Kˣ ≃ₜ* WeilGroup.Ab K), IsLocalArtinMap K art → (2 : 𝓀[K]) ≠ 0 →
      ∃ rec : ∀ m ≤ 2, IrrSmooth (GL (Fin m) K) ≃ WDIso K m, IsLanglandsFamily K art 2 rec

end Langlands
