/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.ArtinTransferProof
import Langlands.Local.CIndAdmissible
import Langlands.Local.GaloisTameProof
import Langlands.Local.RectifierProof
import Langlands.Local.SupercuspidalZetaLaurentProof
import Langlands.Local.TypeCharAgree
import Langlands.Local.TypeContragredient
import Langlands.Local.TypeNormalizerProps

/-!
# The odd local Langlands correspondence from the uncovered pairs

This file collects the proved inputs of `Langlands.localLanglandsGL2_odd_of_four`. Each of them holds with no hypothesis, except for one field of `Langlands.LocalGL2.TameTypeInputs`: the parametrization of the pairs that are not covered by the tame data. So the local Langlands correspondence for $GL_2$ with $p$ odd follows from `Langlands.LocalGL2.UncoveredParametrization` alone.

## Main results

* `Langlands.LocalGL2.tameTypeInputs_of_uncovered`: the inputs on cuspidal types, from `Langlands.LocalGL2.UncoveredParametrization`.
* `Langlands.localLanglandsGL2_odd_of_uncovered`: `Langlands.LocalLanglandsGL2Odd` from `Langlands.LocalGL2.UncoveredParametrization` for each $K$.

## Proof

The inputs are `Langlands.LocalGL2.artinCompat_holds`, `Langlands.LocalGL2.galoisTameParametrization_holds`, `Langlands.LocalGL2.rectifier_holds`, and `Langlands.LocalGL2.tameParametrizationGL2_of_inputs` applied to the inputs on cuspidal types. Of those, `Langlands.LocalGL2.cIndSupercuspidal`, `Langlands.LocalGL2.typeRepInjective_holds`, `Langlands.LocalGL2.typeRepIndependent` and `Langlands.LocalGL2.typeRepContragredient` are proved.

## Still open

* Nothing in this file. `Langlands.LocalGL2.uncoveredParametrization` proves the hypothesis, and `Langlands.localLanglandsGL2_odd` is the result with no hypothesis.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Grundlehren 335, Springer, 2006.
-/

universe u

namespace Langlands

namespace LocalGL2

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The inputs on cuspidal types hold once the pairs that are not covered are parametrized: the other four fields are proved. -/
theorem tameTypeInputs_of_uncovered (h : UncoveredParametrization K) : TameTypeInputs K :=
  ⟨cIndSupercuspidal K, typeRepInjective_holds (K := K), typeRepIndependent (K := K),
    typeRepContragredient K, h⟩

end LocalGL2

/-- **The odd local Langlands correspondence from the uncovered pairs.** If `Langlands.LocalGL2.UncoveredParametrization` holds for each nonarchimedean local field $K$, then `Langlands.LocalLanglandsGL2Odd` holds. -/
theorem localLanglandsGL2_odd_of_uncovered
    (h : ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K], LocalGL2.UncoveredParametrization K) :
    LocalLanglandsGL2Odd.{u} :=
  localLanglandsGL2_odd_of_four fun K _ _ _ _ _ =>
    ⟨LocalGL2.artinCompat_holds K,
      LocalGL2.tameParametrizationGL2_of_inputs (K := K) (LocalGL2.tameTypeInputs_of_uncovered K (h K)),
      LocalGL2.galoisTameParametrization_holds K, LocalGL2.rectifier_holds (K := K)⟩

end Langlands
