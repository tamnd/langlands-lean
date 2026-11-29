/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.PSZetaCoeffSpanProof
import Langlands.Local.PSLFactorSteinbergProof

/-!
# The L-factors of the non-supercuspidal representations of GL(2)

This file collects the results of `Langlands/Local/PSZetaRealizeProof.lean`, `Langlands/Local/PSZetaCoeffSpanProof.lean`, `Langlands/Local/PSZetaProps.lean` and `Langlands/Local/PSLFactorSteinbergProof.lean`.

## Main results

* `Langlands.LocalGL2.psLFactorIrreducible_holds`: `PSLFactorIrreducible K`. The L-factor of an irreducible principal series of $(\chi_1, \chi_2)$ is $L(s, \chi_1) L(s, \chi_2)$.
* `Langlands.LocalGL2.psLFactorSteinberg_of_good`: `PSLFactorSteinberg K` from the one open statement `Langlands.LocalGL2.PSStZetaGood K`.
* `Langlands.LocalGL2.nonSupercuspidalInputs_of_stZetaGood`: the structure `Langlands.LocalGL2.NonSupercuspidalInputs K` from `PSStZetaGood K`.

## References

* R. Godement and H. Jacquet, *Zeta functions of simple algebras*, LNM 260, Section 3.
* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Chapter 6, Section 26.
-/

universe u

namespace Langlands

namespace LocalGL2

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The L-factor of an irreducible principal series** (Godement and Jacquet, LNM 260, Section 3). It is $L(s, \chi_1) L(s, \chi_2)$. -/
theorem psLFactorIrreducible_holds : PSLFactorIrreducible K :=
  psLFactorIrreducible_of psZetaCoeffSpan_holds psZetaRealize_holds psZetaGenerates_holds

/-- **The L-factor of a twisted Steinberg representation** (Bushnell and Henniart, Section 26), from the one open statement `PSStZetaGood`. -/
theorem psLFactorSteinberg_of_good (hG : PSStZetaGood K) : PSLFactorSteinberg K :=
  psLFactorSteinberg_of psZetaCoeffSpan_holds psZetaRealize_holds hG

/-- **The inputs for the non-supercuspidal representations of GL(2)**, from the one open statement `PSStZetaGood`. -/
theorem nonSupercuspidalInputs_of_stZetaGood (hG : PSStZetaGood K) : NonSupercuspidalInputs K :=
  nonSupercuspidalInputs_of_lFactor K psLFactorIrreducible_holds (psLFactorSteinberg_of_good hG)

end LocalGL2

end Langlands
