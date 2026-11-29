/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.ArtinCompatProof
import Langlands.Local.OpenIndexTwoProof
import Langlands.Local.TameInertiaProof
import Langlands.Local.WildArtinProof

/-!
# The Galois tame parametrization

This file proves `GaloisTameParametrization K` (`galoisTameParametrization_holds`) from its three
inputs: the tame inertia group is procyclic (`tameInertiaProcyclic_holds`), each open subgroup of
index 2 of `W_K` is the Weil group of a quadratic separable extension (`openIndexTwoQuad_holds`),
and the wild inertia group is the image of the principal units under the Artin maps
(`wildArtinUnits_holds`).
-/

universe u

namespace Langlands.LocalGL2

/-- **The Galois tame parametrization** (Bushnell and Henniart, 34.1). For `p` odd, each irreducible
two-dimensional Weil-Deligne representation of `W_K` is some `σ(L, ξ)`, and `σ(L, ξ)` determines `L`. -/
theorem galoisTameParametrization_holds (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : GaloisTameParametrization K :=
  galoisTameParametrization_of_three K (tameInertiaProcyclic_holds K) (openIndexTwoQuad_holds K)
    (wildArtinUnits_holds K)

end Langlands.LocalGL2
