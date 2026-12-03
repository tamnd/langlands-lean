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

The same inputs hold with no hypothesis on $p$ (`galoisTameInputs_holds`). So the parameter map is injective on the classes of the pairs whose fields are tame over $K$, for each $p$ (`TamePair.mk_param_eq_iff_of_isTameQuadratic`). If $p = 2$, these are the unramified pairs, and the proof uses the uniqueness of the unramified quadratic extension.
-/

universe u

namespace Langlands.LocalGL2

open Langlands.WeilGroup Langlands.WeilGroup.FiniteExt Langlands.LocalField ValuativeRel

/-- **The Galois tame parametrization** (Bushnell and Henniart, 34.1). For `p` odd, each irreducible
two-dimensional Weil-Deligne representation of `W_K` is some `σ(L, ξ)`, and `σ(L, ξ)` determines `L`. -/
theorem galoisTameParametrization_holds (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : GaloisTameParametrization K :=
  galoisTameParametrization_of_three K (tameInertiaProcyclic_holds K) (openIndexTwoQuad_holds K)
    (wildArtinUnits_holds K)

/-- **The Galois inputs for each $p$.** The facts in `Langlands.LocalGL2.GaloisTameInputs` hold for each nonarchimedean local field $K$, with no hypothesis on the residue characteristic. -/
theorem galoisTameInputs_holds (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : GaloisTameInputs K :=
  GaloisTameOpenInputs.toGaloisTameInputs (GaloisTameRemainingInputs.toGaloisTameOpenInputs
    ⟨fun L _ _ => artinConjCompat_holds K L, tameInertiaProcyclic_holds K,
      openIndexTwoQuad_holds K, wildArtinUnits_holds K⟩)

/-- **The parameter determines a tame pair** (Bushnell and Henniart, 34.1). Let $P$ and $Q$ be admissible pairs whose fields are tame over $K$. Then $\sigma(P) \cong \sigma(Q)$ if and only if $P$ and $Q$ are $K$-isomorphic. There is no hypothesis on $p$. If $p = 2$, both fields are the unramified quadratic extension of $K$. -/
theorem TamePair.mk_param_eq_iff_of_isTameQuadratic {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {P Q : TamePair K}
    (hP : IsTameQuadratic K P.L) (hQ : IsTameQuadratic K Q.L) :
    WDIso.mk P.param = WDIso.mk Q.param ↔ P.Iso Q := by
  rcases P with ⟨L, ξ, hξ⟩
  rcases Q with ⟨L', ξ', hξ'⟩
  constructor
  · intro h
    have hiso := Quotient.exact h
    have hL : L = L' := eq_of_tameParam_iso_of_isTameQuadratic (galoisTameInputs_holds K)
      ⟨L, ξ, hξ⟩ ⟨L', ξ', hξ'⟩ hP hQ _ (isLocalArtinMap_artOf L) _ (isLocalArtinMap_artOf L') hiso
    subst hL
    exact exists_algEquiv_of_tameParam_iso (artinConjCompat_holds K L) (isLocalArtinMap_artOf L)
      hξ.smooth hξ'.smooth hiso
  · rintro ⟨j, hj⟩
    have hL := eq_of_algEquiv j
    subst hL
    exact Quotient.sound (tameParam_iso (artinConjCompat_holds K L) (isLocalArtinMap_artOf L)
      hξ.smooth hξ'.smooth j hj)

end Langlands.LocalGL2
