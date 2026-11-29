/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.GL2Reduction
import Langlands.Local.TameGalois
import Langlands.Local.WeilGroupOpen
import Langlands.Reciprocity.Exists
import Langlands.Reciprocity.Unique
import Langlands.Ported.NYLL.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.NormRestriction

/-!
# The conjugation and norm compatibilities of the local Artin maps

This file proves `ArtinNormCompat F L` for a finite separable extension `L` of `F` in `F̄`
(`artinNormCompat_holds`) and `ArtinConjCompat F L` for a finite extension `L` of `F` in `F̄`
(`artinConjCompat_holds`). Both reduce, through the uniqueness of the local Artin map, to the
finite Artin maps of the port. For the norm this is the norm restriction theorem on the compositum
`LM` of `L` with a finite abelian extension `M` of `F`. For the conjugation this is the semilinear
naturality theorem for the isomorphism `g(N) ≅ N` given by `s ∈ W_F`. With them `ArtinCompat`
reduces to `ArtinTransferCompat` (`artinCompat_of_transfer`), and
`GaloisTameParametrization` to three inputs (`galoisTameParametrization_of_three`).
-/

open LocalClassFieldTheory LocalFieldTheory
open scoped ValuativeRel

universe u

set_option linter.unusedSectionVars false

namespace Langlands.LocalGL2

open Langlands.WeilGroup Langlands.WeilGroup.FiniteExt ValuativeRel

section Transport

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The finite abelian Artin maps commute with `K`-isomorphisms of the extensions. -/
theorem art_algEquiv {E E' : Type*} [Field E] [Field E'] [Algebra K E] [Algebra K E']
    [FiniteDimensional K E] [IsAbelianGalois K E] [FiniteDimensional K E'] [IsAbelianGalois K E']
    (ψ : E ≃ₐ[K] E') (x : Kˣ) (y : E) :
    abelianLocalArtinMonoidHom K E' x (ψ y) = ψ (abelianLocalArtinMonoidHom K E x y) := by
  let : Algebra E E' := ψ.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq' ψ.toAlgHom.comp_algebraMap.symm
  have h := DFunLike.congr_fun (abelianLocalArtinMonoidHom_restrict_tower K E E') x
  have h2 := AlgEquiv.restrictNormal_commutes (abelianLocalArtinMonoidHom K E' x) E y
  rw [MonoidHom.comp_apply] at h
  change _ = algebraMap E E' (abelianLocalArtinMonoidHom K E x y)
  rw [← h]
  exact h2.symm

/-- An element of `W_K` with class `rec_K(x)` acts on a finite abelian extension `E` of `K`, embedded
in `K̄`, through the finite Artin map of `E / K`. -/
theorem toGalois_apply_of_rec (E : Type*) [Field E] [Algebra K E] [FiniteDimensional K E]
    [IsAbelianGalois K E] (ι : E →ₐ[K] AlgebraicClosure K) (x : Kˣ) (w : WeilGroup K)
    (hw : (QuotientGroup.mk w : Ab K) = RecExists.recEquiv K x) (y : E) :
    RecUnique.gal K (toGalois K w) (ι y) =
      ι (abelianLocalArtinMonoidHom K E x y) := by
  set E₀ := ι.fieldRange
  let e : E ≃ₐ[K] E₀ := AlgEquiv.ofInjectiveField ι
  have : FiniteDimensional K E₀ := LinearEquiv.finiteDimensional e.toLinearEquiv
  have : IsAbelianGalois K E₀ := IsAbelianGalois.of_algHom e.symm.toAlgHom
  have h := RecExists.restrict_rec₀_apply K E₀ x (e y)
  rw [← RecExists.recEquiv_apply, ← hw, Ab.restrict_mk] at h
  have h1 : ((WeilGroup.restrict K E₀ w (e y) : E₀) : AlgebraicClosure K) =
      RecUnique.gal K (toGalois K w) (ι y) :=
    AlgEquiv.restrictNormalHom_apply _ _ _
  rw [h1] at h
  rw [h]
  have h2 : abelianLocalArtinMap K (RecExists.L' K E₀) x =
      abelianLocalArtinMonoidHom K (RecExists.L' K E₀) x :=
    DFunLike.congr_fun (abelianLocalArtinMap_toMonoidHom K (RecExists.L' K E₀)) x
  rw [h2]
  have h3 := art_algEquiv K (e.trans (RecExists.φ K E₀)) x y
  rw [AlgEquiv.trans_apply] at h3
  rw [h3, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  rfl

end Transport

section Compositum

open Polynomial

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
variable (L : IntermediateField F Ω) (M : IntermediateField F Ω) [FiniteDimensional F M]
  [IsAbelianGalois F M]

/-- A separable polynomial with splitting field `M`. -/
noncomputable def splitPoly : F[X] :=
  (IsGalois.is_separable_splitting_field (F := F) (E := M)).choose

theorem splitPoly_separable : (splitPoly M).Separable :=
  (IsGalois.is_separable_splitting_field (F := F) (E := M)).choose_spec.1

instance splitPoly_isSplittingField : (splitPoly M).IsSplittingField F M :=
  (IsGalois.is_separable_splitting_field (F := F) (E := M)).choose_spec.2

theorem eq_adjoin_splitPoly : M = IntermediateField.adjoin F ((splitPoly M).rootSet Ω) :=
  (IntermediateField.isSplittingField_iff.mp (splitPoly_isSplittingField M)).2

/-- The compositum `L M`, as an extension of `L`. -/
noncomputable def compL : IntermediateField L Ω :=
  IntermediateField.adjoin L ((splitPoly M).rootSet Ω)

theorem subset_compL : ((splitPoly M).rootSet Ω : Set Ω) ⊆ compL L M :=
  IntermediateField.subset_adjoin L _

theorem le_compL : M ≤ (compL L M).restrictScalars F := by
  intro y hy
  rw [eq_adjoin_splitPoly M] at hy
  exact (IntermediateField.adjoin_le_iff.mpr (subset_compL L M) :
    IntermediateField.adjoin F ((splitPoly M).rootSet Ω) ≤ (compL L M).restrictScalars F) hy

instance compL_isSplittingField :
    ((splitPoly M).map (algebraMap F L)).IsSplittingField L (compL L M) := by
  have h := IntermediateField.adjoin_rootSet_isSplittingField (K := L) (L := Ω)
    (p := (splitPoly M).map (algebraMap F L)) (IsAlgClosed.splits _)
  rw [rootSet_map] at h
  exact h

instance : FiniteDimensional L (compL L M) :=
  IsSplittingField.finiteDimensional _ ((splitPoly M).map (algebraMap F L))

instance : IsGalois L (compL L M) :=
  IsGalois.of_separable_splitting_field (p := (splitPoly M).map (algebraMap F L))
    ((splitPoly_separable M).map)

/-- `M` as a subfield of `L M`. -/
noncomputable instance algebraCompL : Algebra M (compL L M) :=
  (IntermediateField.inclusion (le_compL L M)).toRingHom.toAlgebra

instance : IsScalarTower F M (compL L M) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem algebraMap_compL_val (y : M) :
    ((algebraMap M (compL L M) y : compL L M) : Ω) = (y : Ω) :=
  rfl

open scoped IsMulCommutative in
instance : IsAbelianGalois L (compL L M) := by
  refine { is_comm := ⟨fun g h => ?_⟩ }
  let res : Gal(compL L M/L) →* Gal(M/F) :=
    (AlgEquiv.restrictNormalHom M).comp (AlgEquiv.restrictScalarsHom F)
  have key : ∀ (g : Gal(compL L M/L)) (y : M),
      g (algebraMap M (compL L M) y) = algebraMap M (compL L M) (res g y) := fun g y =>
    (AlgEquiv.restrictNormal_commutes (g.restrictScalars F) M y).symm
  have hcomm : res g * res h = res h * res g := mul_comm _ _
  apply AlgEquiv.coe_toAlgHom_injective
  refine IntermediateField.algHom_ext_of_eq_adjoin L rfl fun z hz => ?_
  have hzM : z ∈ M := by
    rw [eq_adjoin_splitPoly M]
    exact IntermediateField.subset_adjoin F _ hz
  change (g * h) (algebraMap M (compL L M) ⟨z, hzM⟩) = (h * g) (algebraMap M (compL L M) ⟨z, hzM⟩)
  rw [key, key, map_mul, map_mul, hcomm]

end Compositum

section Conj

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
variable {L : IntermediateField F Ω} (g : Ω ≃ₐ[F] Ω) (ρ : L ≃+* L)
  (hρ : ∀ a : L, g (a : Ω) = ((ρ a : L) : Ω))

include hρ in
theorem le_conjField (N : IntermediateField L Ω) :
    L ≤ (N.restrictScalars F).map (g : Ω →ₐ[F] Ω) := by
  intro y hy
  refine ⟨((ρ.symm ⟨y, hy⟩ : L) : Ω), N.algebraMap_mem (ρ.symm ⟨y, hy⟩), ?_⟩
  change g _ = y
  rw [hρ, RingEquiv.apply_symm_apply]

/-- The image `g(N)` of an extension `N` of `L` under an automorphism `g` of `Ω` with
`g(L) = L`. -/
noncomputable def conjField (N : IntermediateField L Ω) : IntermediateField L Ω :=
  IntermediateField.extendScalars (le_conjField g ρ hρ N)

theorem mem_conjField {N : IntermediateField L Ω} {z : Ω} (hz : z ∈ N) :
    g z ∈ conjField g ρ hρ N :=
  ⟨z, hz, rfl⟩

theorem symm_mem_of_mem_conjField {N : IntermediateField L Ω} {z : Ω}
    (hz : z ∈ conjField g ρ hρ N) : g.symm z ∈ N := by
  obtain ⟨y, hy, rfl⟩ := hz
  change g.symm (g y) ∈ N
  rwa [AlgEquiv.symm_apply_apply]

/-- The map `g : N → g(N)`. -/
noncomputable def conjEquiv (N : IntermediateField L Ω) : N ≃+* conjField g ρ hρ N where
  toFun z := ⟨g z, mem_conjField g ρ hρ z.2⟩
  invFun z := ⟨g.symm z, symm_mem_of_mem_conjField g ρ hρ z.2⟩
  left_inv z := Subtype.ext (g.symm_apply_apply (z : Ω))
  right_inv z := Subtype.ext (g.apply_symm_apply (z : Ω))
  map_mul' a b := Subtype.ext (map_mul g (a : Ω) b)
  map_add' a b := Subtype.ext (map_add g (a : Ω) b)

theorem conjEquiv_val (N : IntermediateField L Ω) (z : N) :
    ((conjEquiv g ρ hρ N z : conjField g ρ hρ N) : Ω) = g z :=
  rfl

theorem conjEquiv_symm_val (N : IntermediateField L Ω) (z : conjField g ρ hρ N) :
    (((conjEquiv g ρ hρ N).symm z : N) : Ω) = g.symm z :=
  rfl

theorem conjEquiv_comm (N : IntermediateField L Ω) (a : L) :
    conjEquiv g ρ hρ N (algebraMap L N a) = algebraMap L (conjField g ρ hρ N) (ρ a) :=
  Subtype.ext (hρ a)

theorem conjEquiv_comp (N : IntermediateField L Ω) :
    (algebraMap L (conjField g ρ hρ N)).comp (ρ : L →+* L) =
      ((conjEquiv g ρ hρ N : N ≃+* conjField g ρ hρ N) : N →+* conjField g ρ hρ N).comp
        (algebraMap L N) :=
  RingHom.ext fun a => (conjEquiv_comm g ρ hρ N a).symm

instance conjField_finiteDimensional (N : IntermediateField L Ω) [FiniteDimensional L N] :
    FiniteDimensional L (conjField g ρ hρ N) :=
  Module.Finite.of_equiv_equiv ρ (conjEquiv g ρ hρ N) (conjEquiv_comp g ρ hρ N)

open scoped IsMulCommutative in
instance conjField_isAbelianGalois (N : IntermediateField L Ω) [IsAbelianGalois L N] :
    IsAbelianGalois L (conjField g ρ hρ N) := by
  have : IsGalois L (conjField g ρ hρ N) := IsGalois.of_equiv_equiv (conjEquiv_comp g ρ hρ N)
  let c := semilinearGaloisGroupCongr L L N (conjField g ρ hρ N) ρ (conjEquiv g ρ hρ N)
    (conjEquiv_comm g ρ hρ N)
  refine { is_comm := ⟨fun a b => c.symm.injective ?_⟩ }
  rw [map_mul, map_mul, mul_comm]

end Conj

section Main

/-- The map `rec_K` of `Langlands.RecExists.recEquiv` is a local Artin map. -/
theorem isLocalArtinMap_recEquiv (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : IsLocalArtinMap K (RecExists.recEquiv K) :=
  { uniformizer := RecExists.rec_uniformizer K
    surjective := fun L _ _ => RecExists.rec_surjective K L
    ker := fun L _ _ => RecExists.rec_ker K L }

/-- A normal subextension is stable under the automorphisms. -/
theorem mem_of_normal {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (M : IntermediateField F Ω) [Normal F M] (g : Ω ≃ₐ[F] Ω) {y : Ω} (hy : y ∈ M) : g y ∈ M := by
  rw [show g y = g (algebraMap M Ω ⟨y, hy⟩) from rfl, ← AlgEquiv.restrictNormal_commutes g M]
  exact SetLike.coe_mem _

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L]

/-- An element `w` of `W_L` with class `rec_L(x)` acts on a finite abelian extension `N` of `L`
in `F̄` through the finite Artin map of `N / L`. -/
theorem galoisHom_apply_of_rec (x : Lˣ) (w : WeilGroup L)
    (hw : (QuotientGroup.mk w : Ab L) = RecExists.recEquiv L x)
    (N : IntermediateField L (AlgebraicClosure F)) [FiniteDimensional L N] [IsAbelianGalois L N]
    (z : N) :
    RecUnique.gal F (toGalois F (weilHom F L w)) (z : AlgebraicClosure F) =
      (abelianLocalArtinMonoidHom L N x z : AlgebraicClosure F) := by
  let ι : N →ₐ[L] AlgebraicClosure L := (algClosureEquiv F L).symm.toAlgHom.comp N.val
  have h := toGalois_apply_of_rec L N ι x w hw z
  have h2 := galoisHom_apply F L (toGalois L w) ((algClosureEquiv F L).symm z)
  rw [AlgEquiv.apply_symm_apply] at h2
  change (show AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F from
    galoisHom F L (toGalois L w)) (z : AlgebraicClosure F) = _
  rw [h2]
  change algClosureEquiv F L (RecUnique.gal L (toGalois L w) (ι z)) = _
  rw [h]
  exact AlgEquiv.apply_symm_apply _ _

/-- An `F`-automorphism of `L` preserves the valuative relation of `L`. -/
theorem vle_algEquiv (τ : L ≃ₐ[F] L) (a b : L) : τ a ≤ᵥ τ b ↔ a ≤ᵥ b := by
  let : NontriviallyNormedField F := localFieldNontriviallyNormedField F
  let : IsUltrametricDist F := localFieldIsUltrametricDist F
  have h (c : L) : spectralNorm F L (τ c) = spectralNorm F L c :=
    (spectralNorm_eq_of_equiv τ c).symm
  change spectralNorm F L (τ a) ≤ spectralNorm F L (τ b) ↔ spectralNorm F L a ≤ spectralNorm F L b
  rw [h, h]

/-- An `F`-automorphism of `L` is compatible with the valuation of `L`. -/
theorem semilinearValuationCompatible_algEquiv (τ : L ≃ₐ[F] L) :
    SemilinearValuationCompatible L L τ.toRingEquiv := by
  let : Algebra L L := τ.toRingEquiv.toRingHom.toAlgebra
  refine ⟨fun a b => ?_⟩
  rw [Valuation.comap_apply, Valuation.comap_apply, ← Valuation.vle_iff_le,
    ← Valuation.vle_iff_le]
  exact (vle_algEquiv F L τ a b).symm

/-- The norm compatibility on one finite abelian extension `M` of `F`. -/
theorem norm_key [Algebra.IsSeparable F L] (x : Lˣ) (w : WeilGroup L)
    (hw : (QuotientGroup.mk w : Ab L) = RecExists.recEquiv L x) (w₀ : WeilGroup F)
    (hw₀ : (QuotientGroup.mk w₀ : Ab F) = RecExists.recEquiv F (normUnits F L x))
    (M : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F M] [IsAbelianGalois F M]
    (y : AlgebraicClosure F) (hy : y ∈ M) :
    RecUnique.gal F (toGalois F (weilHom F L w)) y = RecUnique.gal F (toGalois F w₀) y := by
  rw [show y = M.val ⟨y, hy⟩ from rfl, toGalois_apply_of_rec F M M.val _ w₀ hw₀]
  set N := compL L M
  have h1 := galoisHom_apply_of_rec F L x w hw N
  have h3 := DFunLike.congr_fun (abelianLocalArtinMonoidHom_norm_restriction F L M N) x
  simp only [MonoidHom.comp_apply] at h3
  have h4 := AlgEquiv.restrictNormal_commutes
    ((abelianLocalArtinMonoidHom L N x).restrictScalars F) M ⟨y, hy⟩
  have h5 : normUnits F L x = LocalFieldTheory.normUnits F L x := rfl
  rw [h5, ← h3]
  calc RecUnique.gal F (toGalois F (weilHom F L w)) (M.val ⟨y, hy⟩)
      = RecUnique.gal F (toGalois F (weilHom F L w))
          ((algebraMap M N ⟨y, hy⟩ : N) : AlgebraicClosure F) := rfl
    _ = (abelianLocalArtinMonoidHom L N x (algebraMap M N ⟨y, hy⟩) : AlgebraicClosure F) := h1 _
    _ = _ := congrArg (fun z : N => (z : AlgebraicClosure F)) h4.symm

/-- The conjugation compatibility on one finite abelian extension `N` of `L`. -/
theorem conj_key (s : WeilGroup F) (τ : L ≃ₐ[F] L)
    (hτ : ∀ y : L, ((τ y : L) : AlgebraicClosure F) = toGalois F s • (y : AlgebraicClosure F))
    (x : Lˣ) (w w' w₁ : WeilGroup L) (hw' : weilHom F L w' = s * weilHom F L w * s⁻¹)
    (hw : (QuotientGroup.mk w : Ab L) = RecExists.recEquiv L x)
    (hw₁ : (QuotientGroup.mk w₁ : Ab L) = RecExists.recEquiv L (unitsMap τ x))
    (N : IntermediateField L (AlgebraicClosure F)) [FiniteDimensional L N] [IsAbelianGalois L N]
    (z : AlgebraicClosure F) (hz : z ∈ N) :
    RecUnique.gal F (toGalois F (weilHom F L w')) z =
      RecUnique.gal F (toGalois F (weilHom F L w₁)) z := by
  set g := RecUnique.gal F (toGalois F s)
  have hg (a : L) : g (a : AlgebraicClosure F) = ((τ a : L) : AlgebraicClosure F) :=
    (hτ a).symm
  have hgi (a : L) : g.symm (a : AlgebraicClosure F) =
      ((τ.toRingEquiv.symm a : L) : AlgebraicClosure F) := by
    rw [AlgEquiv.symm_apply_eq]
    exact ((hg _).trans (by rw [show τ (τ.toRingEquiv.symm a) = a from τ.apply_symm_apply a])).symm
  set N'' := conjField g.symm τ.toRingEquiv.symm hgi N
  set e := conjEquiv g.symm τ.toRingEquiv.symm hgi N
  have hcomm (a : L) : e.symm (algebraMap L N'' a) = algebraMap L N (τ.toRingEquiv a) :=
    Subtype.ext (hg a)
  have hA := abelianLocalArtinMonoidHom_semilinear_action L L N'' N τ.toRingEquiv e.symm hcomm
    (semilinearValuationCompatible_algEquiv F L τ) x (e ⟨z, hz⟩)
  rw [RingEquiv.symm_apply_apply] at hA
  have h1 := galoisHom_apply_of_rec F L x w hw N'' (e ⟨z, hz⟩)
  have h2 := galoisHom_apply_of_rec F L (unitsMap τ x) w₁ hw₁ N ⟨z, hz⟩
  rw [h2, hw', map_mul, map_mul, map_inv]
  change g (RecUnique.gal F (toGalois F (weilHom F L w)) (g.symm z)) = _
  change g (RecUnique.gal F (toGalois F (weilHom F L w)) ((e ⟨z, hz⟩ : N'') : _)) = _
  rw [h1]
  exact congrArg (fun y : N => (y : AlgebraicClosure F)) hA

/-- **The norm compatibility of the local Artin maps** (Serre, Local fields, Chapter XI, Section 3). For a finite separable extension `L` of `F` in `F̄`, the inclusion `W_L → W_F` corresponds to the norm `N_{L/F}` through the local Artin maps. -/
theorem artinNormCompat_holds [Algebra.IsSeparable F L] : ArtinNormCompat F L := by
  intro artF hF artL hL x w hw
  rw [isLocalArtinMap_unique F artF _ hF (isLocalArtinMap_recEquiv F)]
  rw [isLocalArtinMap_unique L artL _ hL (isLocalArtinMap_recEquiv L)] at hw
  obtain ⟨w₀, hw₀⟩ := QuotientGroup.mk_surjective (RecExists.recEquiv F (normUnits F L x))
  rw [← hw₀]
  have h1 : (QuotientGroup.mk (weilHom F L w * w₀⁻¹) : Ab F) = 1 := by
    apply toGaloisAb_injective F
    rw [toGaloisAb_mk, map_one, QuotientGroup.eq_one_iff]
    apply RecUnique.mem_closure_commutator_of_forall (F := F) (Ω := AlgebraicClosure F)
    intro M _ _ y hy
    have hy' : RecUnique.gal F (toGalois F w₀⁻¹) y ∈ M := mem_of_normal M _ hy
    have h := norm_key F L x w hw w₀ hw₀ M _ hy'
    rw [map_mul]
    change RecUnique.gal F (toGalois F (weilHom F L w)) (RecUnique.gal F (toGalois F w₀⁻¹) y) = y
    rw [h, map_inv]
    exact AlgEquiv.apply_symm_apply _ y
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at h1
  exact h1

/-- `W_L` acts on `L̄` and on `F̄` compatibly with `algClosureEquiv F L`. -/
theorem gal_weilHom_algClosureEquiv (v : WeilGroup L) (u : AlgebraicClosure L) :
    RecUnique.gal F (toGalois F (weilHom F L v)) (algClosureEquiv F L u) =
      algClosureEquiv F L (RecUnique.gal L (toGalois L v) u) :=
  galoisHom_apply F L (toGalois L v) u

/-- **Functoriality of the Artin map under conjugation** (Serre, Local fields, Chapter XI, Section 3). For `s ∈ W_F` acting on `L` by `τ`, the conjugation by `s` on `W_L` corresponds to `τ` on `L^×` through the local Artin map of `L`. -/
theorem artinConjCompat_holds : ArtinConjCompat F L := by
  intro art hart s τ hτ x w w' hw' hw
  rw [isLocalArtinMap_unique L art _ hart (isLocalArtinMap_recEquiv L)] at hw ⊢
  obtain ⟨w₁, hw₁⟩ := QuotientGroup.mk_surjective (RecExists.recEquiv L (unitsMap τ x))
  rw [← hw₁]
  have h1 : (QuotientGroup.mk (w' * w₁⁻¹) : Ab L) = 1 := by
    apply toGaloisAb_injective L
    rw [toGaloisAb_mk, map_one, QuotientGroup.eq_one_iff]
    apply RecUnique.mem_closure_commutator_of_forall (F := L) (Ω := AlgebraicClosure L)
    intro M _ _ y hy
    let e : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure F := algClosureEquiv F L
    let N : IntermediateField L (AlgebraicClosure F) := M.map e.toAlgHom
    let eN : M ≃ₐ[L] N := IntermediateField.equivMap M e.toAlgHom
    have : FiniteDimensional L N := LinearEquiv.finiteDimensional eN.toLinearEquiv
    have : IsAbelianGalois L N := IsAbelianGalois.of_algHom eN.symm.toAlgHom
    have key (u : AlgebraicClosure L) (hu : u ∈ M) :
        RecUnique.gal L (toGalois L w') u = RecUnique.gal L (toGalois L w₁) u := by
      apply e.injective
      rw [← gal_weilHom_algClosureEquiv, ← gal_weilHom_algClosureEquiv]
      exact conj_key F L s τ hτ x w w' w₁ hw' hw hw₁ N (e u) ⟨u, hu, rfl⟩
    have hy' : RecUnique.gal L (toGalois L w₁⁻¹) y ∈ M := mem_of_normal M _ hy
    rw [map_mul]
    change RecUnique.gal L (toGalois L w') (RecUnique.gal L (toGalois L w₁⁻¹) y) = y
    rw [key _ hy', map_inv]
    exact AlgEquiv.apply_symm_apply _ y
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at h1
  exact h1

/-- `ArtinCompat` reduces to the transfer compatibility of the quadratic separable extensions. -/
theorem artinCompat_of_transfer (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (h : ∀ (L : IntermediateField K (AlgebraicClosure K)) [Algebra.IsQuadraticExtension K L]
      [Algebra.IsSeparable K L], ArtinTransferCompat K L) :
    ArtinCompat K :=
  fun L _ _ => ⟨artinConjCompat_holds K L, artinNormCompat_holds K L, h L⟩

/-- `GaloisTameParametrization` reduces to the three inputs of
`Langlands.LocalGL2.GaloisTameRemainingInputs` other than the conjugation compatibility. -/
theorem galoisTameParametrization_of_three (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (tame : TameInertiaProcyclic K)
    (indexTwo : OpenIndexTwoQuad K) (wildArtin : WildArtinUnits K) :
    GaloisTameParametrization K :=
  galoisTameParametrization_of_remainingInputs
    ⟨fun L _ _ => artinConjCompat_holds K L, tame, indexTwo, wildArtin⟩

end Main

end Langlands.LocalGL2
