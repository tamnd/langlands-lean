/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.TameGalois
import Langlands.Ported.NYLL.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldNormResidueNaturality
import Langlands.Ported.NYLL.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.AmbientPrimeComparison
import Langlands.Ported.NYLL.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.Main
import Langlands.Ported.NYLL.ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.TransferNaturality

/-!
# The transfer and the finite local Artin maps

Let `K ⊆ K' ⊆ L'` be finite extensions of a nonarchimedean local field `K`, with `L' / K` Galois and
`L' / K'` abelian. The main result `transfer_localArtin` says that the transfer
`Gal(L'/K) → Gal(L'/K')^{ab}` sends the local Artin symbol of `a ∈ Kˣ` to the local Artin symbol of
the image of `a` in `K'ˣ`.

The proof realizes the tower `K ⊆ K' ⊆ L'` as a fixed-field tower in the separable closure of `K`
(`tower`). There the statement is the transfer-inclusion naturality of the port
(`LocalFixedFieldTransferTower.transfer_inclusion_commutes`). The three remaining steps compare the
fixed-field symbols with `localArtinMonoidHom`:

* `base_symbol`: for `L' / K`, by the embedding independence of the finite symbol;
* `mid_symbol`: for `L' / K'`, by the ambient comparison for abelian extensions;
* `transfer_side`: the abstract transfer is the transfer of `Gal(L'/K)` onto the image of
  `Gal(L'/K')`. This uses the naturality of the transfer along a surjection
  (`transfer_comp_subgroupMap`).
-/

open LocalClassFieldTheory LocalFieldTheory ClassFormation RamificationTheory
open scoped ValuativeRel IsMulCommutative

universe u₁ u₂ u₃

set_option linter.unusedSectionVars false

namespace Langlands.LocalGL2.TransferFinite

section TransferLemma

variable {P Q A : Type*} [Group P] [Group Q] [CommGroup A]

/-- Transfer is natural along a surjection whose kernel lies in the subgroup. -/
theorem transfer_comp_subgroupMap (f : P →* Q) (hf : Function.Surjective f) (H : Subgroup P)
    (hker : f.ker ≤ H) [H.FiniteIndex] (J : Subgroup Q) (hJ : H.map f = J) [J.FiniteIndex]
    (φ : J →* A) (p : P) :
    (φ.comp ((MulEquiv.subgroupCongr hJ).toMonoidHom.comp (f.subgroupMap H))).transfer p =
      φ.transfer (f p) := by
  subst hJ
  have hn := DFunLike.congr_fun
    (ClassFormation.abelianization_transfer_natural_of_surjective f hf H hker)
    (Group.Abelianization.of p)
  simp only [MonoidHom.comp_apply, Group.Abelianization.lift_apply_of,
    Group.Abelianization.map_of] at hn
  have e1 : φ.comp ((MulEquiv.subgroupCongr rfl).toMonoidHom.comp (f.subgroupMap H)) =
      ((Group.Abelianization.lift φ).comp (Group.Abelianization.map (f.subgroupMap H))).comp
        Group.Abelianization.of := by
    ext x
    rfl
  have e2 : φ = (Group.Abelianization.lift φ).comp Group.Abelianization.of := by
    ext x
    rfl
  rw [e1, transfer_comp, MonoidHom.comp_apply, hn]
  conv_rhs => rw [e2, transfer_comp]

end TransferLemma

/-- Abelianization is functorial for composites of isomorphisms, in any universes. -/
theorem abelianizationCongr_trans_apply {G H I : Type*} [Group G] [Group H] [Group I]
    (e : G ≃* H) (e₂ : H ≃* I) (z : Group.Abelianization G) :
    (e.trans e₂).abelianizationCongr z = e₂.abelianizationCongr (e.abelianizationCongr z) :=
  QuotientGroup.induction_on z fun _ => rfl


variable (K : Type u₁) (K' : Type u₂) (L' : Type u₃)
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  [Field L'] [Algebra K K'] [Algebra K' L'] [Algebra K L'] [IsScalarTower K K' L']
  [FiniteDimensional K K'] [Algebra.IsSeparable K K']
  [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation K')]
  [FiniteDimensional K L'] [IsGalois K L'] [FiniteDimensional K' L']

section Galois

variable [IsGalois K' L']


/-- The embedding of `L'` in the separable closure of `K`. -/
noncomputable def emb : L' →ₐ[K] SeparableClosure K := IsSepClosed.lift

/-- The separable closure of `K'` as the separable closure of `K`. -/
noncomputable def sepEquiv : ambientEmbeddedSeparableClosureEquiv K K' L' (emb K L') := by
  letI : Algebra K' (SeparableClosure K) :=
    ((emb K L').comp (IsScalarTower.toAlgHom K K' L')).toRingHom.toAlgebra
  letI : Algebra.IsSeparable K' (SeparableClosure K) :=
    Algebra.isSeparable_tower_top_of_isSeparable K K' (SeparableClosure K)
  letI : IsSepClosure K' (SeparableClosure K) := ⟨inferInstance, inferInstance⟩
  exact IsSepClosure.equiv K' (SeparableClosure K') (SeparableClosure K)

/-- The presentation of `L' / K'` in the separable closure of `K`. -/
noncomputable def pres : AmbientEmbeddedFixedFieldPresentation K K' L' (emb K L') :=
  ambientEmbeddedFixedFieldPresentation K K' L' (emb K L') (sepEquiv K K' L')

/-- The embedding of `K'` in the separable closure of `K`. -/
noncomputable abbrev embK' : K' →ₐ[K] SeparableClosure K :=
  (emb K L').comp (IsScalarTower.toAlgHom K K' L')

/-- The subgroup fixing `K'`. -/
noncomputable abbrev midG : ClosedSubgroup Gal(SeparableClosure K / K) :=
  closedFixingSubgroup K (SeparableClosure K) (embK' K K' L').fieldRange

/-- The subgroup fixing `L'`. -/
noncomputable abbrev topG : ClosedSubgroup Gal(SeparableClosure K / K) :=
  finiteGaloisClosedFixingSubgroupOfEmbedding K L' (emb K L')

/-- The top subgroup lies in the intermediate subgroup. -/
theorem top_le_mid : (topG K L').toSubgroup ≤ (midG K K' L').toSubgroup :=
  (pres K K' L').extension.below

/-- The intermediate subgroup lies in the base subgroup. -/
theorem mid_le_base : (midG K K' L').toSubgroup ≤ (intrinsicAbstractBase K).toSubgroup := by
  rw [intrinsicAbstractBase, closedFixingSubgroup_bot_eq_baseField]
  exact le_baseField _

/-- The top subgroup lies in the base subgroup. -/
theorem top_le_base : (topG K L').toSubgroup ≤ (intrinsicAbstractBase K).toSubgroup :=
  fixingSubgroupLeBase K (SeparableClosure K) (finiteGaloisFieldRangeOfEmbedding K L' (emb K L'))

/-- The tower `K ⊆ K' ⊆ L'` in the separable closure of `K`. -/
noncomputable abbrev tower : LocalFixedFieldTransferTower K where
  base := intrinsicAbstractBase K
  intermediate := midG K K' L'
  top := topG K L'
  top_le_intermediate := top_le_mid K K' L'
  intermediate_le_base := mid_le_base K K' L'
  totalNormal := finiteGaloisExtensionSubgroupOfEmbedding_normal K L' (emb K L')
  totalFinite := baseFixingExtensionQuotient_finite K (SeparableClosure K)
    (finiteGaloisFieldRangeOfEmbedding K L' (emb K L'))
  baseAbsoluteFinite := (intrinsicFiniteAbstractBase K).finite

/-- `a ∈ Kˣ` as a unit of the fixed field of the whole Galois group. -/
noncomputable def baseUnit (a : Kˣ) :
    (abstractFixedField K (SeparableClosure K) (intrinsicAbstractBase K))ˣ :=
  Units.map (algebraMap K _).toMonoidHom a

/-- The quotient of the base subgroup as the Galois group of the top fixed field. -/
noncomputable abbrev absQ :=
  abstractExtensionQuotientEquivGaloisGroup K (SeparableClosure K) (intrinsicAbstractBase K)
    (topG K L') (top_le_base K L')
    (finiteGaloisExtensionSubgroupOfEmbedding_normal K L' (emb K L'))

/-- The Galois group of the top fixed field over the base fixed field as `Gal(L'/K)`. -/
noncomputable abbrev Φb := (absQ K L').symm.trans
  (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L' (emb K L'))

/-- The fixed-field symbol of the base level is the local Artin symbol of `L' / K`. -/
theorem base_symbol (a : Kˣ) :
    letI := finiteGaloisExtensionSubgroupOfEmbedding_normal K L' (emb K L')
    letI := baseFixingExtensionQuotient_finite K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L' (emb K L'))
    letI := (intrinsicFiniteAbstractBase K).finite
    (Φb K L').abelianizationCongr (Additive.toMul (abstractFixedFieldNormResidueSymbol K
      (SeparableClosure K) (localResidueDatum K) (localHenselianValuation K)
      (separableClosureUnits_isClassFormation K) (intrinsicAbstractBase K) (topG K L')
      (top_le_base K L') (Additive.ofMul (baseUnit K a)))) = localArtinMonoidHom K L' a := by
  rw [localArtinMonoidHom_eq_of_embedding K L' (emb K L'),
    concreteNormResidueSymbolOfEmbedding_eq_abstract]
  have := finiteGaloisExtensionSubgroupOfEmbedding_normal K L' (emb K L')
  have := baseFixingExtensionQuotient_finite K (SeparableClosure K)
    (finiteGaloisFieldRangeOfEmbedding K L' (emb K L'))
  have := (intrinsicFiniteAbstractBase K).finite
  have hu : abstractFixedFieldUnitsEquivGaloisFixed K (SeparableClosure K) (intrinsicAbstractBase K)
      (Additive.ofMul (baseUnit K a)) =
      baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K) (Additive.ofMul a) := by
    apply Subtype.ext
    apply Additive.toMul.injective
    apply Units.ext
    rfl
  have hX : abstractFixedFieldNormResidueSymbol K
      (SeparableClosure K) (localResidueDatum K) (localHenselianValuation K)
      (separableClosureUnits_isClassFormation K) (intrinsicAbstractBase K) (topG K L')
      (top_le_base K L') (Additive.ofMul (baseUnit K a)) =
      MulEquiv.toAdditive (absQ K L').abelianizationCongr
        ((localResidueDatum K).normResidueSymbol (intrinsicAbsoluteUnits K)
          (localHenselianValuation K) (separableClosureUnits_isClassFormation K)
          (intrinsicFiniteAbstractBase K) (finiteGaloisAbstractExtensionOfEmbedding K L' (emb K L'))
          (embeddedBaseNormClass K L' (emb K L') a)) := by
    unfold abstractFixedFieldNormResidueSymbol embeddedBaseNormClass
    exact congrArg (fun z => (MulEquiv.toAdditive (absQ K L').abelianizationCongr)
      ((localResidueDatum K).normResidueSymbol (intrinsicAbsoluteUnits K)
          (localHenselianValuation K) (separableClosureUnits_isClassFormation K)
          (intrinsicFiniteAbstractBase K) (finiteGaloisAbstractExtensionOfEmbedding K L' (emb K L'))
          (finiteNormClassHom (intrinsicAbsoluteUnits K) (intrinsicAbstractBase K)
            (topG K L') (top_le_base K L') z))) hu
  rw [hX]
  change ((absQ K L').symm.trans
    (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L' (emb K L'))).abelianizationCongr
    ((absQ K L').abelianizationCongr _) = _
  exact (abelianizationCongr_trans_apply _ _ _).trans
    (congrArg _ ((absQ K L').abelianizationCongr.symm_apply_apply _))

/-- Restriction of scalars from `K'` to `K`. -/
noncomputable abbrev ρ : Gal(L' / K') →* Gal(L' / K) := AlgEquiv.restrictScalarsHom K

/-- Restriction of scalars is injective. -/
theorem ρ_injective : Function.Injective (ρ K K' L') := fun _ _ h =>
  AlgEquiv.ext fun x => DFunLike.congr_fun h x

/-- The base quotient realized as `Gal(L'/K)`. -/
noncomputable abbrev qi := finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L' (emb K L')

/-- The inclusion of the intermediate quotient in the base quotient. -/
noncomputable abbrev incl :=
  letI := (tower K K' L').totalNormal
  letI := (tower K K' L').intermediateNormal
  transferNormNaturalityIntermediateInclusion (intrinsicAbstractBase K) (midG K K' L') (topG K L')
    (top_le_mid K K' L') (mid_le_base K K' L')

/-- The two realizations of the intermediate quotient agree after restriction of scalars. -/
theorem ρ_qm (x : (pres K K' L').extension.extensionQuotient) :
    ρ K K' L' ((pres K K' L').quotientEquiv x) = qi K L' (incl K K' L' x) := by
  induction x using QuotientGroup.induction_on with
  | H k =>
    apply AlgEquiv.ext
    intro y
    apply (emb K L').injective
    have h1 := (pres K K' L').quotientEquiv_mk_apply k y
    have h2 := finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply K L' (emb K L')
      (Subgroup.inclusion (mid_le_base K K' L') k) y
    exact h1.trans h2.symm

/-- The top extension subgroup is normal in the intermediate subgroup. -/
instance midNormal : (CyclicCohomology.extensionSubgroup (midG K K' L') (topG K L')
    (top_le_mid K K' L')).Normal :=
  (tower K K' L').intermediateNormal

/-- The top extension subgroup is normal in the base subgroup. -/
instance totNormal : (CyclicCohomology.extensionSubgroup (intrinsicAbstractBase K) (topG K L')
    ((top_le_mid K K' L').trans (mid_le_base K K' L'))).Normal :=
  (tower K K' L').totalNormal

/-- The base quotient is finite. -/
instance totFinite : Finite ((intrinsicAbstractBase K).toSubgroup ⧸
    CyclicCohomology.extensionSubgroup (intrinsicAbstractBase K) (topG K L')
    ((top_le_mid K K' L').trans (mid_le_base K K' L'))) :=
  (tower K K' L').totalFinite

/-- Abelianized inverse of `ρ` on its range. -/
noncomputable abbrev ϕ : (ρ K K' L').range →* Group.Abelianization Gal(L' / K') :=
  Group.Abelianization.of.comp (MonoidHom.ofInjective (ρ_injective K K' L')).symm.toMonoidHom

/-- The copy of the intermediate quotient inside the base quotient. -/
noncomputable abbrev H1 :=
  letI := (tower K K' L').totalNormal
  letI := (tower K K' L').intermediateNormal
  transferNormNaturalityIntermediateSubgroup (intrinsicAbstractBase K) (midG K K' L') (topG K L')
    (top_le_mid K K' L') (mid_le_base K K' L')

/-- The identification of the intermediate quotient with `H1`. -/
noncomputable abbrev eH :=
  letI := (tower K K' L').totalNormal
  letI := (tower K K' L').intermediateNormal
  transferNormNaturalityIntermediateQuotientEquiv (intrinsicAbstractBase K) (midG K K' L')
    (topG K L') (top_le_mid K K' L') (mid_le_base K K' L')

/-- The base quotient map sends `H1` onto the image of `Gal(L'/K')`. -/
theorem H1_map : (H1 K K' L').map (qi K L').toMonoidHom = (ρ K K' L').range := by
  have h : (qi K L').toMonoidHom.comp (incl K K' L') =
      (ρ K K' L').comp (pres K K' L').quotientEquiv.toMonoidHom :=
    MonoidHom.ext fun x => (ρ_qm K K' L' x).symm
  change (incl K K' L').range.map _ = _
  rw [MonoidHom.map_range, h]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨(pres K K' L').quotientEquiv.symm x,
      congrArg (ρ K K' L') ((pres K K' L').quotientEquiv.apply_symm_apply x)⟩

/-- The identification `eH` is the inclusion of quotients. -/
theorem eH_val (y : (pres K K' L').extension.extensionQuotient) :
    ((eH K K' L' y : H1 K K' L') : _) = incl K K' L' y :=
  MonoidHom.coe_rangeRestrict _ _

/-- The two ways from `H1` to `Gal(L'/K')` agree. -/
theorem eH_symm_comp (h : H1 K K' L') :
    (MonoidHom.ofInjective (ρ_injective K K' L')).symm
        ((MulEquiv.subgroupCongr (H1_map K K' L')).toMonoidHom
          ((qi K L').toMonoidHom.subgroupMap (H1 K K' L') h)) =
      (pres K K' L').quotientEquiv ((eH K K' L').symm h) := by
  apply (MonoidHom.ofInjective (ρ_injective K K' L')).injective
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  change (qi K L') h.1 = ρ K K' L' ((pres K K' L').quotientEquiv ((eH K K' L').symm h))
  have h2 := ρ_qm K K' L' ((eH K K' L').symm h)
  have h3 := eH_val K K' L' ((eH K K' L').symm h)
  rw [MulEquiv.apply_symm_apply] at h3
  exact (congrArg (qi K L') h3).trans h2.symm

/-- The top extension subgroup is normal in the base subgroup (embedding form). -/
instance qiNormal : (CyclicCohomology.extensionSubgroup (intrinsicAbstractBase K)
    (topG K L') (top_le_base K L')).Normal :=
  finiteGaloisExtensionSubgroupOfEmbedding_normal K L' (emb K L')

/-- The subgroup `H1` has finite index. -/
instance H1_finiteIndex : (H1 K K' L').FiniteIndex := Subgroup.finiteIndex_of_finite

/-- The kernel of the base quotient equivalence is trivial. -/
theorem qi_ker_le : (qi K L').toMonoidHom.ker ≤ H1 K K' L' := by
  intro y hy
  have : y = 1 := (qi K L').injective (hy.trans (map_one _).symm)
  rw [this]
  exact one_mem _

/-- The abstract transfer of a base quotient element, in `Gal(L'/K')^{ab}`. -/
theorem transfer_side_aux (x : (intrinsicAbstractBase K).toSubgroup ⧸
    CyclicCohomology.extensionSubgroup (intrinsicAbstractBase K) (topG K L')
      ((top_le_mid K K' L').trans (mid_le_base K K' L'))) :
    (pres K K' L').quotientEquiv.abelianizationCongr
        ((eH K K' L').symm.abelianizationCongr
          ((Group.Abelianization.of : H1 K K' L' →* _).transfer x)) =
      (ϕ K K' L').transfer (qi K L' x) := by
  have hc : ((eH K K' L').symm.trans (pres K K' L').quotientEquiv).abelianizationCongr.toMonoidHom.comp
      (Group.Abelianization.of : H1 K K' L' →* _) =
      (ϕ K K' L').comp ((MulEquiv.subgroupCongr (H1_map K K' L')).toMonoidHom.comp
        ((qi K L').toMonoidHom.subgroupMap (H1 K K' L'))) := by
    ext h
    exact congrArg Group.Abelianization.of (eH_symm_comp K K' L' h).symm
  refine (abelianizationCongr_trans_apply (eH K K' L').symm (pres K K' L').quotientEquiv _).symm.trans
    ?_
  refine (transfer_comp ((eH K K' L').symm.trans
    (pres K K' L').quotientEquiv).abelianizationCongr.toMonoidHom
      (Group.Abelianization.of : H1 K K' L' →* _) x).symm.trans ?_
  refine (congrArg (fun f => MonoidHom.transfer f x) hc).trans ?_
  exact transfer_comp_subgroupMap (qi K L').toMonoidHom (qi K L').surjective (H1 K K' L')
    (qi_ker_le K K' L') (ρ K K' L').range (H1_map K K' L') (ϕ K K' L') x

/-- The fixed-field Galois realization of the intermediate quotient. -/
noncomputable abbrev absQm := abstractExtensionQuotientEquivGaloisGroup K (SeparableClosure K)
  (midG K K' L') (topG K L') (top_le_mid K K' L') (midNormal K K' L')

/-- The fixed-field Galois realization of the base quotient, along the tower. -/
noncomputable abbrev absQt := abstractExtensionQuotientEquivGaloisGroup K (SeparableClosure K)
  (intrinsicAbstractBase K) (topG K L') ((top_le_mid K K' L').trans (mid_le_base K K' L'))
  (totNormal K K' L')

/-- Two quotient realizations of the intermediate level cancel. -/
theorem qm_ffQ (w : Group.Abelianization (pres K K' L').extension.extensionQuotient) :
    (pres K K' L').quotientEquiv.abelianizationCongr
        ((pres K K' L').fixedFieldQuotientEquiv.abelianizationCongr.symm
          ((absQm K K' L').abelianizationCongr w)) =
      (pres K K' L').quotientEquiv.abelianizationCongr w :=
  QuotientGroup.induction_on w fun y =>
    congrArg (fun t => Group.Abelianization.of ((pres K K' L').quotientEquiv t))
      ((pres K K' L').fixedFieldQuotientEquiv.symm_apply_apply y)

/-- The abelianized transfer of the tower is the transfer of `Gal(L'/K)`. -/
theorem transfer_side (σ : Gal(abstractRelativeFixedField K (SeparableClosure K)
      ((top_le_mid K K' L').trans (mid_le_base K K' L')) /
      abstractFixedField K (SeparableClosure K) (intrinsicAbstractBase K))) :
    (pres K K' L').quotientEquiv.abelianizationCongr
        ((pres K K' L').fixedFieldQuotientEquiv.abelianizationCongr.symm
          (Additive.toMul ((tower K K' L').abelianizedTransfer
            (Additive.ofMul (Group.Abelianization.of σ))))) =
      (ϕ K K' L').transfer (qi K L' ((absQt K K' L').symm σ)) :=
  (qm_ffQ K K' L' _).trans (transfer_side_aux K K' L' _)

end Galois

section Abelian

variable [IsAbelianGalois K' L']

/-- The local Artin symbol of `L' / K'` through the presentation. -/
theorem localArtin_eq_pres (b : K'ˣ) :
    localArtinMonoidHom K' L' b = (pres K K' L').normResidueAbelianElement b := by
  have h := abelianLocalArtin_eq_ambientEmbeddedNormResidueSymbol_of_equiv K K' L' (emb K L')
    (sepEquiv K K' L') b
  exact (Group.Abelianization.equivOfComm (H := Gal(L' / K'))).symm.injective h

/-- The image of `a ∈ Kˣ` in `K'ˣ` is the included base unit. -/
theorem mid_units (a : Kˣ) :
    Units.mapEquiv (pres K K' L').baseEquiv.toMulEquiv (Units.map (algebraMap K K').toMonoidHom a) =
      Additive.toMul ((tower K K' L').unitsInclusion (Additive.ofMul (baseUnit K a))) := by
  apply Units.ext
  apply Subtype.ext
  change (embK' K K' L') (algebraMap K K' a) = algebraMap K (SeparableClosure K) a
  exact (embK' K K' L').commutes _

/-- The fixed-field symbol of the intermediate level is the local Artin symbol of `L' / K'`. -/
theorem mid_symbol (a : Kˣ) :
    localArtinMonoidHom K' L' (Units.map (algebraMap K K').toMonoidHom a) =
      (pres K K' L').quotientEquiv.abelianizationCongr
        ((pres K K' L').fixedFieldQuotientEquiv.abelianizationCongr.symm
          (Additive.toMul ((tower K K' L').intermediateNormResidueSymbol
            ((tower K K' L').unitsInclusion (Additive.ofMul (baseUnit K a)))))) := by
  have := (pres K K' L').extension.normal
  have := (pres K K' L').extension.finite
  have := (pres K K' L').base.finite
  exact (localArtin_eq_pres K K' L' _).trans (congrArg (fun u =>
    (pres K K' L').quotientEquiv.abelianizationCongr
      ((pres K K' L').fixedFieldQuotientEquiv.abelianizationCongr.symm
        (Additive.toMul (abstractFixedFieldNormResidueSymbol K (SeparableClosure K)
          (localResidueDatum K) (localHenselianValuation K)
          (separableClosureUnits_isClassFormation K) (pres K K' L').base.field
          (pres K K' L').extension.field (pres K K' L').extension.below
          (Additive.ofMul u))))) (mid_units K K' L' a))

/-- **Port-level transfer compatibility.** For a finite Galois `L'/K` with `L'/K'` abelian, the
transfer `Gal(L'/K) → Gal(L'/K')^{ab}` carries the local Artin symbol of `a ∈ Kˣ` to the local
Artin symbol of its image in `K'ˣ`. -/
theorem transfer_localArtin (a : Kˣ) (g : Gal(L' / K))
    (hg : Group.Abelianization.of g = localArtinMonoidHom K L' a) :
    (ϕ K K' L').transfer g =
      localArtinMonoidHom K' L' (Units.map (algebraMap K K').toMonoidHom a) := by
  have := finiteGaloisExtensionSubgroupOfEmbedding_normal K L' (emb K L')
  have := baseFixingExtensionQuotient_finite K (SeparableClosure K)
    (finiteGaloisFieldRangeOfEmbedding K L' (emb K L'))
  have := (intrinsicFiniteAbstractBase K).finite
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (Additive.toMul
    (abstractFixedFieldNormResidueSymbol K (SeparableClosure K) (localResidueDatum K)
      (localHenselianValuation K) (separableClosureUnits_isClassFormation K)
      (intrinsicAbstractBase K) (topG K L') (top_le_base K L') (Additive.ofMul (baseUnit K a))))
  have hσ' : (Group.Abelianization.of σ : Group.Abelianization _) = Additive.toMul
      (abstractFixedFieldNormResidueSymbol K (SeparableClosure K) (localResidueDatum K)
        (localHenselianValuation K) (separableClosureUnits_isClassFormation K)
        (intrinsicAbstractBase K) (topG K L') (top_le_base K L')
        (Additive.ofMul (baseUnit K a))) := hσ
  have h1 : Group.Abelianization.of g =
      Group.Abelianization.of (qi K L' ((absQt K K' L').symm σ)) :=
    hg.trans ((base_symbol K L' a).symm.trans
      (congrArg (Φb K L').abelianizationCongr hσ'.symm))
  have h4 := DFunLike.congr_fun
    (LocalFixedFieldTransferTower.transfer_inclusion_commutes (tower K K' L'))
    (Additive.ofMul (baseUnit K a))
  have h5 : (tower K K' L').abelianizedTransfer (Additive.ofMul (Group.Abelianization.of σ)) =
      (tower K K' L').intermediateNormResidueSymbol
        ((tower K K' L').unitsInclusion (Additive.ofMul (baseUnit K a))) :=
    (congrArg (fun u => (tower K K' L').abelianizedTransfer (Additive.ofMul u)) hσ').trans h4
  calc (ϕ K K' L').transfer g
      = Group.Abelianization.lift (ϕ K K' L').transfer (Group.Abelianization.of g) := rfl
    _ = Group.Abelianization.lift (ϕ K K' L').transfer
          (Group.Abelianization.of (qi K L' ((absQt K K' L').symm σ))) := congrArg _ h1
    _ = (ϕ K K' L').transfer (qi K L' ((absQt K K' L').symm σ)) := rfl
    _ = _ := (transfer_side K K' L' σ).symm
    _ = _ := congrArg (fun u => (pres K K' L').quotientEquiv.abelianizationCongr
          ((pres K K' L').fixedFieldQuotientEquiv.abelianizationCongr.symm (Additive.toMul u))) h5
    _ = _ := (mid_symbol K K' L' a).symm

end Abelian

end Langlands.LocalGL2.TransferFinite
