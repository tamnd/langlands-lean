/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.UnramExhaustion
import Langlands.Local.UnramDihedral
import Langlands.Local.EvenDatumFixed
import Langlands.Local.EvenDatumTame
import Langlands.Local.EvenDatumInjective
import Langlands.Local.EvenDatumTransport
import Langlands.Local.EvenDatumInv
import Langlands.Local.TypeCharAgree
import Langlands.Local.TypeNormalizerProps
import Langlands.Local.TypeContragredient
import Langlands.Local.CIndAdmissible
import Langlands.Local.ArtinTransferProof
import Langlands.Local.LevelZeroExhaustion

/-!
# The unramified dihedral part of the local Langlands correspondence at $p = 2$

Let $K$ be a nonarchimedean local field, with no condition on $p$. This file proves `Langlands.LocalLanglandsGL2DyadicUnramified`. It builds a bijection from the unramified dihedral supercuspidal classes of $GL_2(K)$ that are not of level zero to the unramified imprimitive irreducible classes of $\mathrm{WD}_2(W_K)$ that are not of level zero. The bijection has the properties of `Langlands.LocalGL2.IsClassEquiv`.

## Main definitions

* `Langlands.LocalGL2.TamePair.IsUnramPos`: the pair $(L/K, \xi)$ has $L/K$ unramified and is not of level zero.
* `Langlands.LocalGL2.TamePair.unramClass`: the class $\pi_\xi$ of such a pair. It is the class of a cuspidal type datum when the pair is covered, and the class of an even datum otherwise.

## Main results

* `Langlands.LocalGL2.TamePair.mk_eq_unramClass_iff`: the representations in the class $\pi_\xi$.
* `Langlands.LocalGL2.TamePair.unramClass_mem`: $\pi_\xi$ is unramified dihedral, supercuspidal and not of level zero.
* `Langlands.LocalGL2.TamePair.unramClass_eq_of_iso`, `Langlands.LocalGL2.TamePair.iso_of_unramClass_eq`: $\pi_\xi$ depends exactly on the isomorphism class of the pair.
* `Langlands.LocalGL2.TamePair.unramClass_twist`, `Langlands.LocalGL2.TamePair.unramClass_inv`, `Langlands.LocalGL2.TamePair.hasCentralChar_of_mk_eq_unramClass`: twists, contragredients and the central character.
* `Langlands.LocalGL2.exists_isClassEquiv_unramified`: the bijection for one local Artin map.
* `Langlands.localLanglandsGL2DyadicUnramified`: the statement `Langlands.LocalLanglandsGL2DyadicUnramified`.
* `Langlands.localLanglandsGL2_of_dyadicRamified_primitive`: `Langlands.LocalLanglandsGL2` from the ramified dihedral and the primitive parts.

## Proof notes

The index set is the set of isomorphism classes of the pairs $(L/K, \xi)$ with $L/K$ unramified that are not of level zero. On the automorphic side a class goes to $\pi_{\xi \mu_L}$, where $\mu(x) = i^{\mathrm{ord}(x)}$ is the unramified character with $\mu^2 = \kappa_u$. On the Galois side it goes to the tame parameter $\sigma(L, \xi)$. This is the same rectifier as on level zero in `Langlands.LocalGL2.exists_isSupercuspidalEquiv_of_isPositiveLevelEquiv`.

Both maps are injective: on the automorphic side by `Langlands.LocalGL2.typeRepInjective_holds`, `Langlands.LocalGL2.TamePair.iso_of_rep_iso` and `Langlands.LocalGL2.EvenDatum.not_iso_tameDatum`, and on the Galois side by `Langlands.LocalGL2.TamePair.mk_param_eq_iff_of_isTameQuadratic`. Both are surjective: on the automorphic side by `Langlands.LocalGL2.exists_unramPair_of_mem_posUnramDihedralClasses`, and on the Galois side by `Langlands.LocalGL2.exists_unramPair_of_isUnramImprimitive`. The central character of $\pi_{\xi \mu_L}$ is $\kappa_{L/K} \xi|_{K^\times}$, which is the determinant of $\sigma(L, \xi)$. Twists and contragredients commute with $\xi \mapsto \xi \mu_L$. None of these steps uses $2 \ne 0$ in $k_K$, because $L/K$ is unramified, so the extension is tame.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Grundlehren 335, Springer, 2006, §19, §20 and §34.
-/

universe u

namespace Langlands

open Langlands.WeilGroup Langlands.WeilGroup.FiniteExt ValuativeRel

namespace LocalGL2

open GL2 LocalGL1 SmoothRep

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- An unramified dihedral class is dihedral. -/
theorem isDihedral_of_isUnramDihedral {x : IrrSmooth (GL (Fin 2) K)} (h : IsUnramDihedral x) :
    IsDihedral x :=
  ⟨unramQuadChar K, isSmoothChar_unramQuadChar, unramQuadChar_ne_one, unramQuadChar_mul_self, h⟩

namespace TamePair

/-- If $L/K$ is unramified, then so is the field of an isomorphic pair. -/
theorem isUnramifiedExt_of_iso {P Q : TamePair K} (h : P.Iso Q) (hu : IsUnramifiedExt K P.L) :
    IsUnramifiedExt K Q.L := by
  obtain ⟨j, -⟩ := h
  intro a
  rw [← hu a, ← ord_map j, AlgEquiv.commutes]

/-- The pair $(L/K, \xi)$ has $L/K$ unramified and is not of level zero. -/
def IsUnramPos (P : TamePair K) : Prop :=
  IsUnramifiedExt K P.L ∧ ¬ P.IsLevelZero

/-- An unramified quadratic extension is tame. -/
theorem IsUnramPos.tame {P : TamePair K} (h : P.IsUnramPos) : IsTameQuadratic K P.L :=
  Or.inr h.1

/-- The property `Langlands.LocalGL2.TamePair.IsUnramPos` depends only on the isomorphism class. -/
theorem IsUnramPos.of_iso {P Q : TamePair K} (h : P.IsUnramPos) (hPQ : P.Iso Q) : Q.IsUnramPos :=
  ⟨isUnramifiedExt_of_iso hPQ h.1, fun h0 => h.2 (h0.of_iso hPQ.symm)⟩

/-- A twist keeps the property `Langlands.LocalGL2.TamePair.IsUnramPos`. -/
theorem IsUnramPos.twist {P : TamePair K} (h : P.IsUnramPos) (χ : Kˣ →* ℂˣ)
    (hχ : IsSmoothChar K χ) : (P.twist χ hχ).IsUnramPos :=
  ⟨h.1, fun h0 => h.2 ((h0.twist χ⁻¹ (isSmoothChar_inv hχ)).of_iso (P.twist_twist_inv χ hχ _))⟩

/-- The inverse keeps the property `Langlands.LocalGL2.TamePair.IsUnramPos`. -/
theorem IsUnramPos.inv {P : TamePair K} (h : P.IsUnramPos) : P.inv.IsUnramPos :=
  ⟨h.1, fun h0 => h.2 (h0.inv.of_iso P.inv_inv)⟩

/-- An unramified pair of positive level that is not covered has an even datum. -/
theorem IsUnramPos.nonempty_evenDatum {P : TamePair K} (h : P.IsUnramPos) (hc : ¬ Covered K P) :
    Nonempty (EvenDatum K P.L P.ξ) :=
  P.nonempty_evenDatum h.tame hc h.2

open Classical in
/-- **The class $\pi_\xi$ of an unramified pair of positive level.** If the pair is covered, it is the class of the representation of a chosen cuspidal type datum. Otherwise it is the class of the representation of an even datum. -/
noncomputable def unramClass (P : TamePair K) (hP : P.IsUnramPos) : IrrSmooth (GL (Fin 2) K) :=
  if h : Covered K P then IrrSmooth.mk (h.datum.irrRep (cIndSupercuspidal K))
  else P.evenClass (hP.nonempty_evenDatum h)

theorem unramClass_of_covered {P : TamePair K} (hP : P.IsUnramPos) (h : Covered K P) :
    P.unramClass hP = IrrSmooth.mk (h.datum.irrRep (cIndSupercuspidal K)) := by
  rw [unramClass, dite_eq_left h]

theorem unramClass_of_not_covered {P : TamePair K} (hP : P.IsUnramPos) (h : ¬ Covered K P) :
    P.unramClass hP = P.evenClass (hP.nonempty_evenDatum h) := by
  rw [unramClass, dite_eq_right h]

/-- **The representations in the class $\pi_\xi$.** A representation lies in $\pi_\xi$ exactly when it is isomorphic to the representation of a cuspidal type datum for a pair isomorphic to $P$, or to the representation of an even datum for $P$. -/
theorem mk_eq_unramClass_iff {P : TamePair K} (hP : P.IsUnramPos) (π : IrrRep (GL (Fin 2) K)) :
    IrrSmooth.mk π = P.unramClass hP ↔
      (∃ (Q : TamePair K) (D : TameDatum K Q.L Q.ξ), Q.Iso P ∧ π.1.Iso D.rep) ∨
        ∃ D : EvenDatum K P.L P.ξ, π.1.Iso D.rep := by
  by_cases hc : Covered K P
  · rw [unramClass_of_covered hP hc, mk_eq_mk_iff_iso]
    constructor
    · exact fun e => Or.inl ⟨hc.pair, hc.datum, hc.pair_iso, e⟩
    · rintro (⟨Q, D, hQ, e⟩ | ⟨D, -⟩)
      · exact e.trans (typeRepIndependent (K := K) Q hc.pair
          (Or.inr (isUnramifiedExt_of_iso hQ.symm hP.1)) D hc.datum (hQ.trans hc.pair_iso.symm))
      · exact absurd hc (not_covered_of_evenDatum D)
  · rw [unramClass_of_not_covered hP hc]
    constructor
    · exact fun e => Or.inr ⟨_, (mk_eq_evenClass_iff _ (hP.nonempty_evenDatum hc).some π).1 e⟩
    · rintro (⟨Q, D, hQ, -⟩ | ⟨D, e⟩)
      · exact absurd ⟨Q, hQ, ⟨D⟩⟩ hc
      · exact (mk_eq_evenClass_iff _ D π).2 e

/-- Each class has a representative. -/
theorem exists_mk_eq_unramClass {P : TamePair K} (hP : P.IsUnramPos) :
    ∃ π : IrrRep (GL (Fin 2) K), IrrSmooth.mk π = P.unramClass hP :=
  Quotient.exists_rep _

/-- **The class $\pi_\xi$ is unramified dihedral, supercuspidal and not of level zero.** -/
theorem unramClass_mem {P : TamePair K} (hP : P.IsUnramPos) :
    P.unramClass hP ∈ posUnramDihedralClasses K := by
  obtain ⟨π, hπ⟩ := exists_mk_eq_unramClass hP
  have hd := (mk_eq_unramClass_iff hP π).1 hπ
  have hsc : π.1.IsSupercuspidal (scalarGL K 2) := by
    rcases hd with ⟨Q, D, -, e⟩ | ⟨D, e⟩
    · exact isSupercuspidal_of_iso e.symm
        (D.isAdmissible_and_isSupercuspidal (cIndSupercuspidal K)).2
    · exact isSupercuspidal_of_iso e.symm D.rep_props.2.2
  have hu : IsUnramDihedral (P.unramClass hP) := by
    rw [← hπ]
    rcases hd with ⟨Q, D, hQ, e⟩ | ⟨D, e⟩
    · exact Q.isUnramDihedral_mk_of_iso_rep (isUnramifiedExt_of_iso hQ.symm hP.1) D π e
    · rw [(mk_eq_evenClass_iff ⟨D⟩ D π).2 e]
      exact P.isUnramDihedral_evenClass hP.1 ⟨D⟩
  have hlz : P.unramClass hP ∉ levelZeroClasses K := by
    rintro ⟨Q, hQ, hx⟩
    rw [← hπ] at hx
    rcases hd with ⟨R, D, -, e⟩ | ⟨D, e⟩
    · exact not_iso_rep_of_mk_eq_levelZeroClass hQ π hx.symm R D e
    · exact evenClass_ne_levelZeroClass hQ ⟨D⟩
        (((mk_eq_evenClass_iff ⟨D⟩ D π).2 e).symm.trans hx.symm)
  exact ⟨⟨⟨⟨π, hπ, hsc⟩, hlz⟩, isDihedral_of_isUnramDihedral hu⟩, hu⟩

/-- **Isomorphic pairs have the same class.** -/
theorem unramClass_eq_of_iso {P Q : TamePair K} (hP : P.IsUnramPos) (hQ : Q.IsUnramPos)
    (hPQ : P.Iso Q) : P.unramClass hP = Q.unramClass hQ := by
  obtain ⟨π, hπ⟩ := exists_mk_eq_unramClass hP
  rw [← hπ, mk_eq_unramClass_iff hQ]
  rcases (mk_eq_unramClass_iff hP π).1 hπ with ⟨R, D, hR, e⟩ | ⟨D, e⟩
  · exact Or.inl ⟨R, D, hR.trans hPQ, e⟩
  · have hc : ¬ Covered K Q := fun h => not_covered_of_evenDatum D (h.of_iso hPQ.symm)
    obtain ⟨D'⟩ := hQ.nonempty_evenDatum hc
    exact Or.inr ⟨D', e.trans (EvenDatum.rep_iso_of_iso hPQ D D')⟩

/-- **Pairs with the same class are isomorphic** (Bushnell and Henniart, 15.7 and 20.2). -/
theorem iso_of_unramClass_eq {P Q : TamePair K} (hP : P.IsUnramPos) (hQ : Q.IsUnramPos)
    (h : P.unramClass hP = Q.unramClass hQ) : P.Iso Q := by
  obtain ⟨π, hπ⟩ := exists_mk_eq_unramClass hP
  have hπ' := hπ.trans h
  rcases (mk_eq_unramClass_iff hP π).1 hπ with ⟨R, D, hR, e⟩ | ⟨D, e⟩ <;>
    rcases (mk_eq_unramClass_iff hQ π).1 hπ' with ⟨R', D', hR', e'⟩ | ⟨D', e'⟩
  · exact (hR.symm.trans (typeRepInjective_holds (K := K) R R'
      (Or.inr (isUnramifiedExt_of_iso hR.symm hP.1)) (Or.inr (isUnramifiedExt_of_iso hR'.symm hQ.1))
      D D' (e.symm.trans e'))).trans hR'
  · exact absurd (e'.symm.trans e) (D'.not_iso_tameDatum D)
  · exact absurd (e.symm.trans e') (D.not_iso_tameDatum D')
  · exact iso_of_rep_iso D D' (e.symm.trans e')

/-- **Twists.** The twist of $\pi_\xi$ by $\chi \circ \det$ is $\pi_{\xi \chi_L}$. -/
theorem unramClass_twist {P : TamePair K} (hP : P.IsUnramPos) (χ : Kˣ →* ℂˣ)
    (hχ : IsSmoothChar K χ) {y : IrrSmooth (GL (Fin 2) K)}
    (hy : IrrSmooth.IsTwist y (P.unramClass hP) (detChar K 2 χ) (isOpen_ker_detChar K 2 χ hχ)) :
    y = (P.twist χ hχ).unramClass (hP.twist χ hχ) := by
  obtain ⟨π, π', hπ, rfl, e⟩ := hy
  rw [mk_eq_unramClass_iff]
  rcases (mk_eq_unramClass_iff hP π).1 hπ with ⟨R, D, hR, e₁⟩ | ⟨D, e₁⟩
  · exact Or.inl ⟨R.twist χ hχ, D.twist χ hχ, hR.twist χ hχ,
      e.trans ((e₁.twist _ _).trans (D.iso_twist χ hχ))⟩
  · exact Or.inr ⟨D.twist χ hχ, e.trans ((e₁.twist _ _).trans (D.twist_rep_iso χ hχ))⟩

/-- **Contragredients.** The contragredient of $\pi_\xi$ is $\pi_{\xi^{-1}}$. -/
theorem unramClass_inv {P : TamePair K} (hP : P.IsUnramPos) {y : IrrSmooth (GL (Fin 2) K)}
    (hy : IrrSmooth.IsContragredient y (P.unramClass hP)) : y = P.inv.unramClass hP.inv := by
  obtain ⟨π, π', hπ, rfl, e⟩ := hy
  rw [mk_eq_unramClass_iff]
  rcases (mk_eq_unramClass_iff hP π).1 hπ with ⟨R, D, hR, e₁⟩ | ⟨D, e₁⟩
  · obtain ⟨D', e'⟩ := typeRepContragredient K R D π.1 π'.1 e₁ e
    exact Or.inl ⟨R.inv, D', hR.inv, e'⟩
  · exact Or.inr ⟨D.inv, (D.inv_rep_iso π'.2.1 (e.trans (iso_contragredient_of_iso e₁))).symm⟩

/-- **The central character.** Each representation in $\pi_\xi$ has central character $\xi|_{K^\times}$. -/
theorem hasCentralChar_of_mk_eq_unramClass {P : TamePair K} (hP : P.IsUnramPos)
    (π : IrrRep (GL (Fin 2) K)) (hπ : IrrSmooth.mk π = P.unramClass hP) :
    π.1.HasCentralChar (P.ξ.comp (Units.map (algebraMap K P.L).toMonoidHom)) := by
  rcases (mk_eq_unramClass_iff hP π).1 hπ with ⟨R, D, hR, e⟩ | ⟨D, e⟩
  · rw [← hR.comp_algebraMap]
    exact SmoothRep.HasCentralChar.of_iso e D.hasCentralChar
  · exact SmoothRep.HasCentralChar.of_iso e D.hasCentralChar_rep

/-- The tame parameter of an unramified pair of positive level is unramified imprimitive, irreducible and not of level zero. -/
theorem param_mem {art : Kˣ ≃ₜ* WeilGroup.Ab K} (hart : IsLocalArtinMap K art) {P : TamePair K}
    (hP : P.IsUnramPos) : WDIso.mk P.param ∈ posUnramImprimitiveParams K art := by
  have hartin := artinCompat_holds K
  refine ⟨⟨⟨⟨P.param, rfl, isIrreducible_tameParam (hartin P.L).1 (isLocalArtinMap_artOf P.L)
    P.adm⟩, ?_⟩, P.isImprimitive_param hP.1 hart⟩, P.isUnramImprimitive_param hP.1 hart⟩
  rintro ⟨Q, hQ, hQP⟩
  exact hP.2 (hQ.of_iso ((mk_param_eq_iff_of_isTameQuadratic (Or.inr hQ.1) hP.tame).1 hQP))

end TamePair

variable (K) in
/-- Isomorphism of unramified pairs of positive level. -/
def unramPosSetoid : Setoid {P : TamePair K // P.IsUnramPos} where
  r P Q := P.1.Iso Q.1
  iseqv := ⟨fun P => TamePair.Iso.refl P.1, fun h => h.symm, fun h h' => h.trans h'⟩

/-- **The unramified dihedral part of the correspondence, for each $p$.** For a local Artin map $\mathrm{art}_K$ there is a bijection with `Langlands.LocalGL2.IsClassEquiv` from the unramified dihedral supercuspidal classes that are not of level zero to the unramified imprimitive irreducible classes that are not of level zero. It sends $\pi_{\xi \mu_L}$ to $\sigma(L, \xi)$, where $\mu(x) = i^{\mathrm{ord}(x)}$. -/
theorem exists_isClassEquiv_unramified (art : Kˣ ≃ₜ* WeilGroup.Ab K)
    (hart : IsLocalArtinMap K art) :
    ∃ e : posUnramDihedralClasses K ≃ posUnramImprimitiveParams K art,
      IsClassEquiv K art _ _ e := by
  have hartin := artinCompat_holds K
  let μ : Kˣ →* ℂˣ := rectUnr K
  have hμ : IsSmoothChar K μ := isSmoothChar_rectUnr
  let g : Quotient (unramPosSetoid K) → posUnramDihedralClasses K :=
    Quotient.lift (fun P => ⟨(P.1.twist μ hμ).unramClass (P.2.twist μ hμ),
      TamePair.unramClass_mem _⟩)
      (fun P Q hPQ => Subtype.ext (TamePair.unramClass_eq_of_iso (P.2.twist μ hμ)
        (Q.2.twist μ hμ) (TamePair.Iso.twist (show P.1.Iso Q.1 from hPQ) μ hμ)))
  let f : Quotient (unramPosSetoid K) → posUnramImprimitiveParams K art :=
    Quotient.lift (fun P => ⟨WDIso.mk P.1.param, TamePair.param_mem hart P.2⟩)
      (fun P Q hPQ => Subtype.ext
        ((TamePair.mk_param_eq_iff_of_isTameQuadratic P.2.tame Q.2.tame).2 hPQ))
  have hg : Function.Injective g := by
    intro a b
    refine Quotient.inductionOn₂ a b fun P Q hab => ?_
    apply Quotient.sound
    have h := TamePair.iso_of_unramClass_eq (P.2.twist μ hμ) (Q.2.twist μ hμ)
      (congrArg Subtype.val hab)
    exact ((TamePair.twist_rectUnr_twist_rectUnr_iso P.2.1).symm.trans (h.twist μ hμ)).trans
      (TamePair.twist_rectUnr_twist_rectUnr_iso Q.2.1)
  have hgs : Function.Surjective g := by
    rintro ⟨x, hx⟩
    obtain ⟨π, hπ⟩ := Quotient.exists_rep x
    obtain ⟨P, hu, hd⟩ := exists_unramPair_of_mem_posUnramDihedralClasses hx π hπ
    have h0 : ¬ P.IsLevelZero := by
      rcases hd with ⟨D, -⟩ | ⟨D, -⟩
      · exact fun h => TamePair.not_covered_of_isLevelZero h (covered_of_datum D)
      · exact TamePair.not_isLevelZero_of_evenDatum D
    have hP : P.IsUnramPos := ⟨hu, h0⟩
    refine ⟨Quotient.mk _ ⟨P.twist μ hμ, hP.twist μ hμ⟩, Subtype.ext ?_⟩
    change ((P.twist μ hμ).twist μ hμ).unramClass ((hP.twist μ hμ).twist μ hμ) = x
    rw [TamePair.unramClass_eq_of_iso _ hP (TamePair.twist_rectUnr_twist_rectUnr_iso hu), ← hπ]
    refine ((TamePair.mk_eq_unramClass_iff hP π).2 ?_).symm
    rcases hd with ⟨D, e⟩ | ⟨D, e⟩
    · exact Or.inl ⟨P, D, TamePair.Iso.refl P, e⟩
    · exact Or.inr ⟨D, e⟩
  have hf : Function.Injective f := by
    intro a b
    refine Quotient.inductionOn₂ a b fun P Q hab => ?_
    exact Quotient.sound ((TamePair.mk_param_eq_iff_of_isTameQuadratic P.2.tame Q.2.tame).1
      (congrArg Subtype.val hab))
  have hfs : Function.Surjective f := by
    rintro ⟨y, hy⟩
    have hy' := hy
    obtain ⟨⟨⟨⟨ρ, rfl, hirr⟩, hlz⟩, -⟩, hunr⟩ := hy'
    obtain ⟨P, hu, e⟩ := exists_unramPair_of_isUnramImprimitive hart ρ hirr hunr
    have hmk : WDIso.mk ρ = WDIso.mk P.param := Quotient.sound e
    have h0 : ¬ P.IsLevelZero := fun h => hlz ⟨P, h, hmk.symm⟩
    exact ⟨Quotient.mk _ ⟨P, hu, h0⟩, Subtype.ext hmk.symm⟩
  let e : posUnramDihedralClasses K ≃ posUnramImprimitiveParams K art :=
    (Equiv.ofBijective g ⟨hg, hgs⟩).symm.trans (Equiv.ofBijective f ⟨hf, hfs⟩)
  have he : ∀ (P : TamePair K) (hP : P.IsUnramPos)
      (hx : (P.twist μ hμ).unramClass (hP.twist μ hμ) ∈ posUnramDihedralClasses K),
      (e ⟨(P.twist μ hμ).unramClass (hP.twist μ hμ), hx⟩).1 = WDIso.mk P.param := by
    intro P hP hx
    have hgP : (⟨(P.twist μ hμ).unramClass (hP.twist μ hμ), hx⟩ : posUnramDihedralClasses K) =
        g (Quotient.mk _ ⟨P, hP⟩) := rfl
    have h1 : (Equiv.ofBijective g ⟨hg, hgs⟩).symm (g (Quotient.mk _ ⟨P, hP⟩)) =
        Quotient.mk _ ⟨P, hP⟩ := Equiv.ofBijective_symm_apply_apply g ⟨hg, hgs⟩ _
    rw [hgP]
    simp only [e, Equiv.trans_apply, h1]
    rfl
  have hS : ∀ x (hx : x ∈ posUnramDihedralClasses K), ∃ (Q : TamePair K) (hQ : Q.IsUnramPos),
      x = (Q.twist μ hμ).unramClass (hQ.twist μ hμ) := by
    intro x hx
    obtain ⟨t, ht⟩ := hgs ⟨x, hx⟩
    induction t using Quotient.ind
    rename_i Q
    exact ⟨Q.1, Q.2, (congrArg Subtype.val ht).symm⟩
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · intro π hπ ω hω ρ hρ
    obtain ⟨Q, hQ, hxQ⟩ := hS _ hπ
    have hρ' : WDIso.mk ρ = WDIso.mk Q.param := by
      rw [hρ]
      convert he Q hQ (hxQ ▸ hπ) using 3
      exact Subtype.ext hxQ
    have hiso : ρ.Iso Q.param := Quotient.exact hρ'
    have := π.2.1.1
    have hω' := eq_of_hasCentralChar hω
      (TamePair.hasCentralChar_of_mk_eq_unramClass (hQ.twist μ hμ) π hxQ)
    rw [← WeilDeligneRep.det_eq_of_iso hiso, hω']
    change CharCorrespond K art
      ((twistChar K Q.L Q.ξ (rectUnr K)).comp (Units.map (algebraMap K Q.L).toMonoidHom)) _
    rw [twistChar_rectUnr_comp_algebraMap hQ.1 hart]
    exact det_tameParam (hartin Q.L).2.2 hart (isLocalArtinMap_artOf Q.L) Q.ξ Q.adm.smooth
  · intro x hx y hy χ hχ hxy φ hφ
    obtain ⟨Q, hQ, rfl⟩ := hS x hx
    have hy' : y = ((Q.twist χ hχ).twist μ hμ).unramClass ((hQ.twist χ hχ).twist μ hμ) :=
      (TamePair.unramClass_twist (hQ.twist μ hμ) χ hχ hxy).trans
        (TamePair.unramClass_eq_of_iso _ _ (TamePair.twist_comm_iso Q μ hμ χ hχ))
    subst hy'
    rw [he Q hQ hx, he (Q.twist χ hχ) (hQ.twist χ hχ) hy]
    exact tameParam_isTwist (hartin Q.L).2.1 hart (isLocalArtinMap_artOf Q.L) Q.adm.smooth hχ hφ
  · intro x hx y hy hxy
    obtain ⟨Q, hQ, rfl⟩ := hS x hx
    have hy' : y = (Q.inv.twist μ hμ).unramClass (hQ.inv.twist μ hμ) :=
      (TamePair.unramClass_inv (hQ.twist μ hμ) hxy).trans
        (TamePair.unramClass_eq_of_iso _ _ (TamePair.inv_twist_rectUnr_iso hQ.1))
    subst hy'
    rw [he Q hQ hx, he Q.inv hQ.inv hy]
    exact tameParam_isDual (artOf Q.L) Q.adm.smooth Q.inv.adm.smooth
  · intro x y hx hxy
    obtain ⟨Q, hQ, rfl⟩ := hS x hx
    rw [TamePair.unramClass_inv (hQ.twist μ hμ) hxy]
    exact TamePair.unramClass_mem _

end LocalGL2

open LocalGL2

/-- **`Langlands.LocalLanglandsGL2DyadicUnramified` holds.** The bijection of `Langlands.LocalGL2.exists_isClassEquiv_unramified` exists for each $p$, so in particular when $2 = 0$ in $k_K$. -/
theorem localLanglandsGL2DyadicUnramified : LocalLanglandsGL2DyadicUnramified.{u} :=
  fun _ _ _ _ _ _ art hart => exists_isClassEquiv_unramified art hart

/-- **The local Langlands correspondence for $GL_2$, modulo the ramified dihedral and the primitive supercuspidals of positive level at $p = 2$.** -/
theorem localLanglandsGL2_of_dyadicRamified_primitive (h₂ : LocalLanglandsGL2DyadicRamified.{u})
    (h₃ : LocalLanglandsGL2DyadicPrimitive.{u}) : LocalLanglandsGL2.{u} :=
  localLanglandsGL2_of_dyadicUnramified_ramified_primitive localLanglandsGL2DyadicUnramified h₂ h₃

end Langlands
