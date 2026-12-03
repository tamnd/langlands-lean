/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.ExhaustionTame
import Langlands.Local.EvenDatum
import Langlands.Local.EvenLevelUnique
import Langlands.Local.LevelZeroExhaustion

/-!
# Exhaustion at even level

This file proves the exhaustion step of BH §15 and §19 for strata of even level. Let $\alpha \in L$ be a minimal element of even level $n \ge 2$, with $\alpha \in \mathfrak{P}^{-n}_{\mathfrak{A}}$ for a basis of $L$ adapted to $\mathfrak{A}$. If an irreducible admissible representation $\pi$ of $GL_2(K)$ contains the character $\psi_\alpha$ of $U^{n/2+1}_{\mathfrak{A}}$, then $\pi$ is the representation of an even datum.

## Main definitions

* `Langlands.LocalGL2.evenSub`: the vectors on which $H^1_\alpha$ acts by $\theta$ and $K^\times$ acts by $\xi$.

## Main results

* `Langlands.LocalGL2.exists_typeChar_eigenvector`: a vector on which $H^1_\alpha$ acts by a character $\theta$.
* `Langlands.LocalGL2.evenSub_stable`: the space `evenSub` is stable under $J_\alpha$.
* `Langlands.LocalGL2.exists_evenType_of_rep`: an even type that occurs in $\pi$.
* `Langlands.LocalGL2.exists_evenDatum_iso`: exhaustion at even level.
* `Langlands.LocalGL2.exists_evenDatum_of_maximal`: exhaustion for a nonsplit stratum of even level.

## Proof notes

As at odd level, a common eigenvector of $L^\times$ in the $\psi_\alpha$-eigenspace gives a character $\xi$ compatible with $\alpha$, and $\theta$ on $H^1_\alpha$. The space `evenSub` is finite-dimensional and stable under $J_\alpha$, because $J_\alpha$ normalizes $H^1_\alpha$ and fixes $\theta$. An irreducible subrepresentation of it is a representation of $J_\alpha$ that acts on $H^1_\alpha$ by $\theta$. By the uniqueness of the types of even level, it is a twist of a determinant normalized type by a character of $L^\times$ that is trivial on $U^1_L$. Changing $\xi$ by this character gives a type for an even datum. Frobenius reciprocity finishes the proof.

## Still open

* Nothing in this file.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, §15 and §19.
-/

namespace Langlands.LocalGL2

open LocalGL1 ValuativeRel ChainOrder SmoothRep

universe u v

section TypeOfRep

open Matrix

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]
variable {A : ChainOrder} {v : Module.Basis (Fin 2) F E} (hv : IsAdapted A v)
variable (ψ : AddChar F ℂ) (hψ : IsConductor ψ (-1)) {n : ℕ} {α : E}

/-- **The type character inside a representation** (BH §15). Let $\pi$ be an admissible representation of $GL_2(F)$ with a nonzero vector on which $U^{[n/2]+1}_{\mathfrak{A}}$ acts by $\psi_\alpha$. Then there are a character $\xi$ of $E^\times$ compatible with $\alpha$ and a nonzero vector on which $E^\times U^{[n/2]+1}_{\mathfrak{A}}$ acts by the type character of $\xi$. -/
theorem exists_typeChar_eigenvector (hα : Algebra.leftMulMatrix v α ∈ radPow F A (-(n : ℤ)))
    {π : SmoothRep (GL (Fin 2) F)} (hadm : π.IsAdmissible) {w₀ : π.V} (hw₀ : w₀ ≠ 0)
    (hw₀U : ∀ g ∈ unitsFilt F A (n / 2 + 1),
      π.ρ g w₀ = psiAlphaFun F ψ (Algebra.leftMulMatrix v α) g • w₀) :
    ∃ (ξ : Eˣ →* ℂˣ) (hξ : IsCompatible ψ n α ξ) (w : π.V), w ≠ 0 ∧
      ∀ j : jGroup v hv (n / 2 + 1), π.ρ j w = (typeChar hv ψ hψ n α hα ξ hξ j : ℂ) • w := by
  set S := eigenSub π (unitsFilt F A (n / 2 + 1)) (psiAlphaFun F ψ (Algebra.leftMulMatrix v α))
    with hS
  have : FiniteDimensional ℂ S :=
    have := hadm _ (isOpen_unitsFilt A (n + 1))
    Submodule.finiteDimensional_of_le (eigenSub_psiAlpha_le_fixedVectors ψ hψ hα π)
  have hS0 : S ≠ ⊥ := fun h => hw₀ ((Submodule.mem_bot ℂ).1 (h ▸ hw₀U))
  obtain ⟨w, hwS, hw, hwE⟩ := exists_common_eigenvector (fun y : Eˣ => π.ρ (embGL v y)) S
    inferInstance hS0 (fun y w hw => embGL_mem_eigenSub_psiAlpha hv ψ π y hw)
    (fun y z w _ => by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        mul_comm])
  have hJ : ∀ j : jGroup v hv (n / 2 + 1), (j : GL (Fin 2) F) ∈ vecLineStab π hw := by
    rintro ⟨j, hj⟩
    obtain ⟨y, u, hu, rfl⟩ := (mem_jGroup_iff_exists_mul hv _ j).1 hj
    exact (vecLineStab π hw).mul_mem (hwE y) ⟨_, hwS u hu⟩
  let Λ : jGroup v hv (n / 2 + 1) →* ℂˣ :=
    MonoidHom.mk' (fun j => Units.mk0 (eig π w j) (eig_ne_zero π hw (hJ j))) fun a b =>
      Units.ext (eig_mul π hw (hJ a) (hJ b))
  have hΛ : ∀ j, (Λ j : ℂ) = eig π w j := fun _ => rfl
  let ξ : Eˣ →* ℂˣ :=
    MonoidHom.mk' (fun y => Λ ⟨embGL v y, embGL_mem_jGroup hv _ y⟩) fun a b => by
      rw [← map_mul]
      congr 1
      exact Subtype.ext (map_mul _ _ _)
  have hT : IsTypeChar hv ψ hψ n α hα ξ (n / 2 + 1) le_rfl Λ := by
    refine ⟨fun g => ?_, fun y => rfl⟩
    rw [hΛ, psiAlpha_apply]
    exact eig_eq π hw (hwS g g.2)
  refine ⟨ξ, hT.isCompatible, w, hw, fun j => ?_⟩
  rw [← hT.eq_typeChar, hΛ]
  exact eig_spec π hw (hJ j)

/-- The vectors of $\pi$ on which $H^1 = E^\times U^{[n/2]+1}_{\mathfrak{A}} \cap U^1_{\mathfrak{A}}$ acts by the type character $\theta$ of $\xi$ and $F^\times$ acts by $\xi$. -/
def evenSub (hα : Algebra.leftMulMatrix v α ∈ radPow F A (-(n : ℤ))) {ξ : Eˣ →* ℂˣ}
    (hξ : IsCompatible ψ n α ξ) (π : SmoothRep (GL (Fin 2) F)) : Submodule ℂ π.V where
  carrier := {w | (∀ g (hg : g ∈ jGroup v hv (n / 2 + 1)), g ∈ unitsFilt F A 1 →
      π.ρ g w = (typeChar hv ψ hψ n α hα ξ hξ ⟨g, hg⟩ : ℂ) • w) ∧
    ∀ c : Fˣ, π.ρ (scalarGL F 2 c) w = (ξ (Units.map (algebraMap F E).toMonoidHom c) : ℂ) • w}
  add_mem' {a b} ha hb := ⟨fun g hg h1 => by rw [map_add, ha.1 g hg h1, hb.1 g hg h1, smul_add],
    fun c => by rw [map_add, ha.2 c, hb.2 c, smul_add]⟩
  zero_mem' := ⟨fun _ _ _ => by simp, fun _ => by simp⟩
  smul_mem' r a ha := ⟨fun g hg h1 => by rw [map_smul, ha.1 g hg h1, smul_comm],
    fun c => by rw [map_smul, ha.2 c, smul_comm]⟩

/-- Membership in `evenSub`. -/
theorem mem_evenSub {hα : Algebra.leftMulMatrix v α ∈ radPow F A (-(n : ℤ))} {ξ : Eˣ →* ℂˣ}
    {hξ : IsCompatible ψ n α ξ} {π : SmoothRep (GL (Fin 2) F)} {w : π.V} :
    w ∈ evenSub hv ψ hψ hα hξ π ↔ (∀ g (hg : g ∈ jGroup v hv (n / 2 + 1)), g ∈ unitsFilt F A 1 →
      π.ρ g w = (typeChar hv ψ hψ n α hα ξ hξ ⟨g, hg⟩ : ℂ) • w) ∧
    ∀ c : Fˣ, π.ρ (scalarGL F 2 c) w = (ξ (Units.map (algebraMap F E).toMonoidHom c) : ℂ) • w :=
  Iff.rfl

/-- The space `evenSub` lies in the $\psi_\alpha$-eigenspace of $U^{[n/2]+1}_{\mathfrak{A}}$. -/
theorem evenSub_le_eigenSub {hα : Algebra.leftMulMatrix v α ∈ radPow F A (-(n : ℤ))}
    {ξ : Eˣ →* ℂˣ} {hξ : IsCompatible ψ n α ξ} (π : SmoothRep (GL (Fin 2) F)) :
    evenSub hv ψ hψ hα hξ π ≤
      eigenSub π (unitsFilt F A (n / 2 + 1)) (psiAlphaFun F ψ (Algebra.leftMulMatrix v α)) := by
  intro w hw g hg
  rw [hw.1 g (unitsFilt_le_jGroup hv _ hg) (unitsFilt_anti (by omega) hg),
    typeChar_apply_unitsFilt hv ψ hψ n α hα ξ hξ ⟨g, hg⟩, psiAlpha_apply]
  rfl

/-- The space `evenSub` is stable under $J_\alpha = E^\times U^{n/2}_{\mathfrak{A}}$ when $n$ is even and $\alpha \in \mathfrak{p}_E^{-n}$. -/
theorem evenSub_stable {hα : Algebra.leftMulMatrix v α ∈ radPow F A (-(n : ℤ))}
    {ξ : Eˣ →* ℂˣ} {hξ : IsCompatible ψ n α ξ} (hn : 2 * (n / 2) = n) (hm : 1 ≤ n / 2)
    (hαE : α ∈ ordBall E (-n)) (π : SmoothRep (GL (Fin 2) F)) {a : GL (Fin 2) F}
    (ha : a ∈ jGroup v hv (n / 2)) {w : π.V} (hw : w ∈ evenSub hv ψ hψ hα hξ π) :
    π.ρ a w ∈ evenSub hv ψ hψ hα hξ π := by
  refine ⟨fun g hg h1 => ?_, fun c => ?_⟩
  · have hc : a⁻¹ * g * a⁻¹⁻¹ ∈ hOne hv (n / 2) :=
      conj_mem_hOne hv hm ((jGroup v hv _).inv_mem ha) ⟨hg, h1⟩
    have e : g * a = a * (a⁻¹ * g * a⁻¹⁻¹) := by group
    rw [← mul_apply_eq_comp, ← map_mul, e, map_mul, mul_apply_eq_comp, hw.1 _ hc.1 hc.2,
      map_smul, typeChar_conj hv ψ hψ hα ξ hξ hn hαE ((jGroup v hv _).inv_mem ha) hg h1]
  · have e : scalarGL F 2 c * a = a * scalarGL F 2 c :=
      ((Subgroup.mem_center_iff.1 (scalarGL_mem_center c)) a).symm
    rw [← mul_apply_eq_comp, ← map_mul, e, map_mul, mul_apply_eq_comp, hw.2 c, map_smul]

/-- Two compatible characters that agree on each $y \in E^\times$ with $y \in U^1_{\mathfrak{A}}$ have the same type character on $H^1$. -/
theorem typeChar_eq_of_unitsFilt_one {hα : Algebra.leftMulMatrix v α ∈ radPow F A (-(n : ℤ))}
    {ξ ξ' : Eˣ →* ℂˣ} (hξ : IsCompatible ψ n α ξ) (hξ' : IsCompatible ψ n α ξ')
    (h : ∀ y : Eˣ, embGL v y ∈ unitsFilt F A 1 → ξ' y = ξ y) {g : GL (Fin 2) F}
    (hg : g ∈ jGroup v hv (n / 2 + 1)) (h1 : g ∈ unitsFilt F A 1) :
    typeChar hv ψ hψ n α hα ξ' hξ' ⟨g, hg⟩ = typeChar hv ψ hψ n α hα ξ hξ ⟨g, hg⟩ := by
  obtain ⟨y, hy⟩ := (mem_jGroup hv _ g).1 hg
  rw [typeChar_apply hv ψ hψ n α hα ξ' hξ' _ y hy, typeChar_apply hv ψ hψ n α hα ξ hξ _ y hy]
  have hy1 : embGL v y ∈ unitsFilt F A 1 := by
    have e : embGL v y = g * ((embGL v y)⁻¹ * g)⁻¹ := by group
    rw [e]
    exact (unitsFilt F A 1).mul_mem h1 ((unitsFilt F A 1).inv_mem (unitsFilt_anti (by omega) hy))
  simp only [typeCharAux, h y hy1]

variable [Algebra.IsQuadraticExtension F E]

set_option maxHeartbeats 400000 in
/-- **The type inside a representation, even level** (BH §15.6 and §19.3). Let $2 \ne 0$ in $k_F$, let $\alpha \in E$ be minimal of even level $n \ge 2$ with $\alpha \in \mathfrak{P}^{-n}_{\mathfrak{A}}$, and let $\pi$ be an admissible representation of $GL_2(F)$ with a nonzero vector on which $U^{n/2+1}_{\mathfrak{A}}$ acts by $\psi_\alpha$. Then there are a character $\xi$ compatible with $\alpha$ and a normalized type $\Lambda$ for $\xi$ with a nonzero $J_\alpha$-map from $\Lambda$ to $\pi$. -/
theorem exists_evenType_of_rep (h2 : (2 : 𝓀[F]) ≠ 0)
    (hα : Algebra.leftMulMatrix v α ∈ radPow F A (-(n : ℤ))) (hαm : IsMinimalElt F n α)
    (hn : 2 * (n / 2) = n) (hm : 1 ≤ n / 2) {π : SmoothRep (GL (Fin 2) F)}
    (hadm : π.IsAdmissible) {w₀ : π.V} (hw₀ : w₀ ≠ 0)
    (hw₀U : ∀ g ∈ unitsFilt F A (n / 2 + 1),
      π.ρ g w₀ = psiAlphaFun F ψ (Algebra.leftMulMatrix v α) g • w₀) :
    ∃ (ξ : Eˣ →* ℂˣ) (hξ : IsCompatible ψ n α ξ) (W : Type u) (_ : AddCommGroup W)
      (_ : Module ℂ W) (Λ : Representation ℂ (jGroup v hv (n / 2)) W),
      FiniteDimensional ℂ W ∧ Λ.IsIrreducible ∧
      Representation.IsIrreducible
        (Λ.comp ((jOne hv (n / 2)).subgroupOf (jGroup v hv (n / 2))).subtype) ∧
      IsThetaScalar hv ψ hψ hα ξ hξ Λ ∧
      (∀ c : Fˣ, Λ ⟨scalarGL F 2 c, scalarGL_mem_jGroup hv _ c⟩ =
        (ξ (Units.map (algebraMap F E).toMonoidHom c) : ℂ) • 1) ∧
      IsDetNormal ξ Λ ∧
      ∃ T : W →ₗ[ℂ] π.V, T ≠ 0 ∧ ∀ (j : jGroup v hv (n / 2)) w, π.ρ j (T w) = T (Λ j w) := by
  obtain ⟨ξ, hξ, w, hw, hwJ⟩ := exists_typeChar_eigenvector hv ψ hψ hα hadm hw₀ hw₀U
  set S := evenSub hv ψ hψ hα hξ π with hS
  have hwS : w ∈ S := by
    refine ⟨fun g hg _ => hwJ ⟨g, hg⟩, fun c => ?_⟩
    have hc : scalarGL F 2 c ∈ jGroup v hv (n / 2 + 1) := scalarGL_mem_jGroup hv _ c
    have e : (⟨scalarGL F 2 c, hc⟩ : jGroup v hv (n / 2 + 1)) =
        ⟨embGL v (Units.map (algebraMap F E).toMonoidHom c), embGL_mem_jGroup hv _ _⟩ :=
      Subtype.ext (embGL_algebraMap c).symm
    refine (hwJ ⟨_, hc⟩).trans ?_
    rw [e, typeChar_apply_embGL]
  have : FiniteDimensional ℂ S :=
    have := hadm _ (isOpen_unitsFilt A (n + 1))
    Submodule.finiteDimensional_of_le
      ((evenSub_le_eigenSub hv ψ hψ π).trans (eigenSub_psiAlpha_le_fixedVectors ψ hψ hα π))
  have : Nontrivial S := ⟨⟨⟨w, hwS⟩, 0, fun h => hw (congrArg Subtype.val h)⟩⟩
  let ρS : Representation ℂ (jGroup v hv (n / 2)) S := Representation.subrepresentation (π.ρ.comp (jGroup v hv (n / 2)).subtype) S
    (fun g _ hx => evenSub_stable hv ψ hψ hn hm hαm.1 π g.2 hx)
  obtain ⟨a, ha⟩ := exists_isIrreducible_subrep ρS
  obtain ⟨incl, hincl, hincl_inj, hincl_val⟩ : ∃ incl : a.toSubmodule →ₗ[ℂ] π.V,
      (∀ g x, incl (a.toRepresentation g x) = π.ρ g (incl x)) ∧ Function.Injective incl ∧
        ∀ x, incl x = ((x : S) : π.V) :=
    ⟨S.subtype ∘ₗ a.toSubmodule.subtype, fun _ _ => rfl,
      Subtype.val_injective.comp Subtype.val_injective, fun _ => rfl⟩
  have hθ' : ∀ (g : (jGroup v hv (n / 2))) (hg : (g : GL (Fin 2) F) ∈ jGroup v hv (n / 2 + 1)),
      (g : GL (Fin 2) F) ∈ unitsFilt F A 1 →
        a.toRepresentation g = (typeChar hv ψ hψ n α hα ξ hξ ⟨g, hg⟩ : ℂ) • 1 := by
    intro g hg h1
    refine LinearMap.ext fun x => hincl_inj ?_
    rw [hincl, LinearMap.smul_apply, one_apply_eq_self, map_smul, hincl_val]
    exact x.1.2.1 g hg h1
  have hz' : ∀ c : Fˣ, a.toRepresentation ⟨scalarGL F 2 c, scalarGL_mem_jGroup hv _ c⟩ =
      (ξ (Units.map (algebraMap F E).toMonoidHom c) : ℂ) • 1 := by
    intro c
    refine LinearMap.ext fun x => hincl_inj ?_
    rw [hincl, LinearMap.smul_apply, one_apply_eq_self, map_smul, hincl_val]
    exact x.1.2.2 c
  obtain ⟨W, _, _, Λ₁, hfd, hirr, hirr1, hθ₁, hz₁, hd₁⟩ :=
    exists_evenType_detNormal hv ψ hψ hα ξ hξ (Or.inl h2) hαm hn hm
  obtain ⟨φ, T, hφ, hT⟩ := evenType_iso_twist hαm hn hm hirr1 hθ₁ hθ' hz₁ hz'
  let ι : Eˣ →* (jGroup v hv (n / 2)) := (embGL v).codRestrict (jGroup v hv (n / 2)) (fun y => embGL_mem_jGroup hv _ y)
  let ξ' : Eˣ →* ℂˣ := ξ * φ.comp ι
  have hφU : ∀ y, embGL v y ∈ unitsFilt F A 1 → φ (ι y) = 1 := fun y hy =>
    hφ _ (jOne_le_fJOne hv _ ⟨embGL_mem_jGroup hv _ y, hy⟩)
  have hξ'U : ∀ y, embGL v y ∈ unitsFilt F A 1 → ξ' y = ξ y := fun y hy => by
    change ξ y * φ (ι y) = ξ y
    rw [hφU y hy, mul_one]
  have hξ' : IsCompatible ψ n α ξ' := fun y hy => by
    rw [hξ'U y (unitsFilt_anti (by omega) ((hv.embGL_mem_unitsFilt_iff _ y).2 hy))]
    exact hξ y hy
  have hξ'c : ∀ c : Fˣ, ξ' (Units.map (algebraMap F E).toMonoidHom c) =
      ξ (Units.map (algebraMap F E).toMonoidHom c) := fun c => by
    have e : ι (Units.map (algebraMap F E).toMonoidHom c) =
        ⟨scalarGL F 2 c, scalarGL_mem_jGroup hv _ c⟩ := Subtype.ext (embGL_algebraMap c)
    change ξ _ * φ (ι _) = _
    rw [e, hφ _ (scalarGL_mem_fJOne hv _ c), mul_one]
  let H := (jOne hv (n / 2)).subgroupOf (jGroup v hv (n / 2))
  let Λ := twistRepr Λ₁ φ
  have hΛN : ∀ g ∈ (fJOne hv (n / 2)).subgroupOf (jGroup v hv (n / 2)), Λ g = Λ₁ g := fun g hg => by
    change (φ g : ℂ) • Λ₁ g = Λ₁ g
    rw [hφ g hg, Units.val_one, one_smul]
  have hres : Λ.comp H.subtype = Λ₁.comp H.subtype := by
    ext g : 1
    exact hΛN _ (jOne_le_fJOne hv _ g.2)
  have h1' : Representation.IsIrreducible (Λ.comp H.subtype) := by
    rw [hres]
    exact hirr1
  obtain ⟨w1, hw1⟩ := @exists_ne W (nontrivial_of_isIrreducible Λ₁) 0
  let T' : W →ₗ[ℂ] π.V := incl ∘ₗ (T.symm : W →ₗ[ℂ] a.toSubmodule)
  refine ⟨ξ', hξ', W, inferInstance, inferInstance, Λ, hfd,
    CyclicExt.isIrreducible_of_restrict Λ H.subtype, h1', fun g hg h1 => ?_, fun c => ?_,
    fun x => ?_, T', fun h => hw1 ?_, fun j w => ?_⟩
  · rw [hΛN g (jOne_le_fJOne hv _ ⟨g.2, h1⟩), hθ₁ g hg h1,
      typeChar_eq_of_unitsFilt_one hv ψ hψ hξ hξ' hξ'U hg h1]
  · rw [hΛN ⟨scalarGL F 2 c, scalarGL_mem_jGroup hv _ c⟩ (scalarGL_mem_fJOne hv _ c), hz₁ c, hξ'c]
  · have hdx : LinearMap.det (Λ₁ (ι x)) = (ξ x : ℂ) ^ Module.finrank ℂ W := hd₁ x
    change LinearMap.det ((φ (ι x) : ℂ) • Λ₁ (ι x)) = ((ξ x * φ (ι x) : ℂˣ) : ℂ) ^ _
    rw [LinearMap.det_smul, hdx, Units.val_mul, mul_pow, mul_comm]
  · have h0 : incl (T.symm w1) = incl 0 := by
      rw [map_zero]
      exact LinearMap.congr_fun h w1
    simpa using hincl_inj h0
  · have e : Λ j w = T (a.toRepresentation j (T.symm w)) := by
      rw [hT, T.apply_symm_apply]
      rfl
    change π.ρ j (incl (T.symm w)) = incl (T.symm (Λ j w))
    rw [e, T.symm_apply_apply, hincl]

end TypeOfRep

section Datum

open Matrix Langlands.WeilGroup Langlands.WeilGroup.FiniteExt

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]

/-- **Exhaustion at even level** (BH §15.6 and §19.3). Let $2 \ne 0$ in $k_K$, let $\alpha \in L$ be minimal of even level $n \ge 2$ with $\alpha \in \mathfrak{P}^{-n}_{\mathfrak{A}}$ for a basis adapted to $\mathfrak{A}$, and let $\pi$ be an irreducible admissible representation of $GL_2(K)$ with a nonzero vector on which $U^{n/2+1}_{\mathfrak{A}}$ acts by $\psi_\alpha$. Then $\pi$ is the representation of an even datum. -/
theorem exists_evenDatum_iso (h2 : (2 : 𝓀[K]) ≠ 0) {A : ChainOrder}
    {v : Module.Basis (Fin 2) K L} (hv : IsAdapted A v) (ψ : AddChar K ℂ) (hψ : IsConductor ψ (-1))
    {n : ℕ} (hn : 2 * (n / 2) = n) (hm : 1 ≤ n / 2) {α : L}
    (hα : Algebra.leftMulMatrix v α ∈ radPow K A (-(n : ℤ))) (hαm : IsMinimalElt K n α)
    {π : SmoothRep (GL (Fin 2) K)} (hπ : π.IsIrreducible) (hadm : π.IsAdmissible) {w₀ : π.V}
    (hw₀ : w₀ ≠ 0)
    (hw₀U : ∀ g ∈ unitsFilt K A (n / 2 + 1),
      π.ρ g w₀ = psiAlphaFun K ψ (Algebra.leftMulMatrix v α) g • w₀) :
    ∃ (ξ : Lˣ →* ℂˣ) (D : EvenDatum K L ξ), D.rep.Iso π := by
  have : Algebra.IsSeparable K L := isSeparable_of_two_ne_zero K L (two_ne_zero_of_residue h2)
  obtain ⟨ξ, hξ, W, _, _, Λ, hfd, hirr, hirr1, hθ, hz, hd, T, hT0, hT⟩ :=
    exists_evenType_of_rep hv ψ hψ h2 hα hαm hn hm hadm hw₀ hw₀U
  obtain ⟨hmin, hlev⟩ := hξ.isMinimal (Or.inl h2) hψ (by omega) hαm
  subst hlev
  let D : EvenDatum K L ξ :=
    { ψ := ψ, hψ := hψ, A := A, v := v, hv := hv, ξ₀ := ξ, n := level ξ, level_eq := rfl,
      α := α, hα := hα, compat := hξ, χ := 1, minimal := hmin, even := hn, pos := hm,
      minElt := hαm, smooth := isSmoothChar_one', eq := (twistChar_one ξ).symm, W := W,
      Λ₀ := Λ, irreducible := hirr, irreducible_jOne := hirr1, theta := hθ, central := hz,
      det := hd }
  have hind : D.indRep.Iso π :=
    cIndRep_iso_of_hom (isOpen_jGroup hv _) hθ.isOpen_ker D.indRep_props.1 hπ T hT0 hT
  have h1o : IsOpen ((1 : GL (Fin 2) K →* ℂˣ).ker : Set (GL (Fin 2) K)) := by simp
  have heq : detChar K 2 (1 : Kˣ →* ℂˣ) = 1 := by
    refine MonoidHom.ext fun g => ?_
    simp [detChar]
  exact ⟨ξ, D, ((D.indRep.twist_congr_iso _ _ h1o heq).trans (D.indRep.twist_one_iso h1o)).trans
    hind⟩

/-- An even datum gives a pair with the same character. -/
theorem exists_evenPair_of_datum [Algebra.IsSeparable K L] {ξ : Lˣ →* ℂˣ} (D : EvenDatum K L ξ)
    {π : SmoothRep (GL (Fin 2) K)} (h : D.rep.Iso π) :
    ∃ (P : TamePair K) (D : EvenDatum K P.L P.ξ), π.Iso D.rep :=
  ⟨⟨L, ξ, D.eq ▸ D.minimal.admissible.twist D.smooth⟩, D, h.symm⟩

end Datum

section Assembly

open Langlands.WeilGroup Langlands.WeilGroup.FiniteExt

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Exhaustion for a nonsplit stratum of even level (maximal order).** Let $2 \ne 0$ in $k_K$ and let $n \ge 2$ be even. If $\pi$ contains a stratum $(\mathfrak{M}, n, \alpha)$ whose characteristic polynomial has no root modulo $\mathfrak{p}^{1-n}$, then $\pi$ is the representation of an even datum. -/
theorem exists_evenDatum_of_maximal (h2 : (2 : 𝓀[K]) ≠ 0) {ψ : AddChar K ℂ}
    (hψ : IsConductor ψ (-1)) {π : SmoothRep (GL (Fin 2) K)} (hπ : π.IsIrreducible)
    (hadm : π.IsAdmissible) {n : ℕ} (hn : 2 * (n / 2) = n) (hm : 1 ≤ n / 2)
    {α : Matrix (Fin 2) (Fin 2) K} (hα : α ∈ radPow K maximal (-(n : ℤ)))
    (hD : ∀ r ∈ ordBall K (-(n : ℤ)),
      r ^ 2 - ((α 0 0 - α 1 1) ^ 2 + 4 * α 0 1 * α 1 0) ∉ ordBall K (1 - 2 * n))
    (hc : ContainsOn π (unitsFilt K maximal n) (psiAlphaFun K ψ α)) :
    ∃ (P : TamePair K) (D : EvenDatum K P.L P.ξ), π.Iso D.rep := by
  obtain ⟨β, hβ, hαβ, w₀, hw₀, hw₀U⟩ :=
    exists_refined_stratum hadm hψ maximal (j := n / 2 + 1) (by omega) (by omega) (by omega) hα hc
  obtain ⟨L, _, v, γ, hv, hmat, hmin⟩ :=
    exists_field_of_maximal h2 hβ (matDisc_transfer hα hαβ hD)
  have := isSeparable_of_two_ne_zero K L (two_ne_zero_of_residue h2)
  subst hmat
  obtain ⟨ξ, D, hD⟩ := exists_evenDatum_iso h2 hv ψ hψ hn hm hβ hmin hπ hadm hw₀ hw₀U
  exact exists_evenPair_of_datum D hD

end Assembly


end Langlands.LocalGL2
