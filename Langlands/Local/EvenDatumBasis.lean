/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.EvenDatum
import Langlands.Local.TypeCharAgree

/-!
# Even data with the same basis

Two even data for one pair $(L/K, \xi)$, with the same chain order and the same basis, give isomorphic representations. The two data may differ in $\psi$, $\alpha$, the factorization $\xi = \xi_0 \otimes \chi_L$ and the type $\Lambda_0$. The field of an even datum is unramified (`Langlands.LocalGL2.EvenDatum.isUnramifiedExt`), so the results hold for each residue characteristic, also for $p = 2$.

## Main results

* `Langlands.isIrreducible_twistRepr`: the twist of an irreducible representation by a character is irreducible.
* `Langlands.LocalGL2.typeChar_eq_mul_detChar`: two type characters for $\xi = \xi' \otimes \varphi_E$ on the same group differ by $\varphi \circ \det$.
* `Langlands.LocalGL2.EvenDatum.n_eq`: two data for one pair have the same level.
* `Langlands.LocalGL2.EvenDatum.rep_iso_of_eq_basis`: two data with the same chain order and basis give isomorphic representations.

## Proof notes

Write $\xi_0 = \xi_0' \otimes \varphi_L$ with $\varphi = \chi' \chi^{-1}$. The quotient of the type character $\theta$ by $\theta' \cdot (\varphi \circ \det)$ is a character of $E^\times U^{m+1}_{\mathfrak{A}}$ that is trivial on $E^\times$ and on $U^N_{\mathfrak{A}}$ for large $N$. The descent `Langlands.LocalGL2.unitsFilt_le_of_commutator_mem` shows it is trivial. So $\Lambda_0' \otimes (\varphi \circ \det)$ is $\theta$-scalar, $\xi_0$-scalar on $K^\times$ and determinant normalized for $\xi_0$, and `Langlands.LocalGL2.cIndRep_iso_of_detNormal` compares it with $\Lambda_0$.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, §15 and §19.3.
-/

namespace Langlands

section Twist

variable {G : Type*} [Group G] {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **Twisting preserves irreducibility.** The twist of an irreducible representation by a character has the same invariant subspaces. -/
theorem isIrreducible_twistRepr (Λ : Representation ℂ G W) [Λ.IsIrreducible] (θ : G →* ℂˣ) :
    (twistRepr Λ θ).IsIrreducible := by
  have key : ∀ U : Subrepresentation (twistRepr Λ θ), U.toSubmodule = ⊥ ∨ U.toSubmodule = ⊤ :=
    fun U => (IsSimpleOrder.eq_bot_or_eq_top (⟨U.toSubmodule, fun g w hw => by
      have h := U.toSubmodule.smul_mem ((θ g : ℂ)⁻¹) (U.apply_mem_toSubmodule g hw)
      rwa [twistRepr_apply, smul_smul, inv_mul_cancel₀ (θ g).ne_zero, one_smul] at h⟩ :
        Subrepresentation Λ)).imp
      (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)
  have hbt : (⊥ : Submodule ℂ W) ≠ ⊤ := fun h =>
    (bot_ne_top : (⊥ : Subrepresentation Λ) ≠ ⊤) (Subrepresentation.toSubmodule_injective h)
  have : Nontrivial (Subrepresentation (twistRepr Λ θ)) :=
    ⟨⊥, ⊤, fun h => hbt (congrArg Subrepresentation.toSubmodule h)⟩
  exact ⟨fun U => (key U).imp (fun h => Subrepresentation.toSubmodule_injective h)
    (fun h => Subrepresentation.toSubmodule_injective h)⟩

end Twist

namespace LocalGL2

open Langlands.WeilGroup Langlands.WeilGroup.FiniteExt ValuativeRel Matrix LocalGL1 ChainOrder
  SmoothRep

universe u v

section General

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]
variable {A : ChainOrder} {v : Module.Basis (Fin 2) F E} (hv : IsAdapted A v) {n : ℕ}

/-- The type character is trivial on $U^{n+1}_{\mathfrak{A}}$. -/
theorem typeChar_eq_one (ψ : AddChar F ℂ) (hψ : IsConductor ψ (-1)) (α : E)
    (hα : Algebra.leftMulMatrix v α ∈ radPow F A (-n)) (ξ : Eˣ →* ℂˣ) (hξ : IsCompatible ψ n α ξ)
    (g : jGroup v hv (n / 2 + 1)) (hg : (g : GL (Fin 2) F) ∈ unitsFilt F A (n + 1)) :
    typeChar hv ψ hψ n α hα ξ hξ g = 1 := by
  have hg' : (g : GL (Fin 2) F) ∈ unitsFilt F A (n / 2 + 1) := unitsFilt_anti (by omega) hg
  have h := typeChar_apply_unitsFilt hv ψ hψ n α hα ξ hξ ⟨g, hg'⟩
  rw [psiAlpha_eq_one _ _ _ _ _ _ _ hg] at h
  exact Units.ext h

variable [Algebra.IsQuadraticExtension F E]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Valuation.HasExtension (valuation F) (valuation E)] [Algebra.IsQuadraticExtension F E] in
/-- The determinant of the image of $y \in E^\times$ is $N_{E/F}(y)$. -/
theorem det_embGL_eq_normUnits (v : Module.Basis (Fin 2) F E) (y : Eˣ) :
    Matrix.GeneralLinearGroup.det (embGL v y) = normUnits F E y := by
  ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, val_normUnits, val_embGL,
    Algebra.norm_eq_matrix_det v]

/-- **Two type characters on one group** (BH §15). Let $E/F$ be tamely ramified, and let $(\psi, \alpha, \xi)$ and $(\psi', \alpha', \xi')$ be compatible for the same level $n$, chain order and basis, with $\xi = \xi' \otimes \varphi_E$ for a smooth character $\varphi$ of $F^\times$. Then $\theta = \theta' \cdot (\varphi \circ \det)$ on $E^\times U^{[n/2]+1}_{\mathfrak{A}}$. -/
theorem typeChar_eq_mul_detChar [Algebra.IsSeparable F E] (ht : IsTameQuadratic F E) {ψ ψ' : AddChar F ℂ}
    (hψ : IsConductor ψ (-1)) (hψ' : IsConductor ψ' (-1)) {α α' : E}
    (hα : Algebra.leftMulMatrix v α ∈ radPow F A (-n))
    (hα' : Algebra.leftMulMatrix v α' ∈ radPow F A (-n)) {ξ ξ' : Eˣ →* ℂˣ}
    (hξ : IsCompatible ψ n α ξ) (hξ' : IsCompatible ψ' n α' ξ') {φ : Fˣ →* ℂˣ}
    (hφ : IsSmoothChar F φ) (heq : ξ = twistChar F E ξ' φ) (g : jGroup v hv (n / 2 + 1)) :
    typeChar hv ψ hψ n α hα ξ hξ g =
      typeChar hv ψ' hψ' n α' hα' ξ' hξ' g * detChar F 2 φ (g : GL (Fin 2) F) := by
  let ρ : jGroup v hv (n / 2 + 1) →* ℂˣ := typeChar hv ψ hψ n α hα ξ hξ *
    (typeChar hv ψ' hψ' n α' hα' ξ' hξ' * (detChar F 2 φ).comp (jGroup v hv (n / 2 + 1)).subtype)⁻¹
  let H : Subgroup (GL (Fin 2) F) := ρ.ker.map (jGroup v hv (n / 2 + 1)).subtype
  have hρ : ∀ x, ρ x = 1 ↔ typeChar hv ψ hψ n α hα ξ hξ x =
      typeChar hv ψ' hψ' n α' hα' ξ' hξ' x * detChar F 2 φ (x : GL (Fin 2) F) := fun x => by
    simp only [ρ, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply,
      Subgroup.coe_subtype, mul_inv_eq_one]
  have hE : ∀ y : Eˣ, embGL v y ∈ H := by
    intro y
    refine ⟨⟨embGL v y, embGL_mem_jGroup hv _ y⟩, (hρ _).2 ?_, rfl⟩
    rw [typeChar_apply_embGL, typeChar_apply_embGL, heq, twistChar_apply]
    simp only [detChar, MonoidHom.comp_apply, det_embGL_eq_normUnits]
  have hc : ∀ y : Eˣ, ∀ b ∈ unitsFilt F A (n / 2 + 1),
      embGL v y * b * (embGL v y)⁻¹ * b⁻¹ ∈ H := by
    intro y b hb
    let a : jGroup v hv (n / 2 + 1) := ⟨embGL v y, embGL_mem_jGroup hv _ y⟩
    let c : jGroup v hv (n / 2 + 1) := ⟨b, unitsFilt_le_jGroup hv _ hb⟩
    have hk : a * c * a⁻¹ * c⁻¹ ∈ ρ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one,
        mul_inv_eq_iff_eq_mul, mul_comm]
    exact ⟨_, hk, rfl⟩
  obtain ⟨k, hk⟩ := (isSmoothChar_iff_exists_unitFilt_le φ).1 hφ
  have hN : unitsFilt F A (max (n + 1) (2 * max k 1)) ≤ H := by
    intro x hx
    have hx1 : x ∈ unitsFilt F A (n + 1) := unitsFilt_anti (le_max_left _ _) hx
    have hxJ : x ∈ jGroup v hv (n / 2 + 1) := unitsFilt_le_jGroup hv _ (unitsFilt_anti (by omega) hx1)
    refine ⟨⟨x, hxJ⟩, (hρ _).2 ?_, rfl⟩
    have hd : Matrix.GeneralLinearGroup.det x ∈ unitFilt F (max k 1) :=
      det_mem_unitFilt_of_two_mul (le_max_right _ _) (unitsFilt_anti (le_max_right _ _) hx)
    have h1 : detChar F 2 φ x = 1 := hk (unitFilt_anti (le_max_left _ _) hd)
    rw [typeChar_eq_one hv _ _ _ _ _ _ ⟨x, hxJ⟩ hx1, typeChar_eq_one hv _ _ _ _ _ _ ⟨x, hxJ⟩ hx1,
      one_mul]
    exact h1.symm
  have hU := unitsFilt_le_of_commutator_mem hv ht hE (by omega : 1 ≤ n / 2 + 1) hc hN
  refine (hρ g).1 ?_
  obtain ⟨y, u, hu, hx⟩ := (mem_jGroup_iff_exists_mul hv _ g).1 g.2
  have e : g = ⟨embGL v y, embGL_mem_jGroup hv _ y⟩ * ⟨u, unitsFilt_le_jGroup hv _ hu⟩ :=
    Subtype.ext hx
  obtain ⟨a, ha, hae⟩ := hE y
  obtain ⟨b, hb, hbe⟩ := hU hu
  have ea : a = ⟨embGL v y, embGL_mem_jGroup hv _ y⟩ := Subtype.ext hae
  have eb : b = ⟨u, unitsFilt_le_jGroup hv _ hu⟩ := Subtype.ext hbe
  rw [e, map_mul, ← ea, ← eb, MonoidHom.mem_ker.1 ha, MonoidHom.mem_ker.1 hb, mul_one]

end General

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

namespace EvenDatum

variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
  {ξ : Lˣ →* ℂˣ}

/-- **The level of a datum** does not depend on the factorization: two even data for $(L/K, \xi)$ have the same level. -/
theorem n_eq [Algebra.IsSeparable K L] (D D' : EvenDatum K L ξ) : D'.n = D.n := by
  rw [← D.level_eq, ← D'.level_eq]
  exact le_antisymm
    (level_le_of_twistChar_eq D.minimal.admissible D'.minimal (D.eq.symm.trans D'.eq))
    (level_le_of_twistChar_eq D'.minimal.admissible D.minimal (D'.eq.symm.trans D.eq))

/-- **Data with the same basis** (BH §15 and §19.3). Two even data for $(L/K, \xi)$ with the same chain order and the same basis give isomorphic representations. -/
theorem rep_iso_of_eq_basis [Algebra.IsSeparable K L]
    (D D' : EvenDatum K L ξ) (hA : D'.A = D.A) (hv : D'.v = D.v) : D.rep.Iso D'.rep := by
  have hn := D.n_eq D'
  obtain ⟨ψ', hψ', A', v', hv', ξ₀', n', hl', α', hα', hc', χ', hmin', hev', hpos', hme', hsm',
    heq', W', Λ', hirr', hirr1', hθ', hz', hd'⟩ := D'
  dsimp only at hn hA hv
  subst hn hA hv
  let J := jGroup D.v D.hv (D.n / 2)
  let φ : Kˣ →* ℂˣ := χ' * D.χ⁻¹
  have hφ : IsSmoothChar K φ := isSmoothChar_mul_inv hsm' D.smooth
  have heq0 : D.ξ₀ = twistChar K L ξ₀' φ := by
    ext1 y
    have h := (DFunLike.congr_fun D.eq.symm y).trans (DFunLike.congr_fun heq' y)
    rw [twistChar_apply, twistChar_apply] at h
    rw [twistChar_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, ← mul_assoc, ← h,
      mul_inv_cancel_right]
  let θJ : J →* ℂˣ := (detChar K 2 φ).comp J.subtype
  let Λ₁ : Representation ℂ J W' := twistRepr Λ' θJ
  have := hirr'
  have : Λ₁.IsIrreducible := isIrreducible_twistRepr Λ' θJ
  have hθ1 : IsThetaScalar D.hv D.ψ D.hψ D.hα D.ξ₀ D.compat Λ₁ := by
    intro g hg hg1
    change (θJ g : ℂ) • Λ' g = _
    rw [hθ' g hg hg1, smul_smul, typeChar_eq_mul_detChar D.hv (Or.inr D.isUnramifiedExt) D.hψ hψ' D.hα hα' D.compat hc'
      hφ heq0 ⟨g, hg⟩, Units.val_mul, mul_comm]
    rfl
  have hz1 : ∀ c : Kˣ, Λ₁ ⟨Langlands.scalarGL K 2 c, scalarGL_mem_jGroup D.hv _ c⟩ =
      (D.ξ₀ (Units.map (algebraMap K L).toMonoidHom c) : ℂ) • 1 := by
    intro c
    change (θJ _ : ℂ) • Λ' _ = _
    rw [hz', smul_smul]
    congr 1
    have h := twistChar_comp_algebraMap (ξ := ξ₀') (φ := φ) c
    simp only [MonoidHom.comp_apply] at h
    rw [heq0, h, Units.val_mul]
    simp [θJ, detChar, det_scalarGL_two, mul_comm]
  have hd1 : IsDetNormal D.ξ₀ Λ₁ := by
    intro x
    change LinearMap.det ((θJ _ : ℂ) • Λ' _) = _
    rw [LinearMap.det_smul, hd' x, heq0, twistChar_apply, Units.val_mul, mul_pow, mul_comm]
    simp [θJ, detChar, det_embGL_eq_normUnits]
  have hiso := cIndRep_iso_of_detNormal (Or.inr D.isUnramifiedExt) D.minElt D.even D.pos D.irreducible_jOne D.theta hθ1
    D.central hz1 D.det hd1
  have hφo := isOpen_ker_detChar K 2 φ hφ
  have ho := isOpen_ker_detChar K 2 D.χ D.smooth
  have heqd : detChar K 2 φ * detChar K 2 D.χ = detChar K 2 χ' := by
    refine MonoidHom.ext fun g => ?_
    simp [φ, detChar]
  refine (hiso.symm.twist _ ho).trans ?_
  refine (((cIndRep_twistRepr_iso (Λ := Λ') (detChar K 2 φ) hφo)).twist _ ho).trans ?_
  refine ((cIndRep J Λ').twist_twist_iso _ hφo _ ho (isOpen_ker_mul hφo ho)).trans ?_
  exact (cIndRep J Λ').twist_congr_iso _ _ _ heqd

end EvenDatum

end LocalGL2

end Langlands
