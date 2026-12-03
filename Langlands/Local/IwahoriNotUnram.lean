/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.ExhaustionTame
import Langlands.Local.CIndRepMackey
import Langlands.Local.JGroupCompact
import Langlands.Local.IntertwiningNormalizer
import Langlands.Local.UnramDihedral

/-!
# A ramified stratum on the Iwahori order is not unramified dihedral

Let $K$ be a nonarchimedean local field and let $\kappa_u$ be the unramified quadratic character of $K^\times$. Let $\pi$ be an irreducible admissible representation of $GL_2(K)$ that contains a ramified simple stratum of the Iwahori order: a character $\psi_\alpha$ of $U^{2m+1}_{\mathfrak{J}}$ with $\alpha \in \mathfrak{P}^{-(2m+1)}_{\mathfrak{J}}$ whose corner entries have orders $-m-1$ and $-m$. This file shows that $\pi \otimes (\kappa_u \circ \det) \not\cong \pi$, so the class of $\pi$ is not unramified dihedral. There is no hypothesis on $p$, and the field of the stratum need not be tamely ramified or even separable over $K$.

## Main results

* `Langlands.LocalGL2.detChar_unramQuadChar_eq_one_of_mem_unitsFilt`: $\kappa_u \circ \det$ is trivial on $U^0_{\mathfrak{A}}$.
* `Langlands.LocalGL2.detChar_unramQuadChar_ne_one_of_ord_odd`: $\kappa_u \circ \det$ is not trivial at $g$ when $\det g$ has odd order.
* `Langlands.LocalGL2.not_iso_twist_unramQuadChar_of_iwahori`: $\pi \otimes (\kappa_u \circ \det) \not\cong \pi$.
* `Langlands.LocalGL2.not_isUnramDihedral_of_iwahori`: the class of $\pi$ is not unramified dihedral.

## Proof notes

Refine the stratum to $\beta$ (`Langlands.LocalGL2.exists_refined_stratum`). A root $\gamma$ of the characteristic polynomial of $\beta$ generates a totally ramified quadratic extension $L/K$, $\gamma$ is minimal of level $n = 2m+1$, and $\beta$ is the matrix of $\gamma$ in a basis adapted to $\mathfrak{J}$ (`Langlands.LocalGL2.exists_field_of_iwahori_root`). Then $\pi$ contains a cuspidal type $\Lambda$ of $J = L^\times U^{m+1}_{\mathfrak{J}}$, the induced representation $c\text{-}\mathrm{Ind}_J^G \Lambda$ is irreducible, and $\pi \cong c\text{-}\mathrm{Ind}_J^G \Lambda$.

Put $\theta = \kappa_u \circ \det$ and suppose $\pi \otimes \theta \cong \pi$. Mackey's formula (`Langlands.LocalGL2.exists_intertwining_of_iso_cInd`) gives $y \in G$ with $\Lambda(y x y^{-1}) = \theta(x) \Lambda(x)$ whenever $x, y x y^{-1} \in J$. The character $\theta$ is trivial on $U^0_{\mathfrak{J}}$, so $y$ intertwines $\psi_\alpha$, and $y \in J$. Then $\Lambda(y x y^{-1}) = \Lambda(x)$ for $x \in J$, so $\theta$ is trivial on $J$. But $\gamma \in J$ and $\det \gamma = \det \beta$ has odd order $-2m-1$, so $\theta(\gamma) = -1$.
-/

universe u

namespace Langlands

namespace LocalGL2

open LocalGL1 SmoothRep ValuativeRel ChainOrder Langlands.WeilGroup.FiniteExt

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The character $\kappa_u \circ \det$ is trivial on $U^n_{\mathfrak{A}}$: the determinant of an element of $U^0_{\mathfrak{A}}$ is a unit. -/
theorem detChar_unramQuadChar_eq_one_of_mem_unitsFilt {A : ChainOrder} {n : ℕ}
    {g : GL (Fin 2) K} (hg : g ∈ unitsFilt K A n) : detChar K 2 (unramQuadChar K) g = 1 := by
  have hg0 : g ∈ unitsFilt K A 0 := unitsFilt_anti (Nat.zero_le _) hg
  have hd : (g : Matrix (Fin 2) (Fin 2) K).det *
      ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have h0 := left_ne_zero_of_mul_eq_one hd
  have h0' := right_ne_zero_of_mul_eq_one hd
  have hord := congrArg (ord K) hd
  rw [ord_mul h0 h0', ord_one] at hord
  have h1 := (mem_ordBall_of_ne_zero h0).1 (det_mem_ordBall_zero hg0.1)
  have h2 := (mem_ordBall_of_ne_zero h0').1 (det_mem_ordBall_zero hg0.2.1)
  rw [detChar, MonoidHom.comp_apply, unramQuadChar_apply, Matrix.GeneralLinearGroup.val_det_apply,
    show ord K (g : Matrix (Fin 2) (Fin 2) K).det = 0 by omega, mul_zero, zpow_zero]

/-- The character $\kappa_u \circ \det$ takes the value $-1$, so is not trivial, at an element whose determinant has odd order. -/
theorem detChar_unramQuadChar_ne_one_of_ord_odd {g : GL (Fin 2) K} {k : ℤ}
    (hg : ord K (g : Matrix (Fin 2) (Fin 2) K).det = 2 * k + 1) :
    detChar K 2 (unramQuadChar K) g ≠ 1 := by
  rw [detChar, MonoidHom.comp_apply, unramQuadChar_apply, Matrix.GeneralLinearGroup.val_det_apply,
    hg]
  have hI : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * (2 * k + 1)) = -1 := by
    rw [show 2 * (2 * k + 1) = 4 * k + 2 by ring, _root_.zpow_add, _root_.zpow_mul,
      unitI_zpow_four, one_zpow, one_mul, zpow_two]
    exact Units.ext (by simp)
  rw [hI]
  intro h
  have := congrArg (fun u : ℂˣ => (u : ℂ)) h
  norm_num at this

/-- **A ramified stratum on the Iwahori order is not fixed by $\kappa_u$** (BH §15, §44). Let $\pi$ be an irreducible admissible representation of $GL_2(K)$ that contains $\psi_\alpha$ on $U^{2m+1}_{\mathfrak{J}}$, where $\alpha \in \mathfrak{P}^{-(2m+1)}_{\mathfrak{J}}$, $\alpha_{01} \notin \mathfrak{p}^{-m}_K$ and $\alpha_{10} \notin \mathfrak{p}^{1-m}_K$. Then $\pi \otimes (\kappa_u \circ \det) \not\cong \pi$. There is no hypothesis on $p$. -/
theorem not_iso_twist_unramQuadChar_of_iwahori {ψ : AddChar K ℂ} (hψ : IsConductor ψ (-1))
    {π : SmoothRep (GL (Fin 2) K)} (hπ : π.IsIrreducible) (hadm : π.IsAdmissible) {m : ℕ}
    {α : Matrix (Fin 2) (Fin 2) K} (hα : α ∈ radPow K iwahori (-((2 * m + 1 : ℕ) : ℤ)))
    (h01 : α 0 1 ∉ ordBall K (-(m : ℤ))) (h10 : α 1 0 ∉ ordBall K (1 - m))
    (hc : ContainsOn π (unitsFilt K iwahori (2 * m + 1)) (psiAlphaFun K ψ α)) :
    ¬ (π.twist (detChar K 2 (unramQuadChar K))
      (isOpen_ker_detChar K 2 _ isSmoothChar_unramQuadChar)).Iso π := by
  intro hiso
  obtain ⟨β, hβ, hαβ, w₀, hw₀, hw₀U⟩ :=
    exists_refined_stratum hadm hψ iwahori (j := (2 * m + 1) / 2 + 1) (by omega) (by omega)
      (by omega) hα hc
  obtain ⟨h01', h10'⟩ := corner_transfer hαβ h01 h10
  have hdet := det_ord_of_iwahori hβ h01' h10'
  obtain ⟨L, _, v, γ, -, hv, hmat, hmin⟩ := exists_field_of_iwahori_root hβ h01' h10'
  subst hmat
  have hn1 : 1 ≤ 2 * m + 1 := by omega
  obtain ⟨ξ, Λ, w, hw, hmem, hwJ⟩ :=
    exists_cuspType_eigenvector hv ψ hψ hβ ⟨m, rfl⟩ hadm hw₀ hw₀U
  have hJ := isOpen_jGroup hv ((2 * m + 1 + 1) / 2)
  have hΛ : IsOpen (Λ.ker : Set (jGroup v hv ((2 * m + 1 + 1) / 2))) :=
    IsTypeChar.isOpen_ker hv ψ hψ _ γ hβ ξ (hm := by omega) hmem
  have hI := mem_jGroup_of_intertwines_cuspType_of_isMinimalElt ψ hψ hβ ξ hv hmin hn1 hmem
  have hirr := isIrreducible_cInd _ Λ hJ hΛ range_scalarGL_le_center
    (isCompactModCenter_jGroup hv _) hI
  have e1 := cInd_iso_of_eigenvector hJ hΛ hirr hπ hw hwJ
  have hθ := isOpen_ker_detChar K 2 _ (isSmoothChar_unramQuadChar (K := K))
  have e2 : ((cIndRep _ (charLineRep Λ)).twist (detChar K 2 (unramQuadChar K)) hθ).Iso
      (cInd _ Λ) :=
    ((((cInd_iso_cIndRep Λ).symm.trans e1).twist _ hθ).trans hiso).trans e1.symm
  obtain ⟨y, T, hT, hyT⟩ :=
    exists_intertwining_of_iso_cInd hJ (by rwa [ker_charLineRep]) _ hθ Λ e2
  obtain ⟨u, hu⟩ : ∃ u, T u ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (LinearMap.ext h)
  -- Mackey's formula: `Λ (y x y⁻¹) = θ x * Λ x`.
  have hrel : ∀ (x : GL (Fin 2) K) (hxJ : x ∈ jGroup v hv ((2 * m + 1 + 1) / 2))
      (hx : y * x * y⁻¹ ∈ jGroup v hv ((2 * m + 1 + 1) / 2)),
      (detChar K 2 (unramQuadChar K) x : ℂ) * Λ ⟨x, hxJ⟩ = Λ ⟨_, hx⟩ := by
    intro x hxJ hx
    have h := hyT ⟨x, hxJ⟩ hx u
    rw [charLineRep_apply, map_smul, smul_eq_mul, ← mul_assoc] at h
    exact mul_right_cancel₀ hu h
  -- The element `y` intertwines `ψ_α`, so it lies in `J`.
  have hUJ : ∀ g ∈ unitsFilt K iwahori ((2 * m + 1) / 2 + 1),
      g ∈ jGroup v hv ((2 * m + 1 + 1) / 2) := fun g hg =>
    unitsFilt_le_jGroup hv _ (by rwa [show (2 * m + 1 + 1) / 2 = (2 * m + 1) / 2 + 1 by omega])
  have hyI : Intertwines (unitsFilt K iwahori ((2 * m + 1) / 2 + 1))
      (psiAlphaUnits ψ hψ (2 * m + 1) γ hβ) y := by
    intro x hx
    have h := hrel x (hUJ x x.2) (hUJ _ hx)
    rw [detChar_unramQuadChar_eq_one_of_mem_unitsFilt x.2, Units.val_one, one_mul] at h
    apply Units.ext
    rw [coe_psiAlphaUnits, coe_psiAlphaUnits, ← hmem.1 x, ← hmem.1 ⟨_, hx⟩]
    exact h.symm
  have hyJ := (intertwines_psiAlpha_iff_mem_jGroup ψ hψ hβ hv hmin hn1 y).1 hyI
  -- So `θ` is trivial on `J`, but not at `γ`.
  have hγ0 : γ ≠ 0 := hmin.ne_zero_and_ord.1
  have hγJ := embGL_mem_jGroup hv ((2 * m + 1 + 1) / 2) (Units.mk0 γ hγ0)
  have hyγ : y * embGL v (Units.mk0 γ hγ0) * y⁻¹ ∈ jGroup v hv ((2 * m + 1 + 1) / 2) :=
    (jGroup v hv _).mul_mem ((jGroup v hv _).mul_mem hyJ hγJ) ((jGroup v hv _).inv_mem hyJ)
  have hconj := intertwines_of_mem _ Λ hyJ ⟨_, hγJ⟩ hyγ
  have h : (detChar K 2 (unramQuadChar K) (embGL v (Units.mk0 γ hγ0)) : ℂ) * Λ ⟨_, hγJ⟩ =
      Λ ⟨_, hγJ⟩ := (hrel _ hγJ hyγ).trans (congrArg Units.val hconj)
  have h1 : (detChar K 2 (unramQuadChar K) (embGL v (Units.mk0 γ hγ0)) : ℂ) = 1 := by
    have hΛ0 : (Λ ⟨_, hγJ⟩ : ℂ) ≠ 0 := Units.ne_zero _
    exact (mul_eq_right₀ hΛ0).1 h
  refine detChar_unramQuadChar_ne_one_of_ord_odd (k := -(m : ℤ) - 1) ?_ (Units.ext h1)
  have e : (embGL v (Units.mk0 γ hγ0) : Matrix (Fin 2) (Fin 2) K) = Algebra.leftMulMatrix v γ :=
    rfl
  rw [e, Matrix.det_fin_two, hdet.2]
  ring

/-- **The class of a ramified stratum on the Iwahori order is not unramified dihedral.** Let $\pi$ be an irreducible admissible representation of $GL_2(K)$ that contains a ramified simple stratum of the Iwahori order, as in `Langlands.LocalGL2.not_iso_twist_unramQuadChar_of_iwahori`. Then the class of $\pi$ is not unramified dihedral. There is no hypothesis on $p$. -/
theorem not_isUnramDihedral_of_iwahori {ψ : AddChar K ℂ} (hψ : IsConductor ψ (-1))
    (π : IrrRep (GL (Fin 2) K)) {m : ℕ} {α : Matrix (Fin 2) (Fin 2) K}
    (hα : α ∈ radPow K iwahori (-((2 * m + 1 : ℕ) : ℤ)))
    (h01 : α 0 1 ∉ ordBall K (-(m : ℤ))) (h10 : α 1 0 ∉ ordBall K (1 - m))
    (hc : ContainsOn π.1 (unitsFilt K iwahori (2 * m + 1)) (psiAlphaFun K ψ α)) :
    ¬ IsUnramDihedral (IrrSmooth.mk π) := by
  rintro ⟨π₁, π₂, h₁, h₂, e⟩
  have e₁ : π₁.1.Iso π.1 := Quotient.exact h₁
  have e₂ : π₂.1.Iso π.1 := Quotient.exact h₂
  refine not_iso_twist_unramQuadChar_of_iwahori hψ π.2.1 π.2.2 hα h01 h10 hc ?_
  exact ((e₁.symm.twist _ _).trans e.symm).trans e₂

end LocalGL2

end Langlands
