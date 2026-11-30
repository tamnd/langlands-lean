/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.StrataSplit

/-!
# Refinement of strata

This file proves the refinement step of BH §13. Suppose an admissible representation $\pi$ of $GL_2(F)$ contains the character $\psi_\alpha$ of $U^n_{\mathfrak{A}}$, with $\alpha \in \mathfrak{P}^{-n}_{\mathfrak{A}}$. Then for every $j$ with $1 \le j \le n$ and $n + 1 \le 2j$, there is $\beta \equiv \alpha$ modulo $\mathfrak{P}^{1-n}_{\mathfrak{A}}$ such that $\pi$ contains $\psi_\beta$ on the larger group $U^j_{\mathfrak{A}}$.

## Main results

* `Langlands.LocalGL2.commutator_mem_unitsFilt_two_mul`: commutators of $U^n_{\mathfrak{A}}$ lie in $U^{2n}_{\mathfrak{A}}$.
* `Langlands.LocalGL2.exists_refined_stratum`: the refinement of a stratum.

## Proof notes

Let $W$ be the space of vectors fixed by $U^{n+1}_{\mathfrak{A}}$ on which $U^n_{\mathfrak{A}}$ acts by $\psi_\alpha$. It is finite dimensional and not zero. Since $2j \ge n + 1$, the group $U^j_{\mathfrak{A}} / U^{n+1}_{\mathfrak{A}}$ is abelian, and it preserves $W$ because it normalizes $U^n_{\mathfrak{A}}$ and fixes $\psi_\alpha$. A common eigenvector gives a character of $U^j_{\mathfrak{A}}$ trivial on $U^{n+1}_{\mathfrak{A}}$. By duality this character is $\psi_\beta$ for some $\beta \in \mathfrak{P}^{-n}_{\mathfrak{A}}$, and $\beta \equiv \alpha$ modulo $\mathfrak{P}^{1-n}_{\mathfrak{A}}$ because both agree on $U^n_{\mathfrak{A}}$.

## Still open

* The field of a simple stratum.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, §12 and §13.
-/

namespace Langlands.LocalGL2

open LocalGL1 ValuativeRel Matrix ChainOrder SmoothRep

universe u

section Refine

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **Commutators of $U^n_{\mathfrak{A}}$ lie in $U^{2n}_{\mathfrak{A}}$.** For $n \ge 1$ and $g, h \in U^n_{\mathfrak{A}}$, the commutator $g^{-1} h^{-1} g h$ lies in $U^{2n}_{\mathfrak{A}}$. -/
theorem commutator_mem_unitsFilt_two_mul {A : ChainOrder} {n : ℕ} (hn : 1 ≤ n)
    {g h : GL (Fin 2) F} (hg : g ∈ unitsFilt F A n) (hh : h ∈ unitsFilt F A n) :
    g⁻¹ * h⁻¹ * g * h ∈ unitsFilt F A (2 * n) := by
  rw [mem_unitsFilt_iff (by omega)]
  have hG : ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * g = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hH : ((h⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * h = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have e : ((g⁻¹ * h⁻¹ * g * h : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) - 1 =
      ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * ((h⁻¹ : GL (Fin 2) F) :
        Matrix (Fin 2) (Fin 2) F) *
        (((g : Matrix (Fin 2) (Fin 2) F) - 1) * ((h : Matrix (Fin 2) (Fin 2) F) - 1) -
          ((h : Matrix (Fin 2) (Fin 2) F) - 1) * ((g : Matrix (Fin 2) (Fin 2) F) - 1)) := by
    simp only [Units.val_mul]
    calc _ = ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
          ((h⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * g * h -
          ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
          (((h⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * h) * g := by
          rw [hH, mul_one, hG]
      _ = _ := by noncomm_ring
  rw [e]
  have hX := (mem_unitsFilt_iff hn).1 hg
  have hY := (mem_unitsFilt_iff hn).1 hh
  have := mul_mem_radPow
    (mul_mem_radPow (unitsFilt_anti (Nat.zero_le n) ((unitsFilt F A n).inv_mem hg)).1
      (unitsFilt_anti (Nat.zero_le n) ((unitsFilt F A n).inv_mem hh)).1)
    (sub_mem (mul_mem_radPow hX hY) (mul_mem_radPow hY hX))
  exact radPow_anti (by push_cast; omega) this

/-- **Refinement of a stratum** (BH §15). Let $\pi$ be admissible and let $\pi$ contain the stratum $(\mathfrak{A}, n, \alpha)$ with $\alpha \in \mathfrak{P}^{-n}_{\mathfrak{A}}$. Let $1 \le j \le n$ with $n + 1 \le 2j$. Then there is $\beta \in \mathfrak{P}^{-n}_{\mathfrak{A}}$ with $\alpha - \beta \in \mathfrak{P}^{1-n}_{\mathfrak{A}}$ such that $\pi$ contains $\psi_\beta$ on $U^j_{\mathfrak{A}}$. -/
theorem exists_refined_stratum {π : SmoothRep (GL (Fin 2) F)} (hπ : π.IsAdmissible)
    {ψ : AddChar F ℂ} (hψ : IsConductor ψ (-1)) (A : ChainOrder) {n j : ℕ} (hj : 1 ≤ j)
    (hjn : j ≤ n) (h2j : n + 1 ≤ 2 * j) {α : Matrix (Fin 2) (Fin 2) F}
    (hα : α ∈ radPow F A (-(n : ℤ))) (hc : ContainsOn π (unitsFilt F A n) (psiAlphaFun F ψ α)) :
    ∃ β ∈ radPow F A (-(n : ℤ)), α - β ∈ radPow F A (1 - n) ∧
      ContainsOn π (unitsFilt F A j) (psiAlphaFun F ψ β) := by
  have hn : 1 ≤ n := hj.trans hjn
  set W := fixedVectors π.ρ (unitsFilt F A (n + 1)) ⊓
    eigenSub π (unitsFilt F A n) (psiAlphaFun F ψ α) with hWdef
  have hfin : FiniteDimensional ℂ W :=
    have := hπ _ (isOpen_unitsFilt A (n + 1))
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨v₀, hv₀, hv₀U⟩ := hc
  have hne : W ≠ ⊥ := by
    intro h
    apply hv₀
    refine (Submodule.mem_bot ℂ).1 (h ▸ ⟨fun g hg => ?_, hv₀U⟩)
    rw [hv₀U g (unitsFilt_anti (by omega) hg), psiAlphaFun_eq_one_of_mem hψ hα hg, one_smul]
  have hst : ∀ g : unitsFilt F A j, ∀ v ∈ W, π.ρ g v ∈ W := by
    rintro ⟨g, hg⟩ v ⟨hvf, hve⟩
    have hg0 : g⁻¹ ∈ unitsFilt F A 0 := unitsFilt_anti (Nat.zero_le j) ((unitsFilt F A j).inv_mem hg)
    have hg1 : g⁻¹ ∈ unitsFilt F A 1 := unitsFilt_anti hj ((unitsFilt F A j).inv_mem hg)
    have e : ∀ h : GL (Fin 2) F, h * g = g * (g⁻¹ * h * g⁻¹⁻¹) := fun h => by group
    refine ⟨fun h hh => ?_, fun h hh => ?_⟩
    · have hc := conj_mem_unitsFilt hg0 hh
      change π.ρ h (π.ρ g v) = π.ρ g v
      rw [← mul_apply_eq_comp, ← map_mul, e, map_mul, mul_apply_eq_comp, hvf _ hc]
    · have hc := conj_mem_unitsFilt hg0 hh
      change π.ρ h (π.ρ g v) = psiAlphaFun F ψ α h • π.ρ g v
      rw [← mul_apply_eq_comp, ← map_mul, e, map_mul, mul_apply_eq_comp, hve _ hc, map_smul,
        psiAlphaFun_conj_of_mem hψ hn hα hg1 hh]
  have hcomm : ∀ g h : unitsFilt F A j, ∀ v ∈ W,
      π.ρ g (π.ρ h v) = π.ρ h (π.ρ g v) := by
    intro g h v hv
    have hc := unitsFilt_anti h2j (commutator_mem_unitsFilt_two_mul hj g.2 h.2)
    have e : (g : GL (Fin 2) F) * h =
        h * g * ((g : GL (Fin 2) F)⁻¹ * (h : GL (Fin 2) F)⁻¹ * g * h) := by
      group
    rw [← mul_apply_eq_comp, ← map_mul, e, map_mul, mul_apply_eq_comp, hv.1 _ hc, map_mul,
      mul_apply_eq_comp]
  obtain ⟨w, hwW, hw0, hc⟩ := exists_common_eigenvector (fun g : unitsFilt F A j => π.ρ g) W hfin
    hne hst hcomm
  choose c hc using hc
  have hsmul : ∀ a b : ℂ, a • w = b • w → a = b := fun a b h => smul_left_injective ℂ hw0 h
  have hmul : ∀ g h : unitsFilt F A j, c (g * h) = c g * c h := by
    intro g h
    apply hsmul
    rw [← hc, Subgroup.coe_mul, map_mul, mul_apply_eq_comp, hc, map_smul, hc, smul_smul,
      mul_comm (c h)]
  have hone : ∀ g : unitsFilt F A j, (g : GL (Fin 2) F) ∈ unitsFilt F A (n + 1) → c g = 1 :=
    fun g hg => hsmul _ _ (by rw [← hc, one_smul]; exact hwW.1 _ hg)
  have hcongr : ∀ g h : unitsFilt F A j,
      (((h : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) - (g : GL (Fin 2) F)) ∈
        radPow F A (n + 1) → c g = c h := by
    intro g h hgh
    have key : ((g⁻¹ * h : unitsFilt F A j) : GL (Fin 2) F) ∈ unitsFilt F A (n + 1) := by
      rw [mem_unitsFilt_iff (by omega)]
      have e : (((g⁻¹ * h : unitsFilt F A j) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) - 1 =
          (((g : GL (Fin 2) F)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
            (((h : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) - (g : GL (Fin 2) F)) := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [mul_sub, ← Units.val_mul ((g : GL (Fin 2) F)⁻¹) (g : GL (Fin 2) F), inv_mul_cancel,
          Units.val_one, Units.val_mul]
      rw [e]
      have := mul_mem_radPow
        (unitsFilt_anti (Nat.zero_le j) ((unitsFilt F A j).inv_mem g.2)).1 hgh
      rwa [zero_add] at this
    rw [show h = g * (g⁻¹ * h) by group, hmul, hone _ key, mul_one]
  choose x hxU hx using fun y : radPow F A j => exists_unitsFilt_eq_one_add (A := A) hj y.2
  let xs : radPow F A j → unitsFilt F A j := fun y => ⟨x y, hxU y⟩
  have hxs : ∀ y, (((xs y : GL (Fin 2) F)) : Matrix (Fin 2) (Fin 2) F) = 1 + y := hx
  let χ : AddChar (radPow F A j) ℂ :=
    { toFun := fun y => c (xs y)
      map_zero_eq_one' := hone _ (by
        rw [mem_unitsFilt_iff (by omega), hxs]
        simp)
      map_add_eq_mul' := fun a b => by
        rw [hcongr (xs (a + b)) (xs a * xs b) ?_, hmul]
        have e : ((((xs a * xs b : unitsFilt F A j) : GL (Fin 2) F)) : Matrix (Fin 2) (Fin 2) F) -
            ((xs (a + b) : GL (Fin 2) F)) =
            (a : Matrix (Fin 2) (Fin 2) F) * b := by
          rw [Subgroup.coe_mul, Units.val_mul, hxs, hxs, hxs, AddSubgroup.coe_add]
          noncomm_ring
        rw [e]
        exact radPow_anti (by omega) (mul_mem_radPow a.2 b.2) }
  have hχ : ∀ y : radPow F A j, (y : Matrix (Fin 2) (Fin 2) F) ∈ radPow F A ((n : ℤ) + 1) →
      χ y = 1 := by
    intro y hy
    refine hone _ ?_
    rw [mem_unitsFilt_iff (by omega), hxs, add_sub_cancel_left]
    exact_mod_cast hy
  obtain ⟨β, hβ, hβχ⟩ := exists_eq_psi_trace_radPow hψ A j (n + 1) χ hχ
  have hwβ : ∀ g ∈ unitsFilt F A j, π.ρ g w = psiAlphaFun F ψ β g • w := by
    intro g hg
    let y : radPow F A j := ⟨(g : Matrix (Fin 2) (Fin 2) F) - 1, (mem_unitsFilt_iff hj).1 hg⟩
    have h1 : c ⟨g, hg⟩ = c (xs y) := hcongr _ _ (by
      change (((xs y : GL (Fin 2) F)) : Matrix (Fin 2) (Fin 2) F) - g ∈ _
      rw [hxs, show (1 : Matrix (Fin 2) (Fin 2) F) + ((g : Matrix (Fin 2) (Fin 2) F) - 1) - g = 0
        by abel]
      exact zero_mem _)
    have h2 : c (xs y) = psiAlphaFun F ψ β g := hβχ y
    change π.ρ (⟨g, hg⟩ : unitsFilt F A j) w = _
    rw [hc, h1, h2]
  refine ⟨β, by rw [show (-(n : ℤ)) = 1 - ((n : ℤ) + 1) by ring]; exact hβ, ?_, w, hw0, hwβ⟩
  apply mem_radPow_of_forall_psi_trace hψ
  intro X hX
  obtain ⟨g, hg, hgX⟩ := exists_unitsFilt_eq_one_add (A := A) hn hX
  have hab : psiAlphaFun F ψ α g = psiAlphaFun F ψ β g :=
    hsmul _ _ (by rw [← hwW.2 g hg, hwβ g (unitsFilt_anti hjn hg)])
  rw [psiAlphaFun, psiAlphaFun, hgX, add_sub_cancel_left] at hab
  have hb0 : ψ (β * X).trace ≠ 0 := fun h0 => by
    have h1 := AddChar.map_zero_eq_one ψ
    rw [← add_neg_cancel (β * X).trace, AddChar.map_add_eq_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  rw [sub_mul, trace_sub, AddChar.map_sub_eq_div, hab, div_self hb0]

end Refine

end Langlands.LocalGL2
