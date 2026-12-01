/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.GL2Reduction
import Langlands.Local.GL2NonSupercuspidal

/-!
# A second Langlands family for $GL_2$

This file has the fidelity check F3 of spec 06.3 for the conditions `Langlands.IsLanglandsFamily` with $n = 2$, which are the conditions of the statements `Langlands.LocalLanglandsGL 2` and `Langlands.LocalLanglandsGL2Odd`. Spec 06.3 asks for a second family made by a twist on the supercuspidal representations. Here the twist is by a smooth character $\eta$ of $W_K$ with $\eta^2 = 1$, for example the unramified quadratic character, and it acts on the irreducible two-dimensional images, which are the images of the supercuspidal representations.

## Main definitions

* `Langlands.Fidelity.twistIrrRep`: the twist by $\eta$ on the irreducible Weil-Deligne representations of dimension two, and the identity on the others.
* `Langlands.Fidelity.twistIrr`: the same map on the isomorphism classes. It is an involution (`twistIrr_involutive`).
* `Langlands.Fidelity.twistFamily`: the family $\mathrm{rec}'_m = \mathrm{twistIrr} \circ \mathrm{rec}_m$ for $m \le 2$.

## Main results

* `Langlands.Fidelity.isIrreducible_of_conj_smul`: a twist of a conjugate of an irreducible Weil-Deligne representation is irreducible.
* `Langlands.Fidelity.isIrreducible_of_dual`: in dimension two, the dual of an irreducible Weil-Deligne representation is irreducible.
* `Langlands.Fidelity.isLanglandsFamily_twistFamily`: F3, if $\mathrm{rec}$ has the conditions of `IsLanglandsFamily` for $n = 2$, then so has `twistFamily`.
* `Langlands.Fidelity.exists_ne_isLanglandsFamily`: F3, if some irreducible $\rho$ of dimension two is not isomorphic to its twist by $\eta$, then there is a second family with the conditions, different from $\mathrm{rec}$ in dimension two.

## Proof notes

The conditions of `IsLanglandsMap` are checked one by one.

* Central character: $\det(\eta r) = \eta^2 \det r = \det r$ in dimension two.
* Twist: a twist of $\rho$ is irreducible exactly when $\rho$ is, and the twists by $\eta$ and by $\varphi$ commute.
* Dual: in dimension two, ${}^t r(w)^{-1} = (\det r(w))^{-1} J r(w) J^{-1}$ and $-{}^t N = J N J^{-1}$, so the dual of $\rho$ is irreducible exactly when $\rho$ is. The dual of $\eta r$ is $\eta^{-1} \, {}^t r^{-1}$, and $\eta^{-1} = \eta$.
* L-factor: both L-factors are $1$ on the irreducible representations of dimension two (`Langlands.LocalGL2.lFactor_eq_one_of_isIrreducible`).
* Condition 1 is for $m = 1$, where the family is not changed.

So the conditions of `IsLanglandsFamily` do not see the twist by $\eta$ on the supercuspidal part. In the true correspondence, the ε-factors of pairs separate $\mathrm{rec}_2(\pi)$ from its twist by $\eta$ when they are not isomorphic. These factors are not in `LocalLanglandsGL` or `LocalLanglandsGL2Odd`.

## Still open

* A concrete irreducible $\rho$ of dimension two that is not isomorphic to its twist by the unramified quadratic character. The induced representations $\sigma(L, \xi)$ from a ramified quadratic extension $L$ are such examples. The ones from the unramified quadratic extension are isomorphic to their twist by the unramified quadratic character.
* A construction of the unramified quadratic character of $W_K$ in the library.

## References

* [P. Kutzko, *The Langlands conjecture for $GL_2$ of a local field*][Kut80]
* [C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*][BH06], ch. 8 and 10.
-/

namespace Langlands.Fidelity

open Matrix LocalGL2

universe u

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- If $r'(w) = c(w) \, g r(w) g^{-1}$ and $N' = g N g^{-1}$ for a matrix $g$ and scalars $c(w)$, then $\rho'$ is irreducible when $\rho$ is. The subspace $g^{-1} W$ is stable under $\rho$ when $W$ is stable under $\rho'$. -/
theorem isIrreducible_of_conj_smul {m : ℕ} {ρ ρ' : WeilDeligneRep K m} (g : GL (Fin m) ℂ)
    (c : WeilGroup K → ℂˣ)
    (hr : ∀ w, ((ρ'.r w : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) =
      (c w : ℂ) • (((g * ρ.r w * g⁻¹ : GL (Fin m) ℂ)) : Matrix (Fin m) (Fin m) ℂ))
    (hN : ρ'.N = ((g : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) * ρ.N *
      ((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ))
    (hρ : ρ.IsIrreducible) : ρ'.IsIrreducible := by
  set G : Matrix (Fin m) (Fin m) ℂ := ((g : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)
  set Gi : Matrix (Fin m) (Fin m) ℂ := ((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)
  have hGi : Gi * G = 1 := by simp [G, Gi]
  have hGG : G * Gi = 1 := by simp [G, Gi]
  have hr' : ∀ w, ((ρ'.r w : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) =
      (c w : ℂ) • (G * (ρ.r w : Matrix (Fin m) (Fin m) ℂ) * Gi) := by
    intro w; rw [hr w]; simp [G, Gi]
  refine ⟨hρ.1, fun W hW hWN => ?_⟩
  set W' := W.comap (toLin' G)
  have h1 : ∀ w, W' ≤ W'.comap (toLin' (ρ.r w : Matrix (Fin m) (Fin m) ℂ)) := by
    intro w v hv
    simp only [W', Submodule.mem_comap, toLin'_apply] at hv ⊢
    have e : G *ᵥ ((ρ.r w : Matrix (Fin m) (Fin m) ℂ) *ᵥ v) =
        ((c w : ℂ)⁻¹) • ((ρ'.r w : Matrix (Fin m) (Fin m) ℂ) *ᵥ (G *ᵥ v)) := by
      rw [hr' w, mulVec_mulVec, mulVec_mulVec, Matrix.smul_mul, smul_mulVec,
        smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul, Matrix.mul_assoc,
        Matrix.mul_assoc, hGi, Matrix.mul_one]
    rw [e]
    exact W.smul_mem _ (hW w hv)
  have h2 : W' ≤ W'.comap (toLin' ρ.N) := by
    intro v hv
    simp only [W', Submodule.mem_comap, toLin'_apply] at hv ⊢
    have e : G *ᵥ (ρ.N *ᵥ v) = ρ'.N *ᵥ (G *ᵥ v) := by
      rw [hN, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hGi,
        Matrix.mul_one]
    rw [e]
    exact hWN hv
  have hback : ∀ v, G *ᵥ (Gi *ᵥ v) = v :=
    fun v => by rw [mulVec_mulVec, hGG, one_mulVec]
  rcases hρ.2 W' h1 h2 with h | h
  · left
    rw [eq_bot_iff]
    intro v hv
    have : Gi *ᵥ v ∈ W' := by
      simp only [W', Submodule.mem_comap, toLin'_apply]
      rw [hback]
      exact hv
    rw [h, Submodule.mem_bot] at this
    rw [Submodule.mem_bot, ← hback v, this, mulVec_zero]
  · right
    rw [eq_top_iff]
    intro v _
    have : Gi *ᵥ v ∈ W' := by
      rw [h]; exact Submodule.mem_top
    simp only [W', Submodule.mem_comap, toLin'_apply, hback] at this
    exact this


/-- A Weil-Deligne representation $(c r, N)$ with scalars $c(w)$ is irreducible when $(r, N)$ is. -/
theorem isIrreducible_of_smul {m : ℕ} {ρ ρ' : WeilDeligneRep K m} (c : WeilGroup K → ℂˣ)
    (hr : ∀ w, (ρ'.r w : Matrix (Fin m) (Fin m) ℂ) =
      (c w : ℂ) • (ρ.r w : Matrix (Fin m) (Fin m) ℂ))
    (hN : ρ'.N = ρ.N) (hρ : ρ.IsIrreducible) : ρ'.IsIrreducible :=
  isIrreducible_of_conj_smul 1 c (fun w => by simp [hr w]) (by simp [hN]) hρ

/-- The twist of an irreducible Weil-Deligne representation by a character is irreducible. -/
theorem isIrreducible_twistWD {m : ℕ} (φ : WeilGroup K →* ℂˣ)
    (hφ : IsOpen (φ.ker : Set (WeilGroup K))) {ρ : WeilDeligneRep K m} (h : ρ.IsIrreducible) :
    (twistWD φ hφ ρ).IsIrreducible :=
  isIrreducible_of_smul (fun w => φ w) (fun w => coe_twistRep φ ρ.r w) rfl h

/-- The matrix $J = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ in $GL_2(\mathbb{C})$. -/
def jGL : GL (Fin 2) ℂ :=
  ⟨!![0, -1; 1, 0], !![0, 1; -1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- For a $2 \times 2$ matrix $M$, the transpose of the adjugate is $J M J^{-1}$. -/
theorem adjugate_transpose_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (adjugate M)ᵀ = !![0, -1; 1, 0] * M * !![0, 1; -1, 0] := by
  rw [eta_fin_two M, adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The matrix of `jGL`. -/
theorem coe_jGL : ((jGL : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -1; 1, 0] := rfl

/-- The matrix of the inverse of `jGL`. -/
theorem coe_jGL_inv :
    ((jGL⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; -1, 0] := rfl

/-- For $A \in GL_2(\mathbb{C})$, ${}^t A^{-1} = (\det A)^{-1} J A J^{-1}$. -/
theorem transpose_inv_eq (A : GL (Fin 2) ℂ) :
    (((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ))ᵀ =
      (((Matrix.GeneralLinearGroup.det A)⁻¹ : ℂˣ) : ℂ) •
        ((jGL * A * jGL⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, transpose_smul, adjugate_transpose_fin_two,
    Units.val_mul, Units.val_mul, coe_jGL, coe_jGL_inv, Units.val_inv_eq_inv_val,
    Matrix.GeneralLinearGroup.val_det_apply, Ring.inverse_eq_inv']

/-- For a nilpotent $2 \times 2$ matrix $N$, $-{}^t N = J N J^{-1}$, since the trace of $N$ is $0$. -/
theorem neg_transpose_eq {N : Matrix (Fin 2) (Fin 2) ℂ} (hN : IsNilpotent N) :
    -Nᵀ = (jGL : Matrix (Fin 2) (Fin 2) ℂ) * N *
      ((jGL⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  have ht : N 0 0 + N 1 1 = 0 := by
    rw [← Matrix.trace_fin_two]
    exact (Matrix.isNilpotent_trace_of_isNilpotent hN).eq_zero
  rw [coe_jGL, coe_jGL_inv, eta_fin_two N]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;>
    first | linear_combination ht | linear_combination -ht

/-- In dimension two, the dual $({}^t r^{-1}, -{}^t N)$ of an irreducible Weil-Deligne representation is irreducible. It is the twist of a conjugate of $(r, N)$ by $(\det r)^{-1}$. -/
theorem isIrreducible_of_dual {ρ ρ' : WeilDeligneRep K 2}
    (hr : ∀ w, (ρ'.r w : Matrix (Fin 2) (Fin 2) ℂ) =
      (((ρ.r w)⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)ᵀ)
    (hN : ρ'.N = -ρ.Nᵀ) (hρ : ρ.IsIrreducible) : ρ'.IsIrreducible :=
  isIrreducible_of_conj_smul jGL (fun w => (Matrix.GeneralLinearGroup.det (ρ.r w))⁻¹)
    (fun w => by rw [hr w, transpose_inv_eq]) (by rw [hN, neg_transpose_eq ρ.isNilpotent]) hρ

/-- If $\rho'$ is the dual of $\rho$, then $\rho$ is the dual of $\rho'$. -/
theorem dual_symm {m : ℕ} {ρ ρ' : WeilDeligneRep K m}
    (hr : ∀ w, (ρ'.r w : Matrix (Fin m) (Fin m) ℂ) =
      (((ρ.r w)⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)ᵀ)
    (hN : ρ'.N = -ρ.Nᵀ) :
    (∀ w, (ρ.r w : Matrix (Fin m) (Fin m) ℂ) =
      (((ρ'.r w)⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)ᵀ) ∧
      ρ.N = -ρ'.Nᵀ := by
  refine ⟨fun w => ?_, by rw [hN, transpose_neg, transpose_transpose, neg_neg]⟩
  rw [← map_inv ρ'.r w, hr w⁻¹, map_inv, inv_inv, transpose_transpose]

/-- The twist by a character respects the isomorphism of Weil-Deligne representations. -/
theorem twistWD_iso {m : ℕ} (φ : WeilGroup K →* ℂˣ)
    (hφ : IsOpen (φ.ker : Set (WeilGroup K))) {ρ ρ' : WeilDeligneRep K m} (h : ρ.Iso ρ') :
    (twistWD φ hφ ρ).Iso (twistWD φ hφ ρ') := by
  obtain ⟨g, hr, hN⟩ := h
  refine ⟨g, fun w => Units.ext ?_, hN⟩
  change (twistRep φ ρ'.r w : Matrix (Fin m) (Fin m) ℂ) =
    (g : Matrix (Fin m) (Fin m) ℂ) * (twistRep φ ρ.r w : Matrix (Fin m) (Fin m) ℂ) *
      ((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)
  rw [coe_twistRep, coe_twistRep, hr w, Units.val_mul, Units.val_mul, Matrix.mul_smul,
    Matrix.smul_mul]

variable (η : WeilGroup K →* ℂˣ) (hη : IsOpen (η.ker : Set (WeilGroup K)))

/-- If $\eta^2 = 1$, then twisting twice by $\eta$ gives back an isomorphic representation. -/
theorem twistWD_twistWD_iso (hη2 : ∀ w, η w * η w = 1) {m : ℕ} (ρ : WeilDeligneRep K m) :
    (twistWD η hη (twistWD η hη ρ)).Iso ρ := by
  refine ⟨1, fun w => Units.ext ?_, by simp [twistWD]⟩
  change (ρ.r w : Matrix (Fin m) (Fin m) ℂ) =
    ((1 : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) *
      (twistRep η (twistRep η ρ.r) w : Matrix (Fin m) (Fin m) ℂ) *
      ((1⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)
  rw [coe_twistRep, coe_twistRep, smul_smul, ← Units.val_mul, hη2]
  simp

open scoped Classical in
/-- The twist by $\eta$ on the irreducible representations of dimension two. The other representations are not changed. -/
noncomputable def twistIrrRep {m : ℕ} (ρ : WeilDeligneRep K m) : WeilDeligneRep K m :=
  if m = 2 ∧ ρ.IsIrreducible then twistWD η hη ρ else ρ

/-- `twistIrrRep` on an irreducible representation of dimension two is the twist by $\eta$. -/
theorem twistIrrRep_pos {m : ℕ} {ρ : WeilDeligneRep K m} (hc : m = 2 ∧ ρ.IsIrreducible) :
    twistIrrRep η hη ρ = twistWD η hη ρ :=
  ite_eq_left hc

/-- `twistIrrRep` does not change the other representations. -/
theorem twistIrrRep_neg {m : ℕ} {ρ : WeilDeligneRep K m} (hc : ¬ (m = 2 ∧ ρ.IsIrreducible)) :
    twistIrrRep η hη ρ = ρ :=
  ite_eq_right hc

/-- `twistIrrRep` respects the isomorphism of Weil-Deligne representations. -/
theorem twistIrrRep_iso {m : ℕ} {ρ ρ' : WeilDeligneRep K m} (h : ρ.Iso ρ') :
    (twistIrrRep η hη ρ).Iso (twistIrrRep η hη ρ') := by
  have hi : ρ.IsIrreducible ↔ ρ'.IsIrreducible :=
    ⟨isIrreducible_of_iso h,
      isIrreducible_of_iso ((WeilDeligneRep.setoid (K := K) (m := m)).iseqv.symm h)⟩
  by_cases hc : m = 2 ∧ ρ.IsIrreducible
  · rw [twistIrrRep_pos η hη hc, twistIrrRep_pos η hη ⟨hc.1, hi.1 hc.2⟩]
    exact twistWD_iso η hη h
  · rw [twistIrrRep_neg η hη hc, twistIrrRep_neg η hη (fun h' => hc ⟨h'.1, hi.2 h'.2⟩)]
    exact h

/-- The map that `twistIrrRep` gives on the isomorphism classes. -/
noncomputable def twistIrr {m : ℕ} : WDIso K m → WDIso K m :=
  Quotient.map (twistIrrRep η hη) fun _ _ h => twistIrrRep_iso η hη h

/-- `twistIrr` on the class of a representation. -/
theorem twistIrr_mk {m : ℕ} (ρ : WeilDeligneRep K m) :
    twistIrr η hη (WDIso.mk ρ) = WDIso.mk (twistIrrRep η hη ρ) := rfl

/-- If $\eta^2 = 1$, then `twistIrr` is an involution. -/
theorem twistIrr_involutive (hη2 : ∀ w, η w * η w = 1) {m : ℕ} :
    Function.Involutive (twistIrr (m := m) η hη) := by
  intro x
  obtain ⟨ρ, rfl⟩ := Quotient.exists_rep x
  apply Quotient.sound
  by_cases hc : m = 2 ∧ ρ.IsIrreducible
  · have hc' : m = 2 ∧ (twistWD η hη ρ).IsIrreducible :=
      ⟨hc.1, isIrreducible_twistWD η hη hc.2⟩
    change (twistIrrRep η hη (twistIrrRep η hη ρ)).Iso ρ
    rw [twistIrrRep_pos η hη hc, twistIrrRep_pos η hη hc']
    exact twistWD_twistWD_iso η hη hη2 ρ
  · change (twistIrrRep η hη (twistIrrRep η hη ρ)).Iso ρ
    rw [twistIrrRep_neg η hη hc, twistIrrRep_neg η hη hc]
    exact (WeilDeligneRep.setoid (K := K) (m := m)).iseqv.refl ρ

/-- `twistIrr` is the identity in each dimension $m \neq 2$. -/
theorem twistIrr_of_ne {m : ℕ} (hm : m ≠ 2) (x : WDIso K m) : twistIrr η hη x = x := by
  obtain ⟨ρ, rfl⟩ := Quotient.exists_rep x
  change WDIso.mk (twistIrrRep η hη ρ) = WDIso.mk ρ
  rw [twistIrrRep_neg η hη (fun h => hm h.1)]

/-- If $\eta^2 = 1$, then `twistIrrRep` does not change the determinant, since $\det(\eta r) = \eta^2 \det r$ in dimension two. -/
theorem det_twistIrrRep (hη2 : ∀ w, η w * η w = 1) {m : ℕ} (ρ : WeilDeligneRep K m) :
    (twistIrrRep η hη ρ).det = ρ.det := by
  by_cases hc : m = 2 ∧ ρ.IsIrreducible
  · obtain ⟨rfl, hc⟩ := hc
    rw [twistIrrRep_pos η hη ⟨rfl, hc⟩]
    refine MonoidHom.ext fun w => Units.ext ?_
    change (twistRep η ρ.r w : Matrix (Fin 2) (Fin 2) ℂ).det =
      (ρ.r w : Matrix (Fin 2) (Fin 2) ℂ).det
    rw [coe_twistRep, Matrix.det_smul, Fintype.card_fin, sq, ← Units.val_mul, hη2, Units.val_one,
      one_mul]
  · rw [twistIrrRep_neg η hη hc]

/-- `twistIrrRep` does not change the L-factor: both L-factors are $1$ on the irreducible representations of dimension two. -/
theorem lFactor_twistIrrRep {m : ℕ} (ρ : WeilDeligneRep K m) :
    (twistIrrRep η hη ρ).lFactor = ρ.lFactor := by
  by_cases hc : m = 2 ∧ ρ.IsIrreducible
  · obtain ⟨rfl, hc⟩ := hc
    rw [twistIrrRep_pos η hη ⟨rfl, hc⟩, lFactor_eq_one_of_isIrreducible hc,
      lFactor_eq_one_of_isIrreducible (isIrreducible_twistWD η hη hc)]
  · rw [twistIrrRep_neg η hη hc]

/-- `twistIrrRep` commutes with the twists by characters. A twist of $\rho$ is irreducible exactly when $\rho$ is. -/
theorem twistIrrRep_twist {m : ℕ} {ρ ρ' : WeilDeligneRep K m} {φ : WeilGroup K →* ℂˣ}
    (hr : ∀ w, (ρ'.r w : Matrix (Fin m) (Fin m) ℂ) =
      (φ w : ℂ) • (ρ.r w : Matrix (Fin m) (Fin m) ℂ))
    (hN : ρ'.N = ρ.N) :
    (∀ w, ((twistIrrRep η hη ρ').r w : Matrix (Fin m) (Fin m) ℂ) =
      (φ w : ℂ) • ((twistIrrRep η hη ρ).r w : Matrix (Fin m) (Fin m) ℂ)) ∧
      (twistIrrRep η hη ρ').N = (twistIrrRep η hη ρ).N := by
  have hi : ρ.IsIrreducible ↔ ρ'.IsIrreducible :=
    ⟨isIrreducible_of_smul (fun w => φ w) hr hN,
      isIrreducible_of_smul (fun w => (φ w)⁻¹) (fun w => by
        rw [hr w, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]) hN.symm⟩
  by_cases hc : m = 2 ∧ ρ.IsIrreducible
  · rw [twistIrrRep_pos η hη hc, twistIrrRep_pos η hη ⟨hc.1, hi.1 hc.2⟩]
    refine ⟨fun w => ?_, hN⟩
    change (twistRep η ρ'.r w : Matrix (Fin m) (Fin m) ℂ) =
      (φ w : ℂ) • (twistRep η ρ.r w : Matrix (Fin m) (Fin m) ℂ)
    rw [coe_twistRep, coe_twistRep, hr w, smul_comm]
  · rw [twistIrrRep_neg η hη hc, twistIrrRep_neg η hη (fun h' => hc ⟨h'.1, hi.2 h'.2⟩)]
    exact ⟨hr, hN⟩

/-- If $\eta^2 = 1$, then `twistIrrRep` commutes with the dual. In dimension two the dual of $\rho$ is irreducible exactly when $\rho$ is, and the dual of $\eta r$ is $\eta^{-1} \, {}^t r^{-1} = \eta \, {}^t r^{-1}$. -/
theorem twistIrrRep_dual (hη2 : ∀ w, η w * η w = 1) {m : ℕ} {ρ ρ' : WeilDeligneRep K m}
    (hr : ∀ w, (ρ'.r w : Matrix (Fin m) (Fin m) ℂ) =
      (((ρ.r w)⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)ᵀ)
    (hN : ρ'.N = -ρ.Nᵀ) :
    (∀ w, ((twistIrrRep η hη ρ').r w : Matrix (Fin m) (Fin m) ℂ) =
      ((((twistIrrRep η hη ρ).r w)⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)ᵀ) ∧
      (twistIrrRep η hη ρ').N = -(twistIrrRep η hη ρ).Nᵀ := by
  by_cases hm : m = 2
  · subst hm
    have hi : ρ.IsIrreducible ↔ ρ'.IsIrreducible :=
      ⟨isIrreducible_of_dual hr hN,
        isIrreducible_of_dual (dual_symm hr hN).1 (dual_symm hr hN).2⟩
    by_cases hc : ρ.IsIrreducible
    · rw [twistIrrRep_pos η hη ⟨rfl, hc⟩, twistIrrRep_pos η hη ⟨rfl, hi.1 hc⟩]
      refine ⟨fun w => ?_, hN⟩
      change (twistRep η ρ'.r w : Matrix (Fin 2) (Fin 2) ℂ) =
        (((twistRep η ρ.r w)⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)ᵀ
      rw [← map_inv (twistRep η ρ.r) w, coe_twistRep, coe_twistRep, hr w, map_inv η w,
        map_inv ρ.r w, inv_eq_of_mul_eq_one_right (hη2 w), Matrix.transpose_smul]
    · rw [twistIrrRep_neg η hη (fun h => hc h.2),
        twistIrrRep_neg η hη (fun h => hc (hi.2 h.2))]
      exact ⟨hr, hN⟩
  · rw [twistIrrRep_neg η hη (fun h => hm h.1), twistIrrRep_neg η hη (fun h => hm h.1)]
    exact ⟨hr, hN⟩

variable (hη2 : ∀ w, η w * η w = 1)

/-- The map that `twistIrrRep` gives on the isomorphism classes. -/
noncomputable def twistIrrPerm (m : ℕ) : Equiv.Perm (WDIso K m) :=
  Function.Involutive.toPerm _ (twistIrr_involutive η hη hη2 (m := m))

variable (K) in
/-- The second family: $\mathrm{rec}'_m = \mathrm{twistIrr} \circ \mathrm{rec}_m$. It is $\mathrm{rec}_m$ for $m \neq 2$, and for $m = 2$ it twists by $\eta$ the irreducible images, which are the images of the supercuspidal representations. -/
noncomputable def twistFamily (rec : ∀ m ≤ 2, IrrSmooth (GL (Fin m) K) ≃ WDIso K m) :
    ∀ m ≤ 2, IrrSmooth (GL (Fin m) K) ≃ WDIso K m :=
  fun m h => (rec m h).trans (twistIrrPerm η hη hη2 m)

/-- The value of `twistFamily`. -/
theorem twistFamily_apply (rec : ∀ m ≤ 2, IrrSmooth (GL (Fin m) K) ≃ WDIso K m) (m : ℕ)
    (h : m ≤ 2) (x : IrrSmooth (GL (Fin m) K)) :
    twistFamily K η hη hη2 rec m h x = twistIrr η hη (rec m h x) := rfl

/-- **F3.** If $(\mathrm{rec}_0, \mathrm{rec}_1, \mathrm{rec}_2)$ has the conditions of `IsLanglandsFamily` and $\eta$ is a smooth character with $\eta^2 = 1$, then `twistFamily` has them too. -/
theorem isLanglandsFamily_twistFamily {art : Kˣ ≃ₜ* WeilGroup.Ab K}
    {rec : ∀ m ≤ 2, IrrSmooth (GL (Fin m) K) ≃ WDIso K m}
    (hrec : IsLanglandsFamily K art 2 rec) :
    IsLanglandsFamily K art 2 (twistFamily K η hη hη2 rec) where
  gl1 h1 χ hχ ρ hρ := hrec.gl1 h1 χ hχ ρ (hρ.trans (twistIrr_of_ne η hη (by norm_num) _))
  map m h :=
    { central := fun π ω hω ρ' hρ' => by
        obtain ⟨ρ, hρ⟩ := Quotient.exists_rep (rec m h (IrrSmooth.mk π))
        rw [twistFamily_apply, ← hρ] at hρ'
        have hiso : ρ'.Iso (twistIrrRep η hη ρ) := Quotient.exact hρ'
        rw [← WeilDeligneRep.det_eq_of_iso hiso, det_twistIrrRep η hη hη2]
        exact (hrec.map m h).central π ω hω ρ hρ
      twist := fun x y χ hχ hxy φ hφ => by
        obtain ⟨ρ, ρ', hρ, hρ', hr, hN⟩ := (hrec.map m h).twist x y χ hχ hxy φ hφ
        refine ⟨twistIrrRep η hη ρ, twistIrrRep η hη ρ', ?_, ?_,
          twistIrrRep_twist η hη hr hN⟩
        · rw [twistFamily_apply, ← hρ]; rfl
        · rw [twistFamily_apply, ← hρ']; rfl
      dual := fun x y hxy => by
        obtain ⟨ρ, ρ', hρ, hρ', hr, hN⟩ := (hrec.map m h).dual x y hxy
        refine ⟨twistIrrRep η hη ρ, twistIrrRep η hη ρ', ?_, ?_,
          twistIrrRep_dual η hη hη2 hr hN⟩
        · rw [twistFamily_apply, ← hρ]; rfl
        · rw [twistFamily_apply, ← hρ']; rfl
      lFactor := fun π ρ' hρ' => by
        obtain ⟨ρ, hρ⟩ := Quotient.exists_rep (rec m h (IrrSmooth.mk π))
        rw [twistFamily_apply, ← hρ] at hρ'
        have hiso : ρ'.Iso (twistIrrRep η hη ρ) := Quotient.exact hρ'
        rw [← lFactor_eq_of_iso hiso, lFactor_twistIrrRep η hη]
        exact (hrec.map m h).lFactor π ρ hρ }

/-- If some irreducible $\rho$ of dimension two is not isomorphic to its twist by $\eta$, then `twistFamily` is different from $\mathrm{rec}$ in dimension two. -/
theorem twistFamily_ne (rec : ∀ m ≤ 2, IrrSmooth (GL (Fin m) K) ≃ WDIso K m)
    {ρ : WeilDeligneRep K 2} (hρ : ρ.IsIrreducible) (hne : ¬ (twistWD η hη ρ).Iso ρ) :
    twistFamily K η hη hη2 rec 2 le_rfl ≠ rec 2 le_rfl := by
  intro he
  obtain ⟨π, hπ⟩ := (rec 2 le_rfl).surjective (WDIso.mk ρ)
  have h2 : twistFamily K η hη hη2 rec 2 le_rfl π = rec 2 le_rfl π := by rw [he]
  rw [twistFamily_apply, hπ, twistIrr_mk] at h2
  have hiso : (twistIrrRep η hη ρ).Iso ρ := Quotient.exact h2
  rw [twistIrrRep_pos η hη ⟨rfl, hρ⟩] at hiso
  exact hne hiso

include hη2 in
/-- **F3.** The conditions of `IsLanglandsFamily` for $n = 2$ do not determine $\mathrm{rec}_2$, as soon as one irreducible $\rho$ of dimension two is not isomorphic to its twist by a smooth character $\eta$ with $\eta^2 = 1$. -/
theorem exists_ne_isLanglandsFamily {art : Kˣ ≃ₜ* WeilGroup.Ab K}
    {rec : ∀ m ≤ 2, IrrSmooth (GL (Fin m) K) ≃ WDIso K m}
    (hrec : IsLanglandsFamily K art 2 rec) {ρ : WeilDeligneRep K 2} (hρ : ρ.IsIrreducible)
    (hne : ¬ (twistWD η hη ρ).Iso ρ) :
    ∃ rec' : ∀ m ≤ 2, IrrSmooth (GL (Fin m) K) ≃ WDIso K m,
      IsLanglandsFamily K art 2 rec' ∧ rec' 2 le_rfl ≠ rec 2 le_rfl :=
  ⟨_, isLanglandsFamily_twistFamily η hη hη2 hrec, twistFamily_ne η hη hη2 rec hρ hne⟩

end Langlands.Fidelity
