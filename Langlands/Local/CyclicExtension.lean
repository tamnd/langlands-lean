/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Extending a representation across a cyclic quotient

Let $N$ be a normal subgroup of a group $G$ and $y \in G$ an element such that $G = \langle y \rangle N$ and $y^k \in N$ only for $d \mid k$. Let $\tau$ be a finite-dimensional irreducible representation of $N$, and $Y$ an invertible operator with $Y \tau(n) = \tau(y n y^{-1}) Y$. This file proves that $\tau$ extends to a representation $\Lambda$ of $G$ with $\Lambda(y)$ a multiple of $Y$. This is the step from $J^1$ to $J = E^\times J^1$ for the simple types of even level [BH, 15.6, 19.3].

## Main results

* `Langlands.CyclicExt.eq_smul_one_of_commute`: the Schur lemma for a finite-dimensional irreducible representation of any group.
* `Langlands.CyclicExt.exists_extend`: the extension $\Lambda$ of $\tau$ to $G$.
* `Langlands.CyclicExt.isIrreducible_of_restrict`: a representation whose restriction to a subgroup is irreducible is irreducible.

## Proof notes

The operator $\tau(y^d)^{-1} Y^d$ commutes with $\tau$, so it is a scalar $c \neq 0$ by the Schur lemma. Replacing $Y$ by $r^{-1} Y$ with $r^d = c$ gives $Y^d = \tau(y^d)$. Then $\Lambda(y^i n) = Y^i \tau(n)$ is well defined, because $y^i n = y^j n'$ with $i \le j$ forces $j = i + d k$ and $Y^{dk} = \tau(y^{dk})$.

## References

* [C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*][BH], 15.6 and 19.3.
-/

namespace Langlands.CyclicExt

variable {M : Type*} [Group M] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **The Schur lemma.** An operator that commutes with a finite-dimensional irreducible representation is a scalar. -/
theorem eq_smul_one_of_commute [FiniteDimensional ℂ V] (τ : Representation ℂ M V)
    [τ.IsIrreducible] (T : Module.End ℂ V) (hT : ∀ m, T * τ m = τ m * T) :
    ∃ c : ℂ, T = c • 1 := by
  have hV : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact (bot_ne_top : (⊥ : Subrepresentation τ) ≠ ⊤)
      (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  refine ⟨c, ?_⟩
  let E : Subrepresentation τ := ⟨LinearMap.ker (T - c • 1), fun m v hv => by
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, sub_eq_zero] at hv ⊢
    rw [← mul_apply_eq_comp, hT m, mul_apply_eq_comp, hv, map_smul]⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top E with h | h
  · exfalso
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have hvE : v ∈ E.toSubmodule := by
      simp only [E, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply_eq_self, sub_eq_zero]
      exact hv.apply_eq_smul
    rw [h] at hvE
    exact hv.2 ((Submodule.mem_bot ℂ).1 hvE)
  · refine LinearMap.ext fun v => ?_
    have hv : v ∈ E.toSubmodule := by
      rw [h]
      exact Submodule.mem_top
    simpa [E, sub_eq_zero] using hv

/-- A representation whose restriction along a homomorphism is irreducible is irreducible. -/
theorem isIrreducible_of_restrict {G : Type*} [Group G] (Λ : Representation ℂ G V)
    (f : M →* G) [Representation.IsIrreducible (Λ.comp f)] : Λ.IsIrreducible := by
  have key : ∀ U : Subrepresentation Λ, U.toSubmodule = ⊥ ∨ U.toSubmodule = ⊤ := fun U =>
    (IsSimpleOrder.eq_bot_or_eq_top (⟨U.toSubmodule, fun m _ hv =>
      U.apply_mem_toSubmodule (f m) hv⟩ : Subrepresentation (Λ.comp f))).imp
      (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)
  have hbt : (⊥ : Submodule ℂ V) ≠ ⊤ := fun h =>
    (bot_ne_top : (⊥ : Subrepresentation (Λ.comp f)) ≠ ⊤) (Subrepresentation.toSubmodule_injective h)
  have : Nontrivial (Subrepresentation Λ) := ⟨⊥, ⊤, fun h => hbt (congrArg Subrepresentation.toSubmodule h)⟩
  exact ⟨fun U => (key U).imp (fun h => Subrepresentation.toSubmodule_injective h)
    (fun h => Subrepresentation.toSubmodule_injective h)⟩

variable {G : Type*} [Group G] {N : Subgroup G} [hN : N.Normal]

/-- The conjugate $y n y^{-1}$ as an element of $N$. -/
def conjN (y : G) (n : N) : N := ⟨y * n * y⁻¹, hN.conj_mem n n.2 y⟩

/-- The value of `conjN`. -/
@[simp]
theorem coe_conjN (y : G) (n : N) : (conjN y n : G) = y * n * y⁻¹ := rfl

/-- If $Y \tau(n) = \tau(y n y^{-1}) Y$, then $Y^k \tau(n) = \tau(y^k n y^{-k}) Y^k$. -/
theorem pow_mul_conj (τ : Representation ℂ N V) (y : G) (Y : Module.End ℂ V)
    (hY : ∀ n : N, Y * τ n = τ (conjN y n) * Y) (k : ℕ) (n : N) :
    Y ^ k * τ n = τ (conjN (y ^ k) n) * Y ^ k := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero, one_mul, mul_one]
    congr 1
    ext
    simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, hY, ← mul_assoc, ih, mul_assoc]
    congr 2
    ext
    simp [pow_succ, mul_assoc]

/-- **Extension across a cyclic quotient.** Let $G = \langle y \rangle N$ with $y^k \in N$ only for $d \mid k$, let $\tau$ be a finite-dimensional irreducible representation of $N$, and let $Y$ be invertible with $Y \tau(n) = \tau(y n y^{-1}) Y$. Then $\tau$ extends to a representation $\Lambda$ of $G$ with $\Lambda(y) = r Y$ for some $r \neq 0$. -/
theorem exists_extend [FiniteDimensional ℂ V] (τ : Representation ℂ N V) [τ.IsIrreducible]
    (y : G) (d : ℕ) (hd : d ≠ 0) (hyd : y ^ d ∈ N)
    (hgen : ∀ g : G, ∃ i : ℕ, (y ^ i)⁻¹ * g ∈ N)
    (hord : ∀ k : ℕ, y ^ k ∈ N → d ∣ k)
    (Y : Module.End ℂ V) (hYu : IsUnit Y) (hY : ∀ n : N, Y * τ n = τ (conjN y n) * Y) :
    ∃ Λ : Representation ℂ G V, (∀ n : N, Λ n = τ n) ∧ ∃ r : ℂ, r ≠ 0 ∧ Λ y = r • Y := by
  classical
  have hV : Nontrivial V := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact (bot_ne_top : (⊥ : Subrepresentation τ) ≠ ⊤)
      (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  let yd : N := ⟨y ^ d, hyd⟩
  -- the operator `τ(y^d)⁻¹ Y^d` is a scalar
  obtain ⟨c, hc⟩ := eq_smul_one_of_commute τ (τ yd⁻¹ * Y ^ d) fun n => by
    have e : yd⁻¹ * conjN (y ^ d) n = n * yd⁻¹ := by
      ext
      simp [yd, mul_assoc]
    calc τ yd⁻¹ * Y ^ d * τ n = τ yd⁻¹ * τ (conjN (y ^ d) n) * Y ^ d := by
          rw [mul_assoc, pow_mul_conj τ y Y hY, ← mul_assoc]
      _ = τ n * (τ yd⁻¹ * Y ^ d) := by rw [← map_mul, e, map_mul, mul_assoc]
  have hYd : Y ^ d = c • τ yd := by
    have : τ yd * (τ yd⁻¹ * Y ^ d) = Y ^ d := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    rw [← this, hc, mul_smul_comm, mul_one]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hYd
    exact (hYu.pow d).ne_zero hYd
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hd)
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hc0 (by rw [← hr, zero_pow hd])
  set Y' : Module.End ℂ V := r⁻¹ • Y with hY'
  have hY'c : ∀ n : N, Y' * τ n = τ (conjN y n) * Y' := fun n => by
    rw [hY', smul_mul_assoc, hY, mul_smul_comm]
  have hY'd : Y' ^ d = τ yd := by
    rw [hY', smul_pow, hYd, smul_smul, inv_pow, hr, inv_mul_cancel₀ hc0, one_smul]
  have hY'dk : ∀ k : ℕ, Y' ^ (d * k) = τ ⟨y ^ (d * k), by
      rw [pow_mul]; exact N.pow_mem hyd k⟩ := fun k => by
    rw [pow_mul, hY'd, ← map_pow]
    congr 1
    ext
    simp [yd, pow_mul]
  -- well-definedness
  have key0 : ∀ (i j : ℕ) (n n' : N), i ≤ j → y ^ i * n = y ^ j * n' →
      Y' ^ i * τ n = Y' ^ j * τ n' := by
    intro i j n n' hij he
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hij
    have hl : y ^ l ∈ N := by
      have : y ^ l = n * n'⁻¹ := by
        rw [pow_add, mul_assoc] at he
        have := mul_left_cancel he
        rw [this]
        simp [mul_assoc]
      rw [this]
      exact N.mul_mem n.2 (N.inv_mem n'.2)
    obtain ⟨k, rfl⟩ := hord l hl
    rw [pow_add, mul_assoc, hY'dk, ← map_mul]
    congr 2
    ext
    simp only [Subgroup.coe_mul]
    rw [pow_add, mul_assoc] at he
    exact mul_left_cancel he
  have key : ∀ (i j : ℕ) (n n' : N), y ^ i * n = y ^ j * n' → Y' ^ i * τ n = Y' ^ j * τ n' := by
    intro i j n n' he
    rcases le_total i j with hij | hij
    · exact key0 i j n n' hij he
    · exact (key0 j i n' n hij he.symm).symm
  -- the extension
  let idx : G → ℕ := fun g => (hgen g).choose
  let nn : G → N := fun g => ⟨(y ^ idx g)⁻¹ * g, (hgen g).choose_spec⟩
  have hnn : ∀ g, g = y ^ idx g * nn g := fun g => by simp [nn]
  let Λf : G → Module.End ℂ V := fun g => Y' ^ idx g * τ (nn g)
  have hΛf : ∀ (g : G) (i : ℕ) (n : N), g = y ^ i * n → Λf g = Y' ^ i * τ n := fun g i n he =>
    key _ _ _ _ ((hnn g).symm.trans he)
  let Λ : Representation ℂ G V :=
    { toFun := Λf
      map_one' := by
        rw [hΛf 1 0 1 (by simp), pow_zero, map_one, one_mul]
      map_mul' := fun g g' => by
        let m : N := ⟨(y ^ idx g')⁻¹ * nn g * y ^ idx g' * nn g',
          N.mul_mem (by simpa using hN.conj_mem _ (nn g).2 (y ^ idx g')⁻¹) (nn g').2⟩
        have he : g * g' = y ^ (idx g + idx g') * m := by
          conv_lhs => rw [hnn g, hnn g']
          simp only [m, pow_add]
          group
        rw [hΛf _ _ _ he, pow_add]
        change _ = (Y' ^ idx g * τ (nn g)) * (Y' ^ idx g' * τ (nn g'))
        have hm : m = conjN (y ^ idx g')⁻¹ (nn g) * nn g' := by
          ext
          simp [m, mul_assoc]
        have hc' := pow_mul_conj τ y Y' hY'c (idx g') (conjN (y ^ idx g')⁻¹ (nn g))
        have hcc : conjN (y ^ idx g') (conjN (y ^ idx g')⁻¹ (nn g)) = nn g := by
          ext
          simp [mul_assoc]
        rw [hcc] at hc'
        rw [hm, map_mul, mul_assoc, ← mul_assoc (Y' ^ idx g'), hc', mul_assoc, mul_assoc] }
  refine ⟨Λ, fun n => ?_, r⁻¹, inv_ne_zero hr0, ?_⟩
  · change Λf n = τ n
    rw [hΛf n 0 n (by simp), pow_zero, one_mul]
  · change Λf y = Y'
    rw [hΛf y 1 1 (by simp), pow_one, map_one, mul_one]

end Langlands.CyclicExt
