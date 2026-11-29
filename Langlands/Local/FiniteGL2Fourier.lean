/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Fourier analysis on a quadratic extension of a finite field

Let $k$ be a finite field with $q$ elements, let $l$ be a quadratic extension of $k$ and let $\sigma$ be the Frobenius automorphism $x \mapsto x^q$ of $l$ over $k$. Write $N$ and $\mathrm{tr}$ for the norm and the trace of $l$ over $k$. Fix a nontrivial additive character $\psi$ of $k$.

This file collects the facts about $l$ that are used to build the cuspidal representations of $\mathrm{GL}_2(k)$ in `Langlands.Local.FiniteGL2Cuspidal`.

* The automorphism $\sigma$ is an involution, $N(x) = x \sigma(x)$ and $\mathrm{tr}(x) = x + \sigma(x)$.
* The sum $\sum_{y \in l} \psi(c N(y))$ equals $-q$ for every $c \ne 0$. The proof is as follows. The sum does not depend on $c \ne 0$, since the norm is surjective and the substitution $y \mapsto y_0 y$ multiplies the norm by $N(y_0)$. Summing over all $c \in k$ gives $q$, because only $y = 0$ contributes. Hence $q^2 + (q - 1) S = q$ and $S = -q$.
* Completing the square gives the Gaussian sums $\sum_y \psi(c N(y) + \mathrm{tr}(y a)) = -q \psi(-N(a)/c)$.
* The Fourier transform $\mathcal{F}\Phi(x) = -q^{-1} \sum_y \psi(\mathrm{tr}(x \sigma(y))) \Phi(y)$ satisfies the inversion formula $\mathcal{F}\mathcal{F}\Phi(x) = \Phi(-x)$, by orthogonality of the character $\psi \circ \mathrm{tr}$.

## Main definitions

* `Langlands.FiniteGL2.frob`: the Frobenius automorphism of `l` over `k`.
* `Langlands.FiniteGL2.psiL`: the additive character `ψ ∘ tr` of `l`.
* `Langlands.FiniteGL2.fourier`: the Fourier transform on functions `l → ℂ`.

## Main results

* `Langlands.FiniteGL2.sum_psi_norm`: the Gauss sum of the norm form is `-q`.
* `Langlands.FiniteGL2.sum_psi_gauss`: the Fourier transform of a Gaussian.
* `Langlands.FiniteGL2.fourier_fourier`: Fourier inversion on `l`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Langlands.FiniteGL2

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {l : Type*} [Field l] [Fintype l] [DecidableEq l] [Algebra k l]
  [hl : Fact (Module.finrank k l = 2)]

variable (k l) in
/-- The nontrivial automorphism. -/
noncomputable def frob : l ≃ₐ[k] l := FiniteField.frobeniusAlgEquivOfAlgebraic k l

omit hl in
/-- The Frobenius automorphism is the power map `x ↦ x ^ q`. -/
theorem frob_apply (x : l) : frob k l x = x ^ Fintype.card k := rfl

variable (k l) in
/-- The field `l` has `q ^ 2` elements. -/
theorem card_l : Fintype.card l = Fintype.card k ^ 2 := by
  rw [Module.card_eq_pow_finrank (K := k) (V := l), hl.out]

/-- The Frobenius automorphism of `l` over `k` is an involution. -/
theorem frob_frob (x : l) : frob k l (frob k l x) = x := by
  rw [frob_apply, frob_apply, ← pow_mul, ← sq, ← card_l k l, FiniteField.pow_card]

/-- The norm of `x` is `x * σ x`. -/
theorem algebraMap_norm (x : l) : algebraMap k l (Algebra.norm k x) = x * frob k l x := by
  rw [FiniteField.algebraMap_norm_eq_prod_pow, hl.out, frob_apply, Fintype.card_eq_nat_card]
  simp [Finset.prod_range_succ]

/-- The trace of `x` is `x + σ x`. -/
theorem algebraMap_trace (x : l) : algebraMap k l (Algebra.trace k l x) = x + frob k l x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hl.out, frob_apply, Fintype.card_eq_nat_card]
  simp [Finset.sum_range_succ]

/-- The trace is invariant under the Frobenius automorphism. -/
theorem trace_frob (x : l) : Algebra.trace k l (frob k l x) = Algebra.trace k l x := by
  apply (algebraMap k l).injective
  rw [algebraMap_trace, algebraMap_trace, frob_frob, add_comm]

/-- The norm is invariant under the Frobenius automorphism. -/
theorem norm_frob (x : l) : Algebra.norm k (frob k l x) = Algebra.norm k x := by
  apply (algebraMap k l).injective
  rw [algebraMap_norm, algebraMap_norm, frob_frob, mul_comm]

omit hl in
/-- The Frobenius automorphism fixes the elements of `k`. -/
theorem frob_algebraMap (a : k) : frob k l (algebraMap k l a) = algebraMap k l a :=
  (frob k l).commutes a

/-- The norm of `x` vanishes if and only if `x = 0`. -/
theorem norm_eq_zero_iff (x : l) : Algebra.norm k x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have := algebraMap_norm (k := k) x
    rw [h, map_zero, eq_comm, mul_eq_zero] at this
    rcases this with h | h
    · exact h
    · simpa using h
  · rintro rfl; simp

omit hl in
/-- The trace from `l` to `k` is surjective. -/
theorem trace_surjective : Function.Surjective (Algebra.trace k l) :=
  Algebra.trace_surjective k l

/-- The product `x * σ x` is the image of the norm of `x`. -/
theorem frob_mul_self (x : l) : x * frob k l x = algebraMap k l (Algebra.norm k x) :=
  (algebraMap_norm x).symm

/-- The norm is invariant under negation. -/
theorem norm_neg' (x : l) : Algebra.norm k (-x) = Algebra.norm k x := by
  apply (algebraMap k l).injective
  rw [algebraMap_norm, algebraMap_norm, map_neg]; ring

/-- The Frobenius automorphism sends nonzero elements to nonzero elements. -/
theorem frob_ne_zero {x : l} (hx : x ≠ 0) : frob k l x ≠ 0 := by
  simpa using hx

section Characters

variable (ψ : AddChar k ℂ)

/-- The additive character `y ↦ ψ (tr y)` of `l`. -/
noncomputable def psiL : AddChar l ℂ := ψ.compAddMonoidHom (Algebra.trace k l).toAddMonoidHom

omit hl in
/-- Evaluation of the additive character `ψ ∘ tr` of `l`. -/
theorem psiL_apply (y : l) : psiL ψ y = ψ (Algebra.trace k l y) := rfl

variable {ψ}

omit hl in
/-- If `ψ` is nontrivial, then so is `ψ ∘ tr`. -/
theorem psiL_ne_one (hψ : ψ ≠ 1) : psiL (l := l) ψ ≠ 1 := by
  obtain ⟨b, hb⟩ := AddChar.ne_one_iff.1 hψ
  obtain ⟨y, rfl⟩ := trace_surjective (k := k) (l := l) b
  exact AddChar.ne_one_iff.2 ⟨y, hb⟩

/-- Orthogonality for a nontrivial additive character of `k`. -/
theorem sum_psi_mul (hψ : ψ ≠ 1) (b : k) :
    ∑ x : k, ψ (x * b) = if b = 0 then (Fintype.card k : ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (AddChar.IsPrimitive.of_ne_one hψ)]
  split_ifs <;> simp

omit hl in
/-- Orthogonality for the additive character `ψ ∘ tr` of `l`. -/
theorem sum_psi_trace (hψ : ψ ≠ 1) (a : l) :
    ∑ y : l, ψ (Algebra.trace k l (y * a)) = if a = 0 then (Fintype.card l : ℂ) else 0 := by
  have := AddChar.sum_mulShift (ψ := psiL ψ) a (AddChar.IsPrimitive.of_ne_one (psiL_ne_one hψ))
  simp only [psiL_apply] at this
  rw [this]; split_ifs <;> simp

/-- A sum over `kˣ` is the sum over `k` minus the term at `0`. -/
theorem sum_units_eq {M : Type*} [AddCommGroup M] (f : k → M) :
    ∑ u : kˣ, f u = ∑ x, f x - f 0 := by
  classical
  rw [← Finset.sum_erase_add _ _ (mem_univ (0 : k)), add_sub_cancel_right]
  refine Finset.sum_bij (fun u _ => (u : k)) (by simp) (fun a _ b _ h => Units.ext h)
    (fun x hx => ⟨Units.mk0 x (by simpa using hx), by simp, rfl⟩) (by simp)

/-- Orthogonality for a nontrivial additive character of `k`, summed over `kˣ`. -/
theorem sum_psi_units (hψ : ψ ≠ 1) (b : k) :
    ∑ u : kˣ, ψ (u * b) = if b = 0 then (Fintype.card k : ℂ) - 1 else -1 := by
  rw [sum_units_eq (fun x => ψ (x * b)), sum_psi_mul hψ b]
  split_ifs <;> simp

/-- A finite field has at least two elements. -/
theorem one_lt_card_k : 1 < Fintype.card k := Fintype.one_lt_card

/-- The cardinality of `k` is nonzero in `ℂ`. -/
theorem card_k_ne_zero : (Fintype.card k : ℂ) ≠ 0 := by
  have := (Fintype.card_pos (α := k)).ne'
  exact_mod_cast this

/-- The number `q - 1` is nonzero in `ℂ`. -/
theorem card_k_sub_one_ne_zero : (Fintype.card k : ℂ) - 1 ≠ 0 := by
  have h := one_lt_card_k (k := k)
  intro h'
  have : (Fintype.card k : ℂ) = ((1 : ℕ) : ℂ) := by rw [Nat.cast_one]; linear_combination h'
  exact absurd (Nat.cast_injective this) h.ne'

/-- The quadratic Gauss sum of the norm form of `l` equals `-q`. -/
theorem sum_psi_norm (hψ : ψ ≠ 1) {c : k} (hc : c ≠ 0) :
    ∑ y : l, ψ (c * Algebra.norm k y) = -(Fintype.card k : ℂ) := by
  have hS : ∀ c : k, c ≠ 0 →
      ∑ y : l, ψ (c * Algebra.norm k y) = ∑ y : l, ψ (1 * Algebra.norm k y) := by
    intro c hc
    obtain ⟨y0, hy0⟩ := FiniteField.norm_surjective k l c
    have hy0' : y0 ≠ 0 := by
      rintro rfl
      exact hc (by simpa using hy0.symm)
    rw [← hy0]
    exact Fintype.sum_bijective (y0 * ·) (mulLeft_bijective₀ y0 hy0') _ _
      (fun y => by simp only [one_mul, map_mul])
  have htot : ∑ c : k, ∑ y : l, ψ (c * Algebra.norm k y) = Fintype.card k := by
    rw [Finset.sum_comm]
    simp_rw [sum_psi_mul hψ, norm_eq_zero_iff]
    simp
  rw [← Finset.sum_erase_add _ _ (mem_univ (0 : k)),
    Finset.sum_congr rfl (fun c hc => hS c (Finset.ne_of_mem_erase hc)), Finset.sum_const,
    Finset.card_erase_of_mem (mem_univ _), Finset.card_univ] at htot
  simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, card_l k l, Nat.cast_pow] at htot
  rw [hS c hc]
  have h1 : (1 : ℕ) ≤ Fintype.card k := one_lt_card_k.le
  rw [Nat.cast_sub h1, Nat.cast_one] at htot
  have hq := card_k_sub_one_ne_zero (k := k)
  apply mul_left_cancel₀ hq
  linear_combination htot

/-- Completing the square for the norm form. -/
theorem norm_add_complete {c : k} (hc : c ≠ 0) (y a : l) :
    c * Algebra.norm k (y + frob k l a * (algebraMap k l c)⁻¹) =
      c * Algebra.norm k y + Algebra.trace k l (y * a) + Algebra.norm k a / c := by
  apply (algebraMap k l).injective
  have hc' : algebraMap k l c ≠ 0 := by simpa using hc
  simp only [map_add, map_mul, map_div₀, algebraMap_norm, algebraMap_trace, frob_frob,
    map_inv₀, frob_algebraMap]
  field_simp

  ring_nf

/-- The Fourier transform of a Gaussian on `l`. -/
theorem sum_psi_gauss (hψ : ψ ≠ 1) {c : k} (hc : c ≠ 0) (a : l) :
    ∑ y : l, ψ (c * Algebra.norm k y + Algebra.trace k l (y * a)) =
      -(Fintype.card k : ℂ) * ψ (-(Algebra.norm k a / c)) := by
  set b := frob k l a * (algebraMap k l c)⁻¹
  have h : ∀ y, c * Algebra.norm k y + Algebra.trace k l (y * a) =
      c * Algebra.norm k (y + b) + -(Algebra.norm k a / c) := by
    intro y; rw [norm_add_complete hc]; ring
  simp_rw [h, AddChar.map_add_eq_mul, ← Finset.sum_mul]
  rw [Fintype.sum_equiv (Equiv.addRight b) (fun y => ψ (c * Algebra.norm k (y + b)))
    (fun y => ψ (c * Algebra.norm k y)) (fun _ => rfl), sum_psi_norm hψ hc]

variable (ψ) in
/-- The Fourier transform on functions on `l`, normalized with the Weil index `-1` of the norm form. -/
noncomputable def fourier (Φ : l → ℂ) (x : l) : ℂ :=
  -(Fintype.card k : ℂ)⁻¹ * ∑ y, ψ (Algebra.trace k l (x * frob k l y)) * Φ y

/-- The pairing `tr (x * σ y)` is symmetric in `x` and `y`. -/
theorem trace_mul_frob (x y : l) :
    Algebra.trace k l (x * frob k l y) = Algebra.trace k l (y * frob k l x) := by
  rw [← trace_frob (x * frob k l y), map_mul, frob_frob, mul_comm]

/-- Fourier inversion on `l`. -/
theorem fourier_fourier (hψ : ψ ≠ 1) (Φ : l → ℂ) (x : l) :
    fourier ψ (fourier ψ Φ) x = Φ (-x) := by
  have key : ∑ y, ψ (Algebra.trace k l (x * frob k l y)) *
      ∑ z, ψ (Algebra.trace k l (y * frob k l z)) * Φ z = (Fintype.card l : ℂ) * Φ (-x) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ z, ∑ y, ψ (Algebra.trace k l (x * frob k l y)) *
        (ψ (Algebra.trace k l (y * frob k l z)) * Φ z) =
        (if z = -x then (Fintype.card l : ℂ) else 0) * Φ z := by
      intro z
      have h2 : ∀ y, ψ (Algebra.trace k l (x * frob k l y)) *
          (ψ (Algebra.trace k l (y * frob k l z)) * Φ z) =
          ψ (Algebra.trace k l (y * frob k l (x + z))) * Φ z := by
        intro y
        rw [← mul_assoc, ← AddChar.map_add_eq_mul, trace_mul_frob, ← map_add, map_add (frob k l),
          mul_add]
      simp_rw [h2, ← Finset.sum_mul, sum_psi_trace hψ]
      congr 1
      by_cases hz : z = -x
      · subst hz; simp
      · have : frob k l (x + z) ≠ 0 := by
          rw [Ne, map_eq_zero_iff _ (frob k l).injective, add_eq_zero_iff_neg_eq, eq_comm]
          exact hz
        rw [map_add] at this
        simp [hz, this]
    simp_rw [this]
    simp
  have e : fourier ψ (fourier ψ Φ) x = (Fintype.card k : ℂ)⁻¹ ^ 2 *
      ∑ y, ψ (Algebra.trace k l (x * frob k l y)) *
        ∑ z, ψ (Algebra.trace k l (y * frob k l z)) * Φ z := by
    simp only [fourier, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [e, key, card_l k l, Nat.cast_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ card_k_ne_zero,
    one_pow, one_mul]

end Characters

end Langlands.FiniteGL2
