/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Quadratic Gauss sums over a finite field

Let $F$ be a finite field of odd characteristic with $q$ elements, let $\psi$ be a nontrivial additive character of $F$ with values in $\mathbb{C}$, and let $\operatorname{sgn}$ be the quadratic character of $F$. The Weil index of the quadratic form $a x^2$ on $F$ is $q^{-1/2} \sum_x \psi(a x^2)$. This file computes the sum: it is $\operatorname{sgn}(a)$ times the Gauss sum $g(\operatorname{sgn}, \psi)$, and its square for $a = 1$ is $\operatorname{sgn}(-1) q$. So the Weil index of $a x^2$ is $\operatorname{sgn}(a)$ times the one of $x^2$, and the square of the latter is $\operatorname{sgn}(-1)$. It is a fourth root of unity, and a square root of unity when $q \equiv 1 \pmod 4$.

These are the facts about Weil indices over the residue field that Fintzen and Kaletha (arXiv:2611.31396, Section 1.4 and Section 2.5) use. They are classical. The file is the part P5 of the record `claims/arXiv-2611-31396.yaml` in tamnd/langlands.

## Main definitions

* `Langlands.quadraticCharC`: the quadratic character of $F$ with values in $\mathbb{C}$.

## Main results

* `Langlands.sum_addChar_mul_sq`: $\sum_x \psi(a x^2) = \operatorname{sgn}(a) \, g(\operatorname{sgn}, \psi)$ for $a \ne 0$.
* `Langlands.sum_addChar_mul_sq_eq`: $\sum_x \psi(a x^2) = \operatorname{sgn}(a) \sum_x \psi(x^2)$ for $a \ne 0$.
* `Langlands.sum_addChar_sq_sq`: $\left(\sum_x \psi(x^2)\right)^2 = \operatorname{sgn}(-1) \, q$.

## Proof notes

The number of $x$ with $x^2 = y$ is $1 + \operatorname{sgn}(y)$ (`quadraticChar_card_sqrts`). So $\sum_x \psi(a x^2) = \sum_y \psi(a y) + \sum_y \operatorname{sgn}(y) \psi(a y)$. The first sum is $0$ because $y \mapsto \psi(a y)$ is a nontrivial character. The second sum is $\operatorname{sgn}(a)^{-1} g(\operatorname{sgn}, \psi) = \operatorname{sgn}(a) g(\operatorname{sgn}, \psi)$ (`gaussSum_mulShift_eq`). The square of the Gauss sum is in mathlib (`gaussSum_sq`).

## Still open

* The Weil index of a quadratic form of higher dimension, and the reduction map from the Witt group of a local field to the one of its residue field.

## References

* J. Fintzen, T. Kaletha, arXiv:2611.31396, Section 1.4.
* [Ireland and Rosen, *A classical introduction to modern number theory*][IR], Chapter 6.
-/

open Finset

namespace Langlands

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The quadratic character of `F` with values in `ℂ`. -/
noncomputable abbrev quadraticCharC (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

/-- The quadratic Gauss sum: `∑ x, ψ (a * x ^ 2) = sgn(a) g(sgn, ψ)` for `a ≠ 0`. -/
theorem sum_addChar_mul_sq (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a : F}
    (ha : a ≠ 0) :
    ∑ x, ψ (a * x ^ 2) = quadraticChar F a * gaussSum (quadraticCharC F) ψ := by
  have hprim := AddChar.IsPrimitive.of_ne_one hψ
  -- sum over the fibres of `x ↦ x ^ 2`
  have h1 : ∑ x, ψ (a * x ^ 2) = ∑ y, ((quadraticChar F y : ℂ) + 1) * ψ (a * y) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun x : F => x ^ 2)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => ψ (a * y)) (fun x hx => by
      rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const, nsmul_eq_mul]
    congr 1
    have := quadraticChar_card_sqrts hF y
    have hc : ((Finset.univ.filter fun x : F => x ^ 2 = y).card : ℤ) =
        quadraticChar F y + 1 := by
      rw [← this, Set.toFinset_ofPred]
    exact_mod_cast hc
  have h2 : ∑ y, ψ (a * y) = 0 := by
    have := AddChar.sum_mulShift a hprim
    simp only [ha, ite_false] at this
    simpa [mul_comm] using this
  have h3 : ∑ y, (quadraticChar F y : ℂ) * ψ (a * y) =
      quadraticChar F a * gaussSum (quadraticCharC F) ψ := by
    have := gaussSum_mulShift_eq (quadraticCharC F) ψ (Units.mk0 a ha)
    rw [(quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ) |>.inv] at this
    simpa [gaussSum, AddChar.mulShift_apply] using this
  rw [h1]
  simp_rw [add_mul, one_mul]
  rw [Finset.sum_add_distrib, h2, add_zero, h3]

/-- The quadratic Gauss sum of `a x ^ 2` is `sgn(a)` times the one of `x ^ 2`. -/
theorem sum_addChar_mul_sq_eq (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a : F}
    (ha : a ≠ 0) :
    ∑ x, ψ (a * x ^ 2) = quadraticChar F a * ∑ x, ψ (x ^ 2) := by
  have h := sum_addChar_mul_sq hF hψ (one_ne_zero (α := F))
  simp only [one_mul, map_one, Int.cast_one] at h
  rw [sum_addChar_mul_sq hF hψ ha, h]

/-- The square of the quadratic Gauss sum `∑ x, ψ (x ^ 2)` is `sgn(-1) q`. -/
theorem sum_addChar_sq_sq (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    (∑ x, ψ (x ^ 2)) ^ 2 = quadraticChar F (-1) * Fintype.card F := by
  have h := sum_addChar_mul_sq hF hψ (one_ne_zero (α := F))
  simp only [one_mul] at h
  rw [h, map_one, Int.cast_one, one_mul, gaussSum_sq ((MulChar.ringHomComp_ne_one_iff
    Int.cast_injective).2 (quadraticChar_ne_one hF)) ((quadraticChar_isQuadratic F).comp _)
    (AddChar.IsPrimitive.of_ne_one hψ)]
  simp

end Langlands
