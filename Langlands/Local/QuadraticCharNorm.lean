/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# The quadratic character on a quadratic extension of finite fields

Let $L / F$ be a quadratic extension of finite fields of odd characteristic, with $q = |F|$. Let $a \in L$ be nonzero with $a^q = -a$. This file proves that $-a^2$ lies in $F$ and that $\operatorname{sgn}_F(-a^2) = \operatorname{sgn}_L(a) = -\operatorname{sgn}_F(-1)$, where $\operatorname{sgn}$ is the quadratic character.

This is the residue field step in the unramified case of Lemma 2.5.1 of Fintzen and Kaletha (arXiv:2611.31396), where $a \in f_E^\times$ has $\sigma(a) = -a$. It is the part P4 of the record `claims/arXiv-2611-31396.yaml` in tamnd/langlands.

## Main results

* `Langlands.mem_range_algebraMap_of_pow_card`: an element of $L$ with $c^q = c$ lies in the image of $F$.
* `Langlands.quadraticChar_neg_sq_eq`: the identity $\operatorname{sgn}_F(-a^2) = \operatorname{sgn}_L(a) = -\operatorname{sgn}_F(-1)$.

## Proof notes

The image of $F$ has $q$ elements, and each is a root of $X^q - X$. This polynomial has at most $q$ roots in $L$, so each other root is in the image. Since $q$ is odd, $(-a^2)^q = -(a^q)^2 = -a^2$. Write $q = 2m + 1$. Then $a^{2m} = -1$, and $|L| = q^2$ gives $(q^2 - 1)/2 = 2m(m + 1)$. Euler's criterion gives $\operatorname{sgn}_L(a) = a^{2m(m+1)} = (-1)^{m+1}$, $\operatorname{sgn}_F(-a^2) = (-a^2)^m = (-1)^{m+1}$ and $\operatorname{sgn}_F(-1) = (-1)^m$. The values are $\pm 1$, and $1 \ne -1$ in $L$, so the identities hold in $\mathbb{Z}$.

## Still open

* The other steps of Lemma 2.5.1: the spinor norm formula of Zassenhaus (2.5.1) and the identity (2.5.2) for $\kappa_{E/F}$.

## References

* J. Fintzen, T. Kaletha, arXiv:2611.31396, Lemma 2.5.1.
* [Ireland and Rosen, *A classical introduction to modern number theory*][IR], Proposition 5.1.2 (Euler's criterion).
-/

open Module Polynomial

namespace Langlands

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Fintype L] [Algebra F L]

omit [Fintype L] in
/-- An element of `L` fixed by `x ↦ x ^ q` lies in the image of `F`. -/
theorem mem_range_algebraMap_of_pow_card (c : L) (hc : c ^ Fintype.card F = c) :
    c ∈ Set.range (algebraMap F L) := by
  classical
  by_contra hcon
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hp : (X ^ q - X : L[X]) ≠ 0 := X_pow_sub_X_ne_zero hq
  have hdeg : (X ^ q - X : L[X]).natDegree = q := natDegree_X_pow_sub_X hq
  let Z : Finset L := insert c (Finset.univ.image (algebraMap F L))
  have hZ : Z.val ⊆ (X ^ q - X : L[X]).roots := by
    intro x hx
    rw [mem_roots hp, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hc
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      rw [← map_pow, FiniteField.pow_card]
  have hcard : Z.card = q + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _
      (algebraMap F L).injective, Finset.card_univ]
    simpa using hcon
  have := card_le_degree_of_subset_roots hZ
  omega

/-- The residue-field step in the unramified case of Lemma 2.5.1 of Fintzen and Kaletha.
Let `L / F` be a quadratic extension of finite fields of odd characteristic, and let `a ≠ 0`
in `L` with `a ^ q = -a`. Then `-a ^ 2` lies in `F`, its quadratic character over `F` equals
the quadratic character of `a` over `L`, and both are `-quadraticChar F (-1)`. -/
theorem quadraticChar_neg_sq_eq [DecidableEq F] [DecidableEq L] (h2 : finrank F L = 2) (hF : ringChar F ≠ 2) {a : L}
    (ha : a ≠ 0) (hq : a ^ Fintype.card F = -a) :
    ∃ b : F, algebraMap F L b = -a ^ 2 ∧ quadraticChar F b = quadraticChar L a ∧
      quadraticChar L a = -quadraticChar F (-1) := by
  set q := Fintype.card F with hqdef
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  obtain ⟨m, hm⟩ : ∃ m, q = 2 * m + 1 := ⟨q / 2, by omega⟩
  have hL : Fintype.card L = q ^ 2 := by rw [Module.card_eq_pow_finrank (K := F), h2]
  have hLchar : ringChar L ≠ 2 := by rwa [← Algebra.ringChar_eq F L]
  have hdiv : q / 2 = m := by omega
  have hdivL : Fintype.card L / 2 = 2 * (m * (m + 1)) := by
    rw [hL, hm]
    have : (2 * m + 1) ^ 2 = 2 * (2 * (m * (m + 1))) + 1 := by ring
    omega
  -- `a ^ (2 * m) = -1`
  have ham : a ^ (2 * m) = -1 := by
    have : a ^ (2 * m) * a = -1 * a := by rw [← pow_succ, ← hm, hq, neg_one_mul]
    exact mul_right_cancel₀ ha this
  -- `-a ^ 2` is fixed by the Frobenius of `F`
  have hfix : (-a ^ 2) ^ q = -a ^ 2 := by
    rw [show -a ^ 2 = -1 * a ^ 2 by ring, mul_pow, ← pow_mul, mul_comm 2 q, pow_mul, hq, hm,
      pow_succ, pow_mul, neg_one_sq, one_pow]
    ring
  obtain ⟨b, hb⟩ := mem_range_algebraMap_of_pow_card _ hfix
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp [ha] at hb
  -- the value of `quadraticChar L a` in `L`
  have hχL : ((quadraticChar L a : ℤ) : L) = (-1) ^ (m + 1) := by
    rw [quadraticChar_eq_pow_of_char_ne_two' hLchar, hdivL, ← mul_assoc, pow_mul, ham]
  have hχb : ((quadraticChar F b : ℤ) : L) = (-1) ^ (m + 1) := by
    have := congrArg (algebraMap F L) (quadraticChar_eq_pow_of_char_ne_two' hF b)
    rw [map_intCast, map_pow, hb, hdiv] at this
    rw [this, neg_pow, ← pow_mul, ham, pow_succ]
  have hχm : ((quadraticChar F (-1) : ℤ) : L) = (-1) ^ m := by
    have := congrArg (algebraMap F L) (quadraticChar_eq_pow_of_char_ne_two' hF (-1))
    rwa [map_intCast, map_pow, hdiv, map_neg (algebraMap F L), map_one] at this
  have hne : (-1 : L) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two hLchar
  have hcast : ∀ x y : ℤ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → (x : L) = y → x = y := by
    rintro x y (rfl | rfl) (rfl | rfl) h
    · rfl
    · push_cast at h
      exact absurd h.symm hne
    · push_cast at h
      exact absurd h hne
    · rfl
  refine ⟨b, hb, hcast _ _ (quadraticChar_dichotomy hb0) (quadraticChar_dichotomy ha)
    (by rw [hχb, hχL]), ?_⟩
  have hd := quadraticChar_dichotomy (F := F) (a := -1) (neg_ne_zero.2 one_ne_zero)
  refine hcast _ _ (quadraticChar_dichotomy ha) (by rcases hd with h | h <;> simp [h]) ?_
  rw [hχL, Int.cast_neg, hχm, pow_succ]
  ring

end Langlands
