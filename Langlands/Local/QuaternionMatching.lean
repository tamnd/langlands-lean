/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Statements.LocalLanglands
import Mathlib.Algebra.Central.Defs
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.AdjoinRoot

/-!
# Matching elements of GL(2) and of a quaternion algebra

The statement `Langlands.JacquetLanglandsGL2` compares characters at an element $g$ of $GL_2(K)$ and an element $d$ of $D^\times$ that match: the characteristic polynomial of left multiplication by $d$ on $D$ is the square of the characteristic polynomial of $g$ (`Langlands.IsMatching`). This file proves that each $d$ of degree $2$ over $K$ matches the companion matrix of its minimal polynomial.

## Main definitions

* `Langlands.Quaternion.companion`: the companion matrix $\begin{pmatrix} 0 & -b \\ 1 & -a \end{pmatrix}$ of $X^2 + aX + b$.
* `Langlands.Quaternion.evalRoot`: the map $K[X]/(\mu_d) \to D$ that sends $X$ to $d$.

## Main results

* `Langlands.Quaternion.charpoly_companion`: its characteristic polynomial is $X^2 + aX + b$.
* `Langlands.Quaternion.charpoly_mulLeft`: let $D$ be a division algebra of dimension $4$ over a field $K$, and let $d \in D$ with $d \notin K$ and $d^2 + ad + b = 0$. Then left multiplication by $d$ on $D$ has the characteristic polynomial $(X^2 + aX + b)^2$.
* `Langlands.Quaternion.charpoly_lmul_eq_minpoly_sq`: if the minimal polynomial of $d$ has degree $2$, then the characteristic polynomial of left multiplication by $d$ is its square.
* `Langlands.Quaternion.natDegree_minpoly_dvd`: the degree of each $d \in D$ over $K$ divides the dimension of $D$.
* `Langlands.Quaternion.natDegree_minpoly_eq_two`: in a central division algebra of dimension $4$, each $d \notin K$ has degree $2$.
* `Langlands.exists_isMatching`: over any field, each $d \in D^\times$ of degree $2$ matches the companion matrix of its minimal polynomial, which is regular elliptic when that polynomial is separable.
* `Langlands.exists_isMatching_of_isCentral`: in a central division algebra of dimension $4$, each $d \notin K$ matches some $g$.

## Proof notes

Let $A$ be the span of $1$ and $d$. It is closed under multiplication, and each nonzero $y = w_0 + w_1 d$ in $A$ has the conjugate $\bar y = (w_0 - a w_1) - w_1 d$ with $\bar y y = w_0^2 - a w_0 w_1 + b w_1^2 \ne 0$. So the inverse of $y$ is in $A$. Take $e \notin A$. The map $A \times A \to D$, $(x, y) \mapsto x + y e$, is injective: if $x + y e = 0$ with $y \ne 0$, then $e = -y^{-1} x \in A$. Both sides have dimension $4$, so it is a bijection. It turns left multiplication by $d$ into the product of two copies of multiplication by $d$ on $A$, whose matrix is the companion matrix.

For the degree, $D$ is a vector space over the field $K[X]/(\mu_d)$, so the degree $n$ of $\mu_d$ divides $4$. If $n = 1$ then $d \in K$. If $n = 4$ then $K[X]/(\mu_d) \to D$ is a bijection, so $D$ is commutative and $d$ is central, hence in $K$.

## Still open

* Each regular elliptic $g$ matches some $d$. This needs the embedding of each quadratic extension of $K$ in $D$ (Hasse).

## References

* C. J. Bushnell, G. Henniart, The local Langlands conjecture for GL(2), Grundlehren 335, Springer, 2006, section 56.
* J.-P. Serre, Local fields, Graduate Texts in Mathematics 67, Springer, 1979, chapter XII.
-/

namespace Langlands

namespace Quaternion

open Polynomial Module

/-- The companion matrix $\begin{pmatrix} 0 & -b \\ 1 & -a \end{pmatrix}$ of $X^2 + aX + b$. -/
def companion {K : Type*} [Field K] (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  !![0, -b; 1, -a]

/-- The characteristic polynomial of the companion matrix of $X^2 + aX + b$ is $X^2 + aX + b$. -/
theorem charpoly_companion {K : Type*} [Field K] (a b : K) :
    (companion a b).charpoly = X ^ 2 + C a * X + C b := by
  rw [Matrix.charpoly_fin_two]
  simp only [companion, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  simp only [zero_add, zero_mul, mul_one, sub_neg_eq_add, map_neg, neg_mul, sub_neg_eq_add]

variable {K : Type*} [Field K] {D : Type*} [DivisionRing D] [Algebra K D]

section Quadratic

variable {d : D} {a b : K}

/-- The map $(w_0, w_1) \mapsto w_0 + w_1 d$ from $K^2$ to $D$. -/
def iota (d : D) : (Fin 2 → K) →ₗ[K] D where
  toFun w := w 0 • (1 : D) + w 1 • d
  map_add' v w := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' c w := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]

theorem iota_apply (w : Fin 2 → K) : iota (K := K) d w = w 0 • (1 : D) + w 1 • d := rfl

variable (hq : d * d + a • d + b • (1 : D) = 0)
include hq

/-- The product in $A = K + K d$: $(p_0 + p_1 d)(q_0 + q_1 d) = (p_0 q_0 - b p_1 q_1) + (p_0 q_1 + p_1 q_0 - a p_1 q_1) d$. -/
theorem iota_mul (p q : Fin 2 → K) :
    iota d p * iota d q = iota d ![p 0 * q 0 - b * (p 1 * q 1), p 0 * q 1 + p 1 * q 0 - a * (p 1 * q 1)] := by
  have hdd : d * d = -(a • d) - b • (1 : D) := by
    calc d * d = (d * d + a • d + b • (1 : D)) - a • d - b • (1 : D) := by abel
      _ = _ := by rw [hq]; abel
  simp only [iota_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_mul,
    mul_add, smul_mul_smul_comm, one_mul, mul_one, hdd]
  module

/-- Multiplication by $d$ on $K^2$ is the companion matrix. -/
theorem iota_companion (w : Fin 2 → K) :
    d * iota d w = iota d ((companion a b).mulVec w) := by
  have h := iota_mul hq ![0, 1] w
  have h1 : iota (K := K) d ![0, 1] = d := by simp [iota_apply]
  rw [h1] at h
  rw [h]
  congr 1
  ext i
  fin_cases i <;> simp [companion, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

variable (hd : ∀ c : K, d ≠ algebraMap K D c)
include hd

omit hq in
theorem iota_injective : Function.Injective (iota (K := K) d) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have h1 : w 1 = 0 := by
    by_contra h
    apply hd (-(w 0) / w 1)
    have : w 1 • d = -(w 0 • (1 : D)) := eq_neg_of_add_eq_zero_right hw
    rw [Algebra.algebraMap_eq_smul_one, div_eq_inv_mul, mul_smul, neg_smul, ← this, smul_smul,
      inv_mul_cancel₀ h, one_smul]
  have h0 : w 0 = 0 := by
    rw [iota_apply, h1, zero_smul, add_zero, smul_eq_zero] at hw
    exact hw.resolve_right one_ne_zero
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem iota_inv_mem {y : D} (hy : y ∈ LinearMap.range (iota (K := K) d)) :
    y⁻¹ ∈ LinearMap.range (iota (K := K) d) := by
  obtain ⟨w, rfl⟩ := hy
  by_cases hw : iota (K := K) d w = 0
  · rw [hw, inv_zero]
    exact zero_mem _
  let wb : Fin 2 → K := ![w 0 - a * w 1, -w 1]
  have hprod := iota_mul hq wb w
  have hnorm : iota (K := K) d wb * iota d w =
      (w 0 * w 0 - a * (w 0 * w 1) + b * (w 1 * w 1)) • (1 : D) := by
    rw [hprod, iota_apply]
    simp only [wb, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : (w 0 - a * w 1) * w 1 + -w 1 * w 0 - a * (-w 1 * w 1) = 0 := by ring
    rw [this, zero_smul, add_zero]
    congr 1
    ring
  have hwb : iota (K := K) d wb ≠ 0 := by
    intro h0
    apply hw
    have := iota_injective hd (h0.trans (map_zero _).symm)
    have e1 : w 1 = 0 := by simpa [wb] using congrFun this 1
    have e0 : w 0 = 0 := by simpa [wb, e1] using congrFun this 0
    rw [show w = 0 by ext i; fin_cases i; exacts [e0, e1], map_zero]
  set n := w 0 * w 0 - a * (w 0 * w 1) + b * (w 1 * w 1)
  have hn : n ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hnorm
    exact mul_ne_zero hwb hw hnorm
  refine ⟨n⁻¹ • wb, ?_⟩
  rw [map_smul]
  apply eq_inv_of_mul_eq_one_left
  rw [smul_mul_assoc, hnorm, smul_smul, inv_mul_cancel₀ hn, one_smul]

variable (e : D) (he : e ∉ LinearMap.range (iota (K := K) d))

/-- The map $(v, w) \mapsto \iota(v) + \iota(w) e$ from $K^2 \times K^2$ to $D$. -/
def phi (d e : D) : (Fin 2 → K) × (Fin 2 → K) →ₗ[K] D :=
  (iota d).coprod ((LinearMap.mulRight K e).comp (iota d))

omit hq hd in
theorem phi_apply (v w : Fin 2 → K) : phi (K := K) d e (v, w) = iota d v + iota d w * e := rfl

include he in
theorem phi_injective : Function.Injective (phi (K := K) d e) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨v, w⟩ h
  rw [phi_apply] at h
  by_cases hw : iota (K := K) d w = 0
  · rw [hw, zero_mul, add_zero] at h
    have hv := iota_injective hd (h.trans (map_zero _).symm)
    have hw' := iota_injective hd (hw.trans (map_zero _).symm)
    rw [hv, hw']
    rfl
  · exfalso
    apply he
    have : e = -((iota (K := K) d w)⁻¹ * iota d v) := by
      rw [← mul_right_inj' hw, mul_neg, ← mul_assoc, mul_inv_cancel₀ hw, one_mul]
      exact (eq_neg_of_add_eq_zero_right h)
    obtain ⟨u, hu⟩ := iota_inv_mem hq hd ⟨w, rfl⟩
    rw [this, ← hu, iota_mul hq]
    exact neg_mem ⟨_, rfl⟩

omit hd in
theorem phi_comm (x : (Fin 2 → K) × (Fin 2 → K)) :
    d * phi (K := K) d e x =
      phi d e (((companion a b).mulVecLin).prodMap ((companion a b).mulVecLin) x) := by
  obtain ⟨v, w⟩ := x
  rw [LinearMap.prodMap_apply, phi_apply, phi_apply, mul_add, ← mul_assoc, iota_companion hq,
    iota_companion hq]
  rfl

end Quadratic

variable [FiniteDimensional K D]

/-- Let $D$ be a division algebra of dimension $4$ over $K$ and $d \notin K$ with $d^2 + ad + b = 0$. Then left multiplication by $d$ has the characteristic polynomial $(X^2 + aX + b)^2$. -/
theorem charpoly_mulLeft (h4 : finrank K D = 4) {d : D} {a b : K}
    (hq : d * d + a • d + b • (1 : D) = 0) (hd : ∀ c : K, d ≠ algebraMap K D c) :
    (LinearMap.mulLeft K d).charpoly = (X ^ 2 + C a * X + C b) ^ 2 := by
  have hne : LinearMap.range (iota (K := K) d) ≠ ⊤ := by
    intro htop
    have h1 := LinearMap.finrank_range_le (iota (K := K) d)
    rw [htop, finrank_top, h4, finrank_fin_fun] at h1
    omega
  obtain ⟨e, he⟩ : ∃ e, e ∉ LinearMap.range (iota (K := K) d) := by
    by_contra h
    push Not at h
    exact hne (eq_top_iff.2 fun x _ => h x)
  have hdim : finrank K ((Fin 2 → K) × (Fin 2 → K)) = finrank K D := by
    rw [finrank_prod, finrank_fin_fun, h4]
  let E : ((Fin 2 → K) × (Fin 2 → K)) ≃ₗ[K] D :=
    LinearEquiv.ofBijective (phi d e) ⟨phi_injective hq hd e he,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 (phi_injective hq hd e he)⟩
  have hconj : LinearMap.mulLeft K d =
      E.conj (((companion a b).mulVecLin).prodMap ((companion a b).mulVecLin)) := by
    ext x
    obtain ⟨y, rfl⟩ := E.surjective x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.mulLeft_apply]
    exact phi_comm hq e y
  rw [hconj, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap, Matrix.charpoly_mulVecLin,
    charpoly_companion]
  ring

/-- A monic minimal polynomial of degree $2$ is $X^2 + aX + b$ with $a$ and $b$ its coefficients. -/
theorem minpoly_eq_of_natDegree_two {d : D} (h2 : (minpoly K d).natDegree = 2) :
    minpoly K d = X ^ 2 + C ((minpoly K d).coeff 1) * X + C ((minpoly K d).coeff 0) := by
  have hmon := minpoly.monic (IsIntegral.of_finite K d)
  calc minpoly K d = X ^ 2 + ∑ i ∈ Finset.range 2, C ((minpoly K d).coeff i) * X ^ i := by
        rw [← h2]
        exact hmon.as_sum
    _ = _ := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
          pow_one]
        ring

/-- If the minimal polynomial of $d$ has degree $2$, then the characteristic polynomial of left multiplication by $d$ on a division algebra of dimension $4$ is its square. -/
theorem charpoly_lmul_eq_minpoly_sq (h4 : finrank K D = 4) {d : D}
    (h2 : (minpoly K d).natDegree = 2) :
    (Algebra.lmul K D d).charpoly = minpoly K d ^ 2 := by
  have hμ := minpoly_eq_of_natDegree_two h2
  have hq : d * d + (minpoly K d).coeff 1 • d + (minpoly K d).coeff 0 • (1 : D) = 0 := by
    have := minpoly.aeval K d
    rw [hμ] at this
    simp only [map_add, map_mul, aeval_X, aeval_C, sq] at this
    rw [Algebra.smul_def, Algebra.smul_def, mul_one]
    exact this
  have hd : ∀ c : K, d ≠ algebraMap K D c := by
    intro c hc
    have hle := natDegree_le_natDegree (minpoly.min K d (monic_X_sub_C c) (by simp [hc]))
    rw [h2, natDegree_X_sub_C] at hle
    omega
  have hl : Algebra.lmul K D d = LinearMap.mulLeft K d := by
    ext x
    simp
  rw [hl, charpoly_mulLeft h4 hq hd, ← hμ]

/-- The map $K[X]/(\mu_d) \to D$ that sends $X$ to $d$, for $\mu_d$ the minimal polynomial of $d$. -/
noncomputable def evalRoot (d : D) : AdjoinRoot (minpoly K d) →ₐ[K] D :=
  Ideal.Quotient.liftₐ _ (aeval d) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, minpoly.aeval, mul_zero]

/-- The degree of the minimal polynomial of $d$ divides the dimension of $D$: $D$ is a vector space over the field $K[X]/(\mu_d)$. -/
theorem natDegree_minpoly_dvd (d : D) : (minpoly K d).natDegree ∣ finrank K D := by
  have hint : IsIntegral K d := IsIntegral.of_finite K d
  have : Fact (Irreducible (minpoly K d)) := ⟨minpoly.irreducible hint⟩
  let : Module (AdjoinRoot (minpoly K d)) D := Module.compHom D (evalRoot d).toRingHom
  have : IsScalarTower K (AdjoinRoot (minpoly K d)) D := ⟨fun c l x => by
    change evalRoot d (c • l) * x = c • (evalRoot d l * x)
    rw [map_smul, smul_mul_assoc]⟩
  have h := Module.finrank_mul_finrank K (AdjoinRoot (minpoly K d)) D
  rw [(AdjoinRoot.powerBasis (minpoly.ne_zero hint)).finrank, AdjoinRoot.powerBasis_dim] at h
  exact ⟨_, h.symm⟩

/-- In a central division algebra of dimension $4$, each $d \notin K$ has a minimal polynomial of degree $2$. -/
theorem natDegree_minpoly_eq_two [Algebra.IsCentral K D] (h4 : finrank K D = 4) {d : D}
    (hd : d ∉ Set.range (algebraMap K D)) : (minpoly K d).natDegree = 2 := by
  have hint : IsIntegral K d := IsIntegral.of_finite K d
  have hdvd := natDegree_minpoly_dvd (K := K) d
  rw [h4] at hdvd
  have hpos := minpoly.natDegree_pos hint
  have hle : (minpoly K d).natDegree ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have h1 : (minpoly K d).natDegree ≠ 1 := fun h => hd (minpoly.natDegree_eq_one_iff.1 h)
  have h4' : (minpoly K d).natDegree ≠ 4 := by
    intro hn
    have : Fact (Irreducible (minpoly K d)) := ⟨minpoly.irreducible hint⟩
    have hinj : Function.Injective (evalRoot (K := K) d) := (evalRoot d).toRingHom.injective
    have : FiniteDimensional K (AdjoinRoot (minpoly K d)) :=
      (AdjoinRoot.powerBasis (minpoly.ne_zero hint)).finite
    have hrank : finrank K (AdjoinRoot (minpoly K d)) = finrank K D := by
      rw [(AdjoinRoot.powerBasis (minpoly.ne_zero hint)).finrank, AdjoinRoot.powerBasis_dim, hn,
        h4]
    have hsurj : Function.Surjective (evalRoot (K := K) d) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
        (f := (evalRoot (K := K) d).toLinearMap)).1 hinj
    have hcomm : ∀ a b : D, a * b = b * a := by
      intro a b
      obtain ⟨x, rfl⟩ := hsurj a
      obtain ⟨y, rfl⟩ := hsurj b
      rw [← map_mul, ← map_mul, mul_comm]
    have hc : d ∈ Subalgebra.center K D :=
      Subalgebra.mem_center_iff.2 fun y => hcomm _ _
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out hc)
    exact hd ⟨c, hc⟩
  interval_cases h : (minpoly K d).natDegree <;> simp_all

end Quaternion

open Quaternion

universe u

variable (K : Type u) [Field K]

/-- Over a field $K$, each $d \in D^\times$ whose minimal polynomial has degree $2$ matches an element $g$ of $GL_2(K)$ with the same characteristic polynomial. If that polynomial is separable, $g$ is regular elliptic. -/
theorem exists_isMatching {D : Type u} [DivisionRing D] [Algebra K D] [FiniteDimensional K D]
    (h4 : Module.finrank K D = 4) (d : Dˣ) (h2 : (minpoly K (d : D)).natDegree = 2) :
    ∃ g : GL (Fin 2) K, IsMatching K g d ∧
      (g : Matrix (Fin 2) (Fin 2) K).charpoly = minpoly K (d : D) ∧
      ((minpoly K (d : D)).Separable → IsRegularElliptic K g) := by
  have hμ := minpoly_eq_of_natDegree_two h2
  have hint : IsIntegral K (d : D) := IsIntegral.of_finite K _
  have hdet : IsUnit (companion ((minpoly K (d : D)).coeff 1) ((minpoly K (d : D)).coeff 0)).det := by
    rw [isUnit_iff_ne_zero]
    have hb := minpoly.coeff_zero_ne_zero hint d.ne_zero
    simpa [companion, Matrix.det_fin_two] using hb
  have hc : (Matrix.nonsingInvUnit _ hdet : Matrix (Fin 2) (Fin 2) K).charpoly =
      minpoly K (d : D) := by
    change (companion _ _).charpoly = _
    rw [charpoly_companion, ← hμ]
  refine ⟨Matrix.nonsingInvUnit _ hdet, ?_, hc, fun hs => ⟨?_, ?_⟩⟩
  · change _ ^ 2 = _
    rw [hc, charpoly_lmul_eq_minpoly_sq h4 h2]
  · rw [hc]
    exact minpoly.irreducible hint
  · rw [hc]
    exact hs

/-- In a central division algebra $D$ of dimension $4$ over $K$, each $d \in D^\times$ with $d \notin K$ matches the companion matrix of its minimal polynomial. -/
theorem exists_isMatching_of_isCentral {D : Type u} [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] (h4 : Module.finrank K D = 4) (d : Dˣ)
    (hd : (d : D) ∉ Set.range (algebraMap K D)) :
    ∃ g : GL (Fin 2) K, IsMatching K g d ∧
      (g : Matrix (Fin 2) (Fin 2) K).charpoly = minpoly K (d : D) ∧
      ((minpoly K (d : D)).Separable → IsRegularElliptic K g) :=
  exists_isMatching K h4 d (natDegree_minpoly_eq_two h4 hd)

end Langlands
