/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.FiniteGL2Fourier
import Mathlib.NumberTheory.MulChar.Basic

/-!
# The Kirillov model of a cuspidal representation of GL₂ over a finite field

Let $k$ be a finite field with $q$ elements, $l$ a quadratic extension with Frobenius $\sigma$, $\psi$ a nontrivial additive character of $k$ and $\theta$ a multiplicative character of $l$. Write $\omega(a) = \theta(a)$ for $a \in k$. The representation of $\mathrm{GL}_2(k)$ attached to $\theta$ is realized on the space $V$ of functions $k^\times \to \mathbb{C}$. Extend $f \in V$ by $0$ at $0$.

* The upper triangular matrix $\begin{pmatrix} \alpha & \beta \\ 0 & \delta \end{pmatrix}$ acts by $f \mapsto (u \mapsto \omega(\delta) \psi(\beta u / \delta) f(\alpha u / \delta))$. This is `upperOp`.
* The Weyl element $w = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ acts by $W f(u) = -q^{-1} \omega(u) \sum_{t \in l} \psi(\mathrm{tr}\, t) \theta(\sigma t)^{-1} f(N(t)/u)$. This is `kirW`.

The relations between these operators are proved by moving to functions on $l$. The map $\iota f(x) = \theta(x)^{-1} f(N x)$ is injective, since the norm is surjective. It sends $W$ to the Fourier transform of `Langlands.Local.FiniteGL2Fourier` and an upper unipotent matrix to multiplication by $\psi(b N(x))$. When $\theta$ is nontrivial on the elements of norm $1$, the functions $\iota f$ have total sum $0$. Fourier inversion and the Gaussian sums then give the relations

* $W \circ \mathrm{diag}(\alpha, \delta) = \mathrm{diag}(\delta, \alpha) \circ W$,
* $W^2 = \theta(-1)$,
* $W \circ n(c) \circ W = T_c \circ W \circ n(-1/c)$ for $c \ne 0$, where $n(c)$ is the upper unipotent matrix with entry $c$ and $T_c = \begin{pmatrix} -1/c & 1 \\ 0 & -c \end{pmatrix}$.

Finally `opE a b c d` is the operator attached to the matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ by the Bruhat decomposition. If $c = 0$ it is `upperOp a b d`. Otherwise it is the operator of the factorization $\begin{pmatrix} -\Delta/c & -a \\ 0 & -c \end{pmatrix} w \begin{pmatrix} 1 & d/c \\ 0 & 1 \end{pmatrix}$, where $\Delta$ is the determinant. The relations above show that `opE` is compatible with right multiplication by upper triangular matrices and by $w$.

## Main definitions

* `Langlands.FiniteGL2.upperOp`: the operator of an upper triangular matrix.
* `Langlands.FiniteGL2.kirW`: the operator of the Weyl element.
* `Langlands.FiniteGL2.iota`: the embedding of the model into functions on `l`.
* `Langlands.FiniteGL2.opE`: the operator attached to a matrix by the Bruhat decomposition.

## Main results

* `Langlands.FiniteGL2.iota_kirW`: the embedding sends the Weyl element to the Fourier transform.
* `Langlands.FiniteGL2.kirW_kirW_apply`: the square of the Weyl element acts by `θ (-1)`.
* `Langlands.FiniteGL2.kirW_upper_kirW_apply`: the braid relation.
* `Langlands.FiniteGL2.opE_mul_upper` and `Langlands.FiniteGL2.opE_mul_w`: compatibility of `opE` with right multiplication.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Langlands.FiniteGL2

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {l : Type*} [Field l] [Fintype l] [DecidableEq l] [Algebra k l]
  [hl : Fact (Module.finrank k l = 2)]

/-- The norm of a sum. -/
theorem norm_add_eq (x z : l) :
    Algebra.norm k (x + z) =
      Algebra.norm k x + Algebra.norm k z + Algebra.trace k l (x * frob k l z) := by
  apply (algebraMap k l).injective
  simp only [map_add, algebraMap_norm, algebraMap_trace, map_mul, frob_frob]
  ring

/-- The trace is `k`-linear. -/
theorem trace_algebraMap_mul (a : k) (w : l) :
    Algebra.trace k l (algebraMap k l a * w) = a * Algebra.trace k l w := by
  rw [← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]

/-- The norm of an element of `k` is its square. -/
theorem norm_algebraMap' (a : k) : Algebra.norm k (algebraMap k l a) = a ^ 2 := by
  rw [Algebra.norm_algebraMap, hl.out]

/-- Extension by zero of a function on `kˣ` to `k`. -/
def extZero (f : kˣ → ℂ) (a : k) : ℂ := if h : a = 0 then 0 else f (Units.mk0 a h)

/-- The extension by zero agrees with the function on units. -/
@[simp]
theorem extZero_units (f : kˣ → ℂ) (u : kˣ) : extZero f u = f u := by
  simp [extZero]

/-- The extension by zero vanishes at `0`. -/
@[simp]
theorem extZero_zero (f : kˣ → ℂ) : extZero f 0 = 0 := by
  simp [extZero]

/-- The extension by zero is additive. -/
theorem extZero_add (f g : kˣ → ℂ) (a : k) : extZero (f + g) a = extZero f a + extZero g a := by
  unfold extZero; split_ifs <;> simp

/-- The extension by zero commutes with scalar multiplication. -/
theorem extZero_smul (c : ℂ) (f : kˣ → ℂ) (a : k) : extZero (c • f) a = c * extZero f a := by
  unfold extZero; split_ifs <;> simp

section Kirillov

variable (θ : MulChar l ℂ) (ψ : AddChar k ℂ)

/-- A multiplicative character does not vanish on nonzero elements. -/
theorem theta_ne_zero {x : l} (hx : x ≠ 0) : θ x ≠ 0 :=
  MulChar.apply_ne_zero_iff.2 (isUnit_iff_ne_zero.2 hx)

/-- A multiplicative character of a field vanishes at `0`. -/
theorem theta_zero : θ 0 = 0 := MulChar.map_zero θ

/-- A multiplicative character of a field commutes with inversion. -/
theorem theta_inv (x : l) : θ x⁻¹ = (θ x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [theta_zero]
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]

/-- The value `θ (-1)` squares to `1`. -/
theorem theta_neg_one_mul_self : θ (-1) * θ (-1) = 1 := by
  rw [← map_mul]; simp

variable (k) in
/-- The central character `a ↦ θ a` of `kˣ`, extended by zero. -/
noncomputable def centralChar (a : k) : ℂ := θ (algebraMap k l a)

/-- The central character is multiplicative. -/
theorem centralChar_mul (a b : k) : centralChar k θ (a * b) = centralChar k θ a * centralChar k θ b := by
  simp [centralChar, map_mul]

/-- The central character is `1` at `1`. -/
theorem centralChar_one : centralChar k θ 1 = 1 := by simp [centralChar]

/-- The central character vanishes at `0`. -/
theorem centralChar_zero : centralChar k θ 0 = 0 := by simp [centralChar, theta_zero]

/-- The central character does not vanish on nonzero elements. -/
theorem centralChar_ne_zero {a : k} (ha : a ≠ 0) : centralChar k θ a ≠ 0 :=
  theta_ne_zero θ (by simpa using ha)

/-- The central character at `-1` is `θ (-1)`. -/
theorem centralChar_neg_one : centralChar k θ (-1) = θ (-1) := by simp [centralChar]

/-- The operator of the upper triangular matrix with entries `α, β, δ` in the Kirillov model. -/
noncomputable def upperOp (α β δ : k) : (kˣ → ℂ) →ₗ[ℂ] (kˣ → ℂ) where
  toFun f u := centralChar k θ δ * ψ (β * u / δ) * extZero f (α * u / δ)
  map_add' f g := by ext u; simp only [extZero_add, Pi.add_apply]; ring
  map_smul' c f := by ext u; simp only [extZero_smul, Pi.smul_apply, smul_eq_mul,
    RingHom.id_apply]; ring

/-- Evaluation of the operator of an upper triangular matrix. -/
theorem upperOp_apply (α β δ : k) (f : kˣ → ℂ) (u : kˣ) :
    upperOp θ ψ α β δ f u = centralChar k θ δ * ψ (β * u / δ) * extZero f (α * u / δ) := rfl

/-- The extension by zero of `upperOp θ ψ α β δ f`. -/
theorem extZero_upperOp (α β δ : k) (f : kˣ → ℂ) (a : k) :
    extZero (upperOp θ ψ α β δ f) a = centralChar k θ δ * ψ (β * a / δ) * extZero f (α * a / δ) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [show a = ((Units.mk0 a ha : kˣ) : k) from rfl, extZero_units, upperOp_apply]

/-- The operators of upper triangular matrices compose like the matrices. -/
theorem upperOp_comp {α₁ β₁ δ₁ α₂ β₂ δ₂ : k} (h₁ : δ₁ ≠ 0) (h₂ : δ₂ ≠ 0) :
    upperOp θ ψ α₁ β₁ δ₁ ∘ₗ upperOp θ ψ α₂ β₂ δ₂ =
      upperOp θ ψ (α₁ * α₂) (α₁ * β₂ + β₁ * δ₂) (δ₁ * δ₂) := by
  refine LinearMap.ext fun f => funext fun u => ?_
  simp only [LinearMap.comp_apply, upperOp_apply, extZero_upperOp]
  rw [show (α₁ * β₂ + β₁ * δ₂) * (u : k) / (δ₁ * δ₂) = β₁ * u / δ₁ + β₂ * (α₁ * u / δ₁) / δ₂ by
      field_simp; ring, AddChar.map_add_eq_mul,
    show α₁ * α₂ * (u : k) / (δ₁ * δ₂) = α₂ * (α₁ * u / δ₁) / δ₂ by field_simp, centralChar_mul]
  ring

/-- The identity matrix acts trivially. -/
theorem upperOp_one : upperOp θ ψ 1 0 1 = LinearMap.id := by
  refine LinearMap.ext fun f => funext fun u => ?_
  simp [upperOp_apply, centralChar_one]

/-- A scalar matrix acts by the central character. -/
theorem upperOp_scalar {a : k} (ha : a ≠ 0) : upperOp θ ψ a 0 a = centralChar k θ a • LinearMap.id := by
  refine LinearMap.ext fun f => funext fun u => ?_
  simp [upperOp_apply, ha]

/-- The kernel sum defining the Weyl element operator. -/
noncomputable def kerSum (f : kˣ → ℂ) (a : k) : ℂ :=
  ∑ t : l, ψ (Algebra.trace k l t) * (θ (frob k l t))⁻¹ * extZero f (Algebra.norm k t / a)

/-- The kernel sum is additive in `f`. -/
theorem kerSum_add (f g : kˣ → ℂ) (a : k) :
    kerSum θ ψ (f + g) a = kerSum θ ψ f a + kerSum θ ψ g a := by
  simp only [kerSum, extZero_add, mul_add, Finset.sum_add_distrib]

/-- The kernel sum commutes with scalar multiplication. -/
theorem kerSum_smul (c : ℂ) (f : kˣ → ℂ) (a : k) :
    kerSum θ ψ (c • f) a = c * kerSum θ ψ f a := by
  simp only [kerSum, extZero_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The operator of the Weyl element `[[0, 1], [-1, 0]]` in the Kirillov model. -/
noncomputable def kirW : (kˣ → ℂ) →ₗ[ℂ] (kˣ → ℂ) where
  toFun f u := -(Fintype.card k : ℂ)⁻¹ * centralChar k θ u * kerSum θ ψ f u
  map_add' f g := by ext u; simp only [kerSum_add, Pi.add_apply]; ring
  map_smul' c f := by ext u; simp only [kerSum_smul, Pi.smul_apply, smul_eq_mul,
    RingHom.id_apply]; ring

/-- Evaluation of the Weyl element operator. -/
theorem kirW_apply (f : kˣ → ℂ) (u : kˣ) :
    kirW θ ψ f u = -(Fintype.card k : ℂ)⁻¹ * centralChar k θ u * kerSum θ ψ f u := rfl

/-- The extension by zero of `kirW θ ψ f`. -/
theorem extZero_kirW (f : kˣ → ℂ) (a : k) :
    extZero (kirW θ ψ f) a = -(Fintype.card k : ℂ)⁻¹ * centralChar k θ a * kerSum θ ψ f a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [centralChar_zero]
  · rw [show a = ((Units.mk0 a ha : kˣ) : k) from rfl, extZero_units, kirW_apply]

/-- The kernel sum of a function translated by a diagonal matrix. -/
theorem kerSum_upperOp_diag {α δ : k} (hα : α ≠ 0) (hδ : δ ≠ 0) (f : kˣ → ℂ) (a : k) :
    kerSum θ ψ (upperOp θ ψ α 0 δ f) a = centralChar k θ δ * kerSum θ ψ f (δ * a / α) := by
  simp only [kerSum, extZero_upperOp, Finset.mul_sum, zero_mul, zero_div,
    AddChar.map_zero_eq_one, mul_one]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [show α * (Algebra.norm k t / a) / δ = Algebra.norm k t / (δ * a / α) by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · field_simp]
  ring

/-- The Weyl element normalizes the diagonal torus: `w * diag α δ = diag δ α * w`. -/
theorem kirW_comp_diag {α δ : k} (hα : α ≠ 0) (hδ : δ ≠ 0) :
    kirW θ ψ ∘ₗ upperOp θ ψ α 0 δ = upperOp θ ψ δ 0 α ∘ₗ kirW θ ψ := by
  refine LinearMap.ext fun f => funext fun u => ?_
  simp only [LinearMap.comp_apply, kirW_apply, upperOp_apply, extZero_kirW,
    kerSum_upperOp_diag θ ψ hα hδ, zero_mul, zero_div, AddChar.map_zero_eq_one, mul_one]
  have : centralChar k θ α * centralChar k θ (δ * u / α) = centralChar k θ u * centralChar k θ δ := by
    rw [← centralChar_mul, ← centralChar_mul]; congr 1; field_simp
  linear_combination (-(Fintype.card k : ℂ)⁻¹ * kerSum θ ψ f (δ * u / α)) * this.symm

/-- The embedding of the Kirillov model into functions on `l`. -/
noncomputable def iota (f : kˣ → ℂ) (x : l) : ℂ := (θ x)⁻¹ * extZero f (Algebra.norm k x)

/-- The embedding into functions on `l` is injective, since the norm is surjective. -/
theorem iota_injective {f g : kˣ → ℂ} (h : iota θ f = iota θ g) : f = g := by
  funext u
  obtain ⟨x, hx⟩ := FiniteField.norm_surjective k l (u : k)
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact u.ne_zero (by simpa using hx.symm)
  have := congr_fun h x
  rw [iota, iota, hx, extZero_units, extZero_units] at this
  exact mul_left_cancel₀ (inv_ne_zero (theta_ne_zero θ hx0)) this

/-- The embedding into functions on `l` commutes with scalar multiplication. -/
theorem iota_smul (c : ℂ) (f : kˣ → ℂ) (x : l) : iota θ (c • f) x = c * iota θ f x := by
  simp only [iota, extZero_smul]; ring

/-- Functions in the image of the embedding satisfy `Φ (-x) = θ (-1) * Φ x`. -/
theorem iota_neg (f : kˣ → ℂ) (x : l) : iota θ f (-x) = θ (-1) * iota θ f x := by
  have h := theta_neg_one_mul_self θ
  rw [iota, iota, norm_neg', neg_eq_neg_one_mul x, map_mul, mul_inv]
  have : (θ (-1))⁻¹ = θ (-1) := by
    rw [← theta_inv]; simp
  rw [this]; ring

/-- The embedding of `upperOp θ ψ α β δ f`. -/
theorem iota_upperOp (α β δ : k) (f : kˣ → ℂ) (x : l) :
    iota θ (upperOp θ ψ α β δ f) x = (θ x)⁻¹ * centralChar k θ δ * ψ (β * Algebra.norm k x / δ) *
      extZero f (α * Algebra.norm k x / δ) := by
  rw [iota, extZero_upperOp]; ring

/-- An upper unipotent matrix acts on the image of the embedding by multiplication by `ψ (b * N x)`. -/
theorem iota_upperOp_one (b : k) (f : kˣ → ℂ) (x : l) :
    iota θ (upperOp θ ψ 1 b 1 f) x = ψ (b * Algebra.norm k x) * iota θ f x := by
  rw [iota_upperOp, iota]; simp [centralChar_one]; ring

/-- The embedding of `upperOp θ ψ (-1 / c) 1 (-c) f`. -/
theorem iota_upperOp_inv {c : k} (hc : c ≠ 0) (f : kˣ → ℂ) (x : l) :
    iota θ (upperOp θ ψ (-1 / c) 1 (-c) f) x =
      θ (-1) * ψ (-(Algebra.norm k x / c)) * iota θ f (x * (algebraMap k l c)⁻¹) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [iota, theta_zero]
  rw [iota_upperOp, iota, map_mul, theta_inv, map_mul, ← map_inv₀ (algebraMap k l),
    norm_algebraMap']
  have hc' : algebraMap k l c ≠ 0 := by simpa using hc
  have e1 : centralChar k θ (-c) = θ (-1) * θ (algebraMap k l c) := by
    rw [neg_eq_neg_one_mul, centralChar_mul, centralChar_neg_one]; rfl
  rw [e1, show 1 * Algebra.norm k x / -c = -(Algebra.norm k x / c) by ring,
    show -1 / c * Algebra.norm k x / -c = Algebra.norm k x * c⁻¹ ^ 2 by field_simp]
  have h1 := theta_ne_zero θ hx
  have h2 := theta_ne_zero θ hc'
  field_simp

/-- For a regular character, the functions in the image of the embedding have total sum `0`. -/
theorem sum_iota_eq_zero (hreg : ∃ u : l, Algebra.norm k u = 1 ∧ θ u ≠ 1) (f : kˣ → ℂ) :
    ∑ y : l, iota θ f y = 0 := by
  obtain ⟨u, hu1, hu⟩ := hreg
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [(norm_eq_zero_iff (k := k) (0 : l)).2 rfl] at hu1
    exact zero_ne_one hu1
  have hS : ∑ y : l, iota θ f (y * u) = ∑ y : l, iota θ f y :=
    Fintype.sum_bijective (· * u) (mulRight_bijective₀ u hu0) _ _ (fun _ => rfl)
  have hmul : ∀ y, iota θ f (y * u) = (θ u)⁻¹ * iota θ f y := by
    intro y
    simp only [iota, map_mul, hu1, mul_one, mul_inv]
    ring
  simp_rw [hmul, ← Finset.mul_sum] at hS
  have hne : (θ u)⁻¹ - 1 ≠ 0 := by
    rw [sub_ne_zero, Ne, inv_eq_one]; exact hu
  have : ((θ u)⁻¹ - 1) * ∑ y : l, iota θ f y = 0 := by rw [sub_mul, hS, one_mul, sub_self]
  exact (mul_eq_zero.1 this).resolve_left hne

/-- The embedding intertwines the Weyl element operator with the Fourier transform on `l`. -/
theorem iota_kirW (hreg : ∃ u : l, Algebra.norm k u = 1 ∧ θ u ≠ 1) (f : kˣ → ℂ) :
    iota θ (kirW θ ψ f) = fourier ψ (iota θ f) := by
  funext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [iota, theta_zero, inv_zero, zero_mul, fourier, map_zero,
      AddChar.map_zero_eq_one, one_mul]
    have := sum_iota_eq_zero θ hreg f
    simp only [iota] at this
    rw [this, mul_zero]
  rw [iota, extZero_kirW, fourier, kerSum]
  have hbij : Function.Bijective (fun y : l => x * frob k l y) :=
    (mulLeft_bijective₀ x hx).comp (frob k l).bijective
  rw [← Fintype.sum_bijective _ hbij
    (fun y => ψ (Algebra.trace k l (x * frob k l y)) * (θ (frob k l (x * frob k l y)))⁻¹ *
      extZero f (Algebra.norm k (x * frob k l y) / Algebra.norm k x)) _ (fun _ => rfl)]
  have hN : Algebra.norm k x ≠ 0 := (norm_eq_zero_iff x).not.2 hx
  have h1 := theta_ne_zero θ hx
  have h2 := theta_ne_zero θ (frob_ne_zero (k := k) hx)
  have hom : centralChar k θ (Algebra.norm k x) = θ x * θ (frob k l x) := by
    rw [centralChar, algebraMap_norm, map_mul]
  rw [hom, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul (frob k l), frob_frob, map_mul θ, map_mul (Algebra.norm k), norm_frob,
    mul_div_cancel_left₀ _ hN, mul_inv, iota]
  field_simp

end Kirillov

section Relations

variable (θ : MulChar l ℂ) {ψ : AddChar k ℂ}

/-- The Fourier transform of `ψ (c * N y) * (fourier ψ Φ) y`. -/
theorem fourier_gauss_mul (hψ : ψ ≠ 1) {c : k} (hc : c ≠ 0) (Φ : l → ℂ) (x : l) :
    fourier ψ (fun y => ψ (c * Algebra.norm k y) * fourier ψ Φ y) x =
      -(Fintype.card k : ℂ)⁻¹ * ∑ z, ψ (-(Algebra.norm k (x + z) / c)) * Φ z := by
  have hq := card_k_ne_zero (k := k)
  have step : ∀ y, ψ (Algebra.trace k l (x * frob k l y)) *
      (ψ (c * Algebra.norm k y) * fourier ψ Φ y) =
      ∑ z, -(Fintype.card k : ℂ)⁻¹ * Φ z *
        ψ (c * Algebra.norm k y + Algebra.trace k l (y * frob k l (x + z))) := by
    intro y
    rw [fourier, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_add (frob k l), mul_add, map_add (Algebra.trace k l), AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul, trace_mul_frob x y]
    ring
  show -(Fintype.card k : ℂ)⁻¹ * ∑ y, ψ (Algebra.trace k l (x * frob k l y)) *
      (ψ (c * Algebra.norm k y) * fourier ψ Φ y) = _
  simp_rw [step]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_psi_gauss hψ hc, norm_frob]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  field_simp

/-- The second side of the braid relation, computed on functions on `l`. -/
theorem fourier_gauss_inv {c : k} (hc : c ≠ 0) (Φ : l → ℂ) (ε : ℂ)
    (hΦ : ∀ z, Φ (-z) = ε * Φ z) (hε : ε * ε = 1) (x : l) :
    ε * ψ (-(Algebra.norm k x / c)) *
        fourier ψ (fun y => ψ (-1 / c * Algebra.norm k y) * Φ y) (x * (algebraMap k l c)⁻¹) =
      -(Fintype.card k : ℂ)⁻¹ * ∑ z, ψ (-(Algebra.norm k (x + z) / c)) * Φ z := by
  show ε * ψ _ * (-(Fintype.card k : ℂ)⁻¹ * ∑ y,
      ψ (Algebra.trace k l (x * (algebraMap k l c)⁻¹ * frob k l y)) *
        (ψ (-1 / c * Algebra.norm k y) * Φ y)) = _
  rw [← Equiv.sum_comp (Equiv.neg l) (fun y =>
      ψ (Algebra.trace k l (x * (algebraMap k l c)⁻¹ * frob k l y)) *
        (ψ (-1 / c * Algebra.norm k y) * Φ y))]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Equiv.neg_apply]
  have harg : -(Algebra.norm k (x + z) / c) = -(Algebra.norm k x / c) +
      Algebra.trace k l (x * (algebraMap k l c)⁻¹ * frob k l (-z)) +
        -1 / c * Algebra.norm k (-z) := by
    rw [norm_add_eq, norm_neg', map_neg (frob k l), mul_neg, map_neg (Algebra.trace k l),
      show x * (algebraMap k l c)⁻¹ * frob k l z = algebraMap k l c⁻¹ * (x * frob k l z) by
        rw [map_inv₀]; ring, trace_algebraMap_mul]
    field_simp
    ring
  rw [hΦ, harg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  linear_combination (-(Fintype.card k : ℂ)⁻¹ * ψ (-(Algebra.norm k x / c)) *
    ψ (Algebra.trace k l (x * (algebraMap k l c)⁻¹ * frob k l (-z))) *
    ψ (-1 / c * Algebra.norm k (-z)) * Φ z) * hε

variable (ψ)

/-- Equal parameters give equal operators. -/
theorem upperOp_congr {a b d a' b' d' : k} (h1 : a = a') (h2 : b = b') (h3 : d = d') :
    upperOp θ ψ a b d = upperOp θ ψ a' b' d' := by
  subst h1 h2 h3; rfl

/-- Pointwise form of `upperOp_comp`. -/
theorem upperOp_comp_apply {α₁ β₁ δ₁ α₂ β₂ δ₂ : k} (h₁ : δ₁ ≠ 0) (h₂ : δ₂ ≠ 0)
    (f : kˣ → ℂ) : upperOp θ ψ α₁ β₁ δ₁ (upperOp θ ψ α₂ β₂ δ₂ f) =
      upperOp θ ψ (α₁ * α₂) (α₁ * β₂ + β₁ * δ₂) (δ₁ * δ₂) f :=
  LinearMap.congr_fun (upperOp_comp θ ψ h₁ h₂) f

/-- Pointwise form of `kirW_comp_diag`. -/
theorem kirW_diag_apply {α δ : k} (hα : α ≠ 0) (hδ : δ ≠ 0) (f : kˣ → ℂ) :
    kirW θ ψ (upperOp θ ψ α 0 δ f) = upperOp θ ψ δ 0 α (kirW θ ψ f) :=
  LinearMap.congr_fun (kirW_comp_diag θ ψ hα hδ) f

variable {ψ}

/-- The square of the Weyl element acts by `θ (-1)`. -/
theorem kirW_kirW_apply (hψ : ψ ≠ 1) (hreg : ∃ u : l, Algebra.norm k u = 1 ∧ θ u ≠ 1)
    (f : kˣ → ℂ) : kirW θ ψ (kirW θ ψ f) = θ (-1) • f := by
  refine iota_injective θ (funext fun x => ?_)
  rw [iota_kirW θ ψ hreg, iota_kirW θ ψ hreg, fourier_fourier hψ, iota_neg, iota_smul]

/-- The braid relation `w * n c * w = !![-1 / c, 1; 0, -c] * w * n (-1 / c)` in the Kirillov model. -/
theorem kirW_upper_kirW_apply (hψ : ψ ≠ 1) (hreg : ∃ u : l, Algebra.norm k u = 1 ∧ θ u ≠ 1)
    {c : k} (hc : c ≠ 0) (f : kˣ → ℂ) :
    kirW θ ψ (upperOp θ ψ 1 c 1 (kirW θ ψ f)) =
      upperOp θ ψ (-1 / c) 1 (-c) (kirW θ ψ (upperOp θ ψ 1 (-1 / c) 1 f)) := by
  refine iota_injective θ (funext fun x => ?_)
  rw [iota_kirW θ ψ hreg, iota_upperOp_inv θ ψ hc, iota_kirW θ ψ hreg]
  have e1 : iota θ (upperOp θ ψ 1 c 1 (kirW θ ψ f)) =
      fun y => ψ (c * Algebra.norm k y) * fourier ψ (iota θ f) y :=
    funext fun y => by rw [iota_upperOp_one, iota_kirW θ ψ hreg]
  have e2 : iota θ (upperOp θ ψ 1 (-1 / c) 1 f) =
      fun y => ψ (-1 / c * Algebra.norm k y) * iota θ f y :=
    funext fun y => iota_upperOp_one θ ψ _ f y
  rw [e1, e2, fourier_gauss_mul hψ hc,
    fourier_gauss_inv hc _ (θ (-1)) (iota_neg θ f) (theta_neg_one_mul_self θ)]

variable (ψ)

/-- The operator attached to the matrix `[[a, b], [c, d]]` through the Bruhat decomposition. -/
noncomputable def opE (a b c d : k) : (kˣ → ℂ) →ₗ[ℂ] (kˣ → ℂ) :=
  if c = 0 then upperOp θ ψ a b d
  else upperOp θ ψ (-(a * d - b * c) / c) (-a) (-c) ∘ₗ kirW θ ψ ∘ₗ upperOp θ ψ 1 (d / c) 1

/-- Right multiplication by an upper triangular matrix. -/
theorem opE_mul_upper {a b c d α β δ : k} (hΔ : a * d - b * c ≠ 0) (hα : α ≠ 0) (hδ : δ ≠ 0) :
    opE θ ψ (a * α) (a * β + b * δ) (c * α) (c * β + d * δ) =
      opE θ ψ a b c d ∘ₗ upperOp θ ψ α β δ := by
  rcases eq_or_ne c 0 with rfl | hc
  · have hd : d ≠ 0 := by rintro rfl; simp at hΔ
    simp only [opE, zero_mul, zero_add, ↓reduceIte]
    rw [upperOp_comp θ ψ hd hδ]
  have hcα : c * α ≠ 0 := mul_ne_zero hc hα
  rw [opE, opE, ite_eq_right hcα, ite_eq_right hc]
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.comp_apply]
  rw [upperOp_comp_apply θ ψ one_ne_zero hδ,
    LinearMap.congr_fun (upperOp_congr θ ψ (a := 1 * α) (b := 1 * β + d / c * δ) (d := 1 * δ)
      (a' := α * 1) (b' := α * ((c * β + d * δ) / (c * α)) +
      0 * 1) (d' := δ * 1) (by ring) (by field_simp; ring) (by ring)) f,
    ← upperOp_comp_apply θ ψ hδ one_ne_zero, kirW_diag_apply θ ψ hα hδ,
    upperOp_comp_apply θ ψ (neg_ne_zero.2 hc) hα]
  exact LinearMap.congr_fun (upperOp_congr θ ψ (by field_simp; ring) (by ring) (by ring)) _

/-- Right multiplication by the Weyl element. -/
theorem opE_mul_w (hψ : ψ ≠ 1) (hreg : ∃ u : l, Algebra.norm k u = 1 ∧ θ u ≠ 1)
    {a b c d : k} (hΔ : a * d - b * c ≠ 0) :
    opE θ ψ (-b) a (-d) c = opE θ ψ a b c d ∘ₗ kirW θ ψ := by
  rcases eq_or_ne c 0 with rfl | hc
  · have hd : d ≠ 0 := by rintro rfl; simp at hΔ
    have ha : a ≠ 0 := by rintro rfl; simp at hΔ
    rw [opE, opE, ite_eq_right (neg_ne_zero.2 hd), ite_eq_left rfl, zero_div, upperOp_one,
      LinearMap.comp_id]
    exact congrArg (· ∘ₗ kirW θ ψ) (upperOp_congr θ ψ (by field_simp; ring) (neg_neg b) (neg_neg d))
  rcases eq_or_ne d 0 with rfl | hd
  · rw [opE, opE, ite_eq_left neg_zero, ite_eq_right hc, zero_div, upperOp_one, LinearMap.comp_id]
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.comp_apply]
    have hs : θ (-1) • f = upperOp θ ψ (-1) 0 (-1) f := by
      rw [upperOp_scalar θ ψ (neg_ne_zero.2 one_ne_zero), centralChar_neg_one]; rfl
    rw [kirW_kirW_apply θ hψ hreg, hs, upperOp_comp_apply θ ψ (neg_ne_zero.2 hc)
      (neg_ne_zero.2 one_ne_zero)]
    exact LinearMap.congr_fun (upperOp_congr θ ψ (by field_simp; ring) (by ring) (by ring)) _
  rw [opE, opE, ite_eq_right (neg_ne_zero.2 hd), ite_eq_right hc]
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.comp_apply]
  have hdc : d / c ≠ 0 := div_ne_zero hd hc
  rw [kirW_upper_kirW_apply θ hψ hreg hdc, upperOp_comp_apply θ ψ (neg_ne_zero.2 hc)
      (neg_ne_zero.2 hdc),
    LinearMap.congr_fun (upperOp_congr θ ψ (a := 1) (b := -1 / (d / c)) (d := 1) (a' := 1) (b' := c / -d) (d' := 1) rfl
      (by field_simp) rfl) f]
  exact LinearMap.congr_fun (upperOp_congr θ ψ (by field_simp; ring) (by field_simp; ring)
    (by field_simp)) _

end Relations

end Langlands.FiniteGL2
