/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.FiniteGL2Cuspidal
import Mathlib.RepresentationTheory.Character
import Mathlib.RingTheory.IntegralDomain

/-!
# Isomorphisms between the cuspidal representations of GL₂ over a finite field

Let $k$ be a finite field with $q$ elements and $l$ a quadratic extension with Frobenius $\sigma$. For a regular character $\theta$ of $l^\times$ let $\rho_\theta$ be the cuspidal representation `Langlands.FiniteGL2.cuspidalRep` in its Kirillov model on the functions $k^\times \to \mathbb{C}$. This file determines when two of these representations are isomorphic, and identifies the twists and the duals of $\rho_\theta$.

**Isomorphisms.** The Kirillov model uses $\theta$ only through its central character and through a kernel sum over all $t \in l$. Both are unchanged when $\theta$ is replaced by $\theta \circ \sigma$, the second by the substitution $t \mapsto \sigma t$. So $\rho_{\theta \circ \sigma} = \rho_\theta$. Conversely, let $x \in l^\times$ and let $e(x) = \begin{pmatrix} 0 & 1 \\ -N x & \mathrm{tr}\, x \end{pmatrix}$, whose eigenvalues are $x$ and $\sigma x$. Computing the diagonal of the operator of $e(x)$ in the basis of delta functions and summing over $u \in k^\times$ with the orthogonality of $\psi$ gives $\operatorname{tr} \rho_\theta(e(x)) = -\sum_s \theta(\sigma s)^{-1}$, where $s$ runs over the solutions of $N x \cdot N s = 1$ and $\mathrm{tr}\, s = \mathrm{tr}\, x \cdot N s$. Here a sum of $\theta(\sigma s)^{-1}$ over a whole fiber of the norm drops out, since $\theta$ is nontrivial on the elements of norm $1$. The solutions are $x^{-1}$ and $(\sigma x)^{-1}$, so the trace is $-(\theta(x) + \theta(\sigma x))$ when $\sigma x \ne x$ and $-\theta(x)$ otherwise. If $\rho_\theta \cong \rho_{\theta'}$ the characters agree, so $\theta + \theta \circ \sigma = \theta' + \theta' \circ \sigma$ on $l^\times$. Linear independence of characters then forces $\theta' = \theta$ or $\theta' = \theta \circ \sigma$.

**Twists.** Let $\chi$ be a character of $k^\times$. Multiplication by $\chi^{-1}$ on $k^\times \to \mathbb{C}$ turns the operator of an upper triangular matrix for $\theta \cdot (\chi \circ N)$ into $\chi(\alpha \delta)$ times the operator for $\theta$. It commutes with the Weyl element operators, by the substitution $\chi(N t / u) = \chi(N t) \chi(u)^{-1}$ in the kernel. Through the Bruhat decomposition it intertwines $\rho_{\theta \cdot (\chi \circ N)}$ with $(\chi \circ \det) \otimes \rho_\theta$.

**Duals.** Consider the pairing $\langle f, h \rangle = \sum_u f(u) h(-u)$. The upper triangular operators for $\theta^{-1}$ and $\theta$ preserve it, by the substitution $u \mapsto \alpha u / \delta$. For the Weyl element, embed functions on $k^\times$ into functions on $l$ by $f \mapsto \theta(x)^{-1} f(N x)$. There the Weyl element acts by a Fourier transform, which is symmetric for the pairing $\sum_x \Phi(x) \Xi(x)$ and squares to $\Phi \mapsto \Phi(-\cdot)$. Since the nonzero fibers of the norm all have the same size, the pairing on $l$ is a nonzero multiple of the pairing on $k^\times$. So the Weyl element operators also preserve $\langle \cdot, \cdot \rangle$. The pairing is nondegenerate, so it gives an isomorphism of $\rho_{\theta^{-1}}$ with the dual of $\rho_\theta$.

## Main definitions

* `Langlands.FiniteGL2.ellip`: the matrix with characteristic polynomial $(X - x)(X - \sigma x)$.
* `Langlands.FiniteGL2.normUnits`: the norm map `lˣ →* kˣ`.
* `Langlands.FiniteGL2.detTwist`: the twist of a representation of `GL (Fin 2) k` by `χ ∘ det`.

## Main results

* `Langlands.FiniteGL2.character_cuspidalRep_ellip`: the character of `ρ θ` at `ellip x`.
* `Langlands.FiniteGL2.cuspidalRep_comp_frob`: `ρ (θ ∘ σ) = ρ θ`.
* `Langlands.FiniteGL2.cuspidalRep_equiv_iff`: `ρ θ ≅ ρ θ'` if and only if `θ' = θ` or `θ' = θ ∘ σ`.
* `Langlands.FiniteGL2.cuspidalRep_twist`: `ρ (θ · (χ ∘ N)) ≅ (χ ∘ det) ⊗ ρ θ`.
* `Langlands.FiniteGL2.cuspidalRep_dual`: `ρ θ⁻¹` is isomorphic to the dual of `ρ θ`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Langlands.FiniteGL2

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {l : Type*} [Field l] [Fintype l] [DecidableEq l] [Algebra k l]
  [hl : Fact (Module.finrank k l = 2)]

section Frob

variable (θ θ' : MulChar l ℂ) (ψ : AddChar k ℂ)

/-- If `θ' = θ ∘ σ`, then `θ` and `θ'` have the same central character. -/
theorem centralChar_frob (h : ∀ x, θ' x = θ (frob k l x)) :
    centralChar k θ' = centralChar k θ := by
  funext a
  rw [centralChar, centralChar, h, frob_algebraMap]

/-- If `θ' = θ ∘ σ`, then the upper triangular operators of `θ` and `θ'` agree. -/
theorem upperOp_frob (h : ∀ x, θ' x = θ (frob k l x)) : upperOp θ' ψ = upperOp θ ψ := by
  funext α β δ
  refine LinearMap.ext fun f => funext fun u => ?_
  rw [upperOp_apply, upperOp_apply, centralChar_frob θ θ' h]

/-- If `θ' = θ ∘ σ`, then the kernel sums of `θ` and `θ'` agree. This is the substitution `t ↦ σ t`. -/
theorem kerSum_frob (h : ∀ x, θ' x = θ (frob k l x)) (f : kˣ → ℂ) (a : k) :
    kerSum θ' ψ f a = kerSum θ ψ f a := by
  simp only [kerSum, h, frob_frob]
  exact Fintype.sum_bijective (frob k l) (frob k l).bijective _ _ fun t => by
    simp only [trace_frob, frob_frob, norm_frob]

/-- If `θ' = θ ∘ σ`, then the Weyl element operators of `θ` and `θ'` agree. -/
theorem kirW_frob (h : ∀ x, θ' x = θ (frob k l x)) : kirW θ' ψ = kirW θ ψ :=
  LinearMap.ext fun f => funext fun u => by
    rw [kirW_apply, kirW_apply, centralChar_frob θ θ' h, kerSum_frob θ θ' ψ h]

/-- If `θ' = θ ∘ σ`, then the operators attached to matrices agree for `θ` and `θ'`. -/
theorem opM_frob (h : ∀ x, θ' x = θ (frob k l x)) : opM θ' ψ = opM θ ψ := by
  funext M
  simp only [opM, opE, upperOp_frob θ θ' ψ h, kirW_frob θ θ' ψ h]

end Frob

section Trace

variable (θ : MulChar l ℂ) {ψ : AddChar k ℂ}

/-- The extension by zero of a delta function. -/
theorem extZero_single (u : kˣ) (x : k) :
    extZero (Pi.single u 1) x = if x = (u : k) then 1 else 0 := by
  unfold extZero
  split_ifs with h0 h1 h1
  · exact absurd (h1.symm.trans h0) u.ne_zero
  · rfl
  · simp [h1]
  · simp [Units.ext_iff, h1]

/-- The trace of a linear map on `kˣ → ℂ` is the sum of its diagonal matrix entries. -/
theorem trace_eq_sum (L : (kˣ → ℂ) →ₗ[ℂ] (kˣ → ℂ)) :
    LinearMap.trace ℂ (kˣ → ℂ) L = ∑ u : kˣ, L (Pi.single u 1) u := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ kˣ), Matrix.trace]
  simp

/-- The diagonal matrix entries of the operator of `!![0, 1; -Δ, τ]`. -/
theorem opM_ellip_single {Δ : k} (hΔ : Δ ≠ 0) (τ : k) (u : kˣ) :
    opM θ ψ !![0, 1; -Δ, τ] (Pi.single u 1) u =
      -(Fintype.card k : ℂ)⁻¹ * ∑ s : l, if Δ * Algebra.norm k s = 1 then
        ψ (u * (Algebra.trace k l s - τ * Algebra.norm k s)) * (θ (frob k l s))⁻¹ else 0 := by
  have hc : (-Δ : k) ≠ 0 := neg_ne_zero.2 hΔ
  have hu : (u : k) ≠ 0 := u.ne_zero
  have hu' : algebraMap k l u ≠ 0 := by simp
  have hop : opM θ ψ !![0, 1; -Δ, τ] =
      upperOp θ ψ 1 0 Δ ∘ₗ kirW θ ψ ∘ₗ upperOp θ ψ 1 (-(τ / Δ)) 1 := by
    rw [show opM θ ψ !![0, 1; -Δ, τ] = opE θ ψ 0 1 (-Δ) τ from rfl, opE, ite_eq_right hc,
      upperOp_congr θ ψ (a := -(0 * τ - 1 * -Δ) / -Δ) (b := -0) (d := - -Δ) (a' := 1) (b' := 0)
        (d' := Δ) (by rw [div_eq_one_iff_eq hc]; ring) (by simp) (by simp),
      upperOp_congr θ ψ (a := 1) (b := τ / -Δ) (d := 1) (a' := 1) (b' := -(τ / Δ)) (d' := 1) rfl
        (by rw [div_neg]) rfl]
  rw [hop]
  simp only [LinearMap.comp_apply, upperOp_apply, extZero_kirW, kerSum, extZero_upperOp,
    extZero_single, centralChar_one, one_mul, mul_one, div_one, zero_mul, zero_div,
    AddChar.map_zero_eq_one]
  simp only [Finset.mul_sum]
  refine (Fintype.sum_bijective (fun s => algebraMap k l u * s) (mulLeft_bijective₀ _ hu') _ _
    fun s => ?_).symm
  have hN : Algebra.norm k (algebraMap k l u * s) = (u : k) ^ 2 * Algebra.norm k s := by
    rw [map_mul, norm_algebraMap']
  have hT : Algebra.trace k l (algebraMap k l u * s) = u * Algebra.trace k l s :=
    trace_algebraMap_mul _ _
  have hF : frob k l (algebraMap k l u * s) = algebraMap k l u * frob k l s := by
    rw [map_mul, frob_algebraMap]
  have e1 : (u : k) ^ 2 * Algebra.norm k s / (u / Δ) = u * (Δ * Algebra.norm k s) := by
    field_simp
  simp only [hN, hT, hF, map_mul θ, e1]
  have hω : centralChar k θ Δ * centralChar k θ (u / Δ) = θ (algebraMap k l u) := by
    rw [← centralChar_mul, mul_div_cancel₀ _ hΔ]; rfl
  have hP : ψ (u * Algebra.trace k l s) * ψ (-(τ / Δ) * (u * (Δ * Algebra.norm k s))) =
      ψ (u * (Algebra.trace k l s - τ * Algebra.norm k s)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    field_simp
    ring
  by_cases h1 : Δ * Algebra.norm k s = 1
  · rw [ite_eq_left h1, ite_eq_left (by rw [h1, mul_one] : (u : k) * (Δ * Algebra.norm k s) = u),
      ← hP, ← hω, mul_inv]
    have h2 := centralChar_ne_zero θ hΔ
    have h3 := centralChar_ne_zero θ (div_ne_zero hu hΔ)
    field_simp
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (mul_left_cancel₀ hu (h.trans (mul_one _).symm)))]
    simp

/-- For a character nontrivial on the elements of norm `1`, the sum of `θ (σ s)⁻¹` over a fiber of the norm vanishes. -/
theorem sum_norm_fiber_eq_zero (hreg : ∃ u : l, Algebra.norm k u = 1 ∧ θ u ≠ 1) {Δ : k}
    (hΔ : Δ ≠ 0) :
    ∑ s : l, (if Δ * Algebra.norm k s = 1 then (θ (frob k l s))⁻¹ else 0) = 0 := by
  have h0 := sum_iota_eq_zero θ hreg (Pi.single (Units.mk0 Δ⁻¹ (inv_ne_zero hΔ)) 1)
  refine Eq.trans ?_ h0
  refine Fintype.sum_bijective (frob k l) (frob k l).bijective _ _ fun s => ?_
  rw [iota, extZero_single, Units.val_mk0, norm_frob]
  by_cases h : Δ * Algebra.norm k s = 1
  · rw [ite_eq_left h, ite_eq_left (eq_inv_of_mul_eq_one_right h), mul_one]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h', mul_inv_cancel₀ hΔ])), mul_zero]

/-- The trace of the operator of `!![0, 1; -Δ, τ]`. -/
theorem trace_opM_ellip (hψ : ψ ≠ 1) (hreg : ∃ u : l, Algebra.norm k u = 1 ∧ θ u ≠ 1) {Δ : k}
    (hΔ : Δ ≠ 0) (τ : k) :
    LinearMap.trace ℂ (kˣ → ℂ) (opM θ ψ !![0, 1; -Δ, τ]) =
      -∑ s : l, if Δ * Algebra.norm k s = 1 ∧ Algebra.trace k l s = τ * Algebra.norm k s then
        (θ (frob k l s))⁻¹ else 0 := by
  rw [trace_eq_sum]
  simp only [opM_ellip_single θ hΔ τ]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have key : ∀ s : l, ∑ u : kˣ, (if Δ * Algebra.norm k s = 1 then
      ψ (u * (Algebra.trace k l s - τ * Algebra.norm k s)) * (θ (frob k l s))⁻¹ else 0) =
      (Fintype.card k : ℂ) * (if Δ * Algebra.norm k s = 1 ∧
        Algebra.trace k l s = τ * Algebra.norm k s then (θ (frob k l s))⁻¹ else 0) -
      (if Δ * Algebra.norm k s = 1 then (θ (frob k l s))⁻¹ else 0) := by
    intro s
    by_cases h1 : Δ * Algebra.norm k s = 1
    · simp only [h1, ↓reduceIte, true_and]
      rw [← Finset.sum_mul, sum_psi_units hψ]
      by_cases h2 : Algebra.trace k l s = τ * Algebra.norm k s
      · rw [ite_eq_left (sub_eq_zero.2 h2), ite_eq_left h2]; ring
      · rw [ite_eq_right (fun h => h2 (sub_eq_zero.1 h)), ite_eq_right h2]; ring
    · simp [h1]
  rw [Finset.sum_congr rfl fun s _ => key s, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_norm_fiber_eq_zero θ hreg hΔ, sub_zero]
  rw [neg_mul, inv_mul_cancel_left₀ (card_k_ne_zero (k := k))]

/-- The solutions of `N r * N s = 1` and `tr s = tr r * N s` are `r⁻¹` and `(σ r)⁻¹`. -/
theorem ellip_roots {r : l} (hr : r ≠ 0) (s : l) :
    (Algebra.norm k r * Algebra.norm k s = 1 ∧
      Algebra.trace k l s = Algebra.trace k l r * Algebra.norm k s) ↔
      s = r⁻¹ ∨ s = (frob k l r)⁻¹ := by
  have hσr : frob k l r ≠ 0 := frob_ne_zero (k := k) hr
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := congrArg (algebraMap k l) h1
    have h2' := congrArg (algebraMap k l) h2
    rw [map_mul, map_one, algebraMap_norm, algebraMap_norm] at h1'
    rw [map_mul, algebraMap_trace, algebraMap_trace, algebraMap_norm] at h2'
    have key : (r * s - 1) * (frob k l r * s - 1) = 0 := by
      linear_combination (r * frob k l r * s) * h2' + ((r + frob k l r) * s - 1) * h1'
    rcases mul_eq_zero.1 key with h | h
    · exact Or.inl (eq_inv_of_mul_eq_one_right (sub_eq_zero.1 h))
    · exact Or.inr (eq_inv_of_mul_eq_one_right (sub_eq_zero.1 h))
  · have hinv : ∀ t : l, t ≠ 0 → Algebra.norm k t = Algebra.norm k r →
        Algebra.trace k l t = Algebra.trace k l r →
        (Algebra.norm k r * Algebra.norm k t⁻¹ = 1 ∧
          Algebra.trace k l t⁻¹ = Algebra.trace k l r * Algebra.norm k t⁻¹) := by
      intro t ht hN hT
      rw [← hN, ← hT, ← map_mul, mul_inv_cancel₀ ht, map_one]
      refine ⟨rfl, (algebraMap k l).injective ?_⟩
      rw [map_mul, algebraMap_trace, algebraMap_trace, algebraMap_norm, map_inv₀]
      have := frob_ne_zero (k := k) ht
      field_simp
      ring
    rintro (rfl | rfl)
    · exact hinv r hr rfl rfl
    · exact hinv _ hσr (norm_frob r) (trace_frob r)

/-- The sum of `θ (σ s)⁻¹` over the roots `r⁻¹` and `(σ r)⁻¹`. -/
theorem sum_ellip_roots {r : l} (hr : r ≠ 0) :
    ∑ s : l, (if Algebra.norm k r * Algebra.norm k s = 1 ∧
      Algebra.trace k l s = Algebra.trace k l r * Algebra.norm k s then
        (θ (frob k l s))⁻¹ else 0) =
      if frob k l r = r then θ r else θ r + θ (frob k l r) := by
  rw [← Finset.sum_filter]
  have hS : univ.filter (fun s : l => Algebra.norm k r * Algebra.norm k s = 1 ∧
      Algebra.trace k l s = Algebra.trace k l r * Algebra.norm k s) =
      {r⁻¹, (frob k l r)⁻¹} := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact ellip_roots hr s
  rw [hS]
  have e1 : (θ (frob k l r⁻¹))⁻¹ = θ (frob k l r) := by rw [map_inv₀, theta_inv, inv_inv]
  have e2 : (θ (frob k l (frob k l r)⁻¹))⁻¹ = θ r := by
    rw [map_inv₀, frob_frob, theta_inv, inv_inv]
  split_ifs with h
  · rw [h, Finset.pair_eq_singleton, Finset.sum_singleton, e1, h]
  · rw [Finset.sum_pair (fun e => h (inv_injective e).symm), e1, e2, add_comm]

/-- The trace of the operator of `!![0, 1; -N r, tr r]` is `-(θ r + θ (σ r))`, or `-θ r` when `σ r = r`. -/
theorem trace_opM_ellip_eq (hψ : ψ ≠ 1) (hreg : ∃ u : l, Algebra.norm k u = 1 ∧ θ u ≠ 1)
    {r : l} (hr : r ≠ 0) :
    LinearMap.trace ℂ (kˣ → ℂ) (opM θ ψ !![0, 1; -Algebra.norm k r, Algebra.trace k l r]) =
      -(if frob k l r = r then θ r else θ r + θ (frob k l r)) := by
  rw [trace_opM_ellip θ hψ hreg ((norm_eq_zero_iff (k := k) r).not.2 hr), sum_ellip_roots θ hr]

end Trace

section Twist

variable (χ : MulChar k ℂ)

/-- A multiplicative character of `k` does not vanish on nonzero elements. -/
theorem chi_ne_zero {a : k} (ha : a ≠ 0) : χ a ≠ 0 := by
  intro h
  have h1 := map_mul χ a a⁻¹
  rw [mul_inv_cancel₀ ha, map_one, h, zero_mul] at h1
  exact one_ne_zero h1

/-- A multiplicative character of `k` sends inverses to inverses. -/
theorem chi_inv (a : k) : χ a⁻¹ = (χ a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [inv_zero, MulChar.map_zero, inv_zero]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, inv_mul_cancel₀ ha, map_one]

/-- Multiplication by `χ⁻¹`, as a linear map on functions on `kˣ`. -/
noncomputable def mulChi : (kˣ → ℂ) →ₗ[ℂ] (kˣ → ℂ) where
  toFun f u := (χ u)⁻¹ * f u
  map_add' f g := by ext u; simp only [Pi.add_apply]; ring
  map_smul' c f := by ext u; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Evaluation of `mulChi`. -/
theorem mulChi_apply (f : kˣ → ℂ) (u : kˣ) : mulChi χ f u = (χ u)⁻¹ * f u := rfl

/-- The extension by zero of `mulChi χ f`. -/
theorem extZero_mulChi (f : kˣ → ℂ) (a : k) : extZero (mulChi χ f) a = (χ a)⁻¹ * extZero f a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [extZero_zero, extZero_zero, mul_zero]
  · rw [show a = ((Units.mk0 a ha : kˣ) : k) from rfl, extZero_units, extZero_units, mulChi_apply]

/-- Multiplication by `χ⁻¹` as a linear equivalence. -/
noncomputable def mulChiEquiv : (kˣ → ℂ) ≃ₗ[ℂ] (kˣ → ℂ) where
  __ := mulChi χ
  invFun f u := χ u * f u
  left_inv f := funext fun u => by
    change χ u * ((χ u)⁻¹ * f u) = f u
    rw [← mul_assoc, mul_inv_cancel₀ (chi_ne_zero χ u.ne_zero), one_mul]
  right_inv f := funext fun u => by
    change (χ u)⁻¹ * (χ u * f u) = f u
    rw [← mul_assoc, inv_mul_cancel₀ (chi_ne_zero χ u.ne_zero), one_mul]

variable (θ θ₂ : MulChar l ℂ) (ψ : AddChar k ℂ)

/-- The central character of `θ · (χ ∘ N)` is `ω_θ · χ²`. -/
theorem centralChar_twist (h : ∀ x, θ₂ x = θ x * χ (Algebra.norm k x)) (a : k) :
    centralChar k θ₂ a = centralChar k θ a * χ a ^ 2 := by
  rw [centralChar, centralChar, h, norm_algebraMap', map_pow]

/-- Twisting intertwines the operators of an upper triangular matrix, up to the factor `χ (α δ)`. -/
theorem mulChi_upperOp (h : ∀ x, θ₂ x = θ x * χ (Algebra.norm k x)) {α δ : k} (hα : α ≠ 0)
    (hδ : δ ≠ 0) (β : k) (f : kˣ → ℂ) :
    mulChi χ (upperOp θ₂ ψ α β δ f) = χ (α * δ) • upperOp θ ψ α β δ (mulChi χ f) := by
  funext u
  simp only [Pi.smul_apply, smul_eq_mul, mulChi_apply, upperOp_apply, extZero_mulChi,
    centralChar_twist χ θ θ₂ h]
  have hu := chi_ne_zero χ u.ne_zero
  have hα' := chi_ne_zero χ hα
  have hδ' := chi_ne_zero χ hδ
  rw [show χ (α * u / δ) = χ α * χ u * (χ δ)⁻¹ by rw [div_eq_mul_inv, map_mul, map_mul, chi_inv],
    map_mul χ α δ]
  field_simp

/-- Twisting intertwines the Weyl element operators. -/
theorem mulChi_kirW (h : ∀ x, θ₂ x = θ x * χ (Algebra.norm k x)) (f : kˣ → ℂ) :
    mulChi χ (kirW θ₂ ψ f) = kirW θ ψ (mulChi χ f) := by
  funext u
  simp only [mulChi_apply, kirW_apply, kerSum, extZero_mulChi, centralChar_twist χ θ θ₂ h, h,
    norm_frob, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hu := chi_ne_zero χ u.ne_zero
  rw [div_eq_mul_inv, map_mul, chi_inv, mul_inv, mul_inv, inv_inv]
  field_simp

/-- Twisting intertwines the operators `opE`, up to the factor `χ (a d - b c)`. -/
theorem mulChi_opE (h : ∀ x, θ₂ x = θ x * χ (Algebra.norm k x)) {a b c d : k}
    (hΔ : a * d - b * c ≠ 0) (f : kˣ → ℂ) :
    mulChi χ (opE θ₂ ψ a b c d f) = χ (a * d - b * c) • opE θ ψ a b c d (mulChi χ f) := by
  rcases eq_or_ne c 0 with rfl | hc
  · have ha : a ≠ 0 := by rintro rfl; simp at hΔ
    have hd : d ≠ 0 := by rintro rfl; simp at hΔ
    rw [opE, opE, ite_eq_left rfl, ite_eq_left rfl, mulChi_upperOp χ θ θ₂ ψ h ha hd, mul_zero,
      sub_zero]
  · rw [opE, opE, ite_eq_right hc, ite_eq_right hc]
    simp only [LinearMap.comp_apply]
    rw [mulChi_upperOp χ θ θ₂ ψ h (div_ne_zero (neg_ne_zero.2 hΔ) hc) (neg_ne_zero.2 hc),
      mulChi_kirW χ θ θ₂ ψ h, mulChi_upperOp χ θ θ₂ ψ h one_ne_zero one_ne_zero, mul_one,
      map_one, one_smul]
    congr 2
    field_simp

/-- Twisting intertwines the operators `opM`, up to the factor `χ (det M)`. -/
theorem mulChi_opM (h : ∀ x, θ₂ x = θ x * χ (Algebra.norm k x)) {M : Matrix (Fin 2) (Fin 2) k}
    (hM : M.det ≠ 0) (f : kˣ → ℂ) :
    mulChi χ (opM θ₂ ψ M f) = χ M.det • opM θ ψ M (mulChi χ f) := by
  rw [Matrix.det_fin_two] at hM ⊢
  exact mulChi_opE χ θ θ₂ ψ h hM f

end Twist

section Dual

/-- The pairing `∑ u, f u * h (-u)` on functions on `kˣ`. -/
noncomputable def pairB (f h : kˣ → ℂ) : ℂ := ∑ u : kˣ, f u * h (-u)

/-- The pairing `pairB` as a linear map into the dual space. -/
noncomputable def pairBLin : (kˣ → ℂ) →ₗ[ℂ] Module.Dual ℂ (kˣ → ℂ) :=
  LinearMap.mk₂ ℂ pairB
    (fun f₁ f₂ h => by simp only [pairB, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c f h => by simp only [pairB, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun f h₁ h₂ => by simp only [pairB, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c f h => by
      simp only [pairB, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

/-- Evaluation of `pairBLin`. -/
theorem pairBLin_apply (f h : kˣ → ℂ) : pairBLin f h = pairB f h := rfl

/-- The pairing `pairB` is nondegenerate. -/
theorem pairBLin_injective : Function.Injective (pairBLin (k := k)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  funext u
  have h1 := LinearMap.congr_fun hf (Pi.single (-u) 1)
  rw [pairBLin_apply, LinearMap.zero_apply, pairB, Finset.sum_eq_single u] at h1
  · simpa using h1
  · intro v _ hv
    simp [hv]
  · simp

/-- All nonzero fibers of the norm `l → k` have the same number of elements. -/
theorem card_norm_fiber {a : k} (ha : a ≠ 0) :
    (univ.filter fun x : l => Algebra.norm k x = a).card =
      (univ.filter fun x : l => Algebra.norm k x = 1).card := by
  obtain ⟨x0, hx0⟩ := FiniteField.norm_surjective k l a
  have h0 : x0 ≠ 0 := by
    rintro rfl
    exact ha (by rw [← hx0, (norm_eq_zero_iff (k := k) (0 : l)).2 rfl])
  refine Finset.card_nbij' (fun x => x0⁻¹ * x) (fun y => x0 * y) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
    rw [map_mul, norm_inv', hx0, hx, inv_mul_cancel₀ ha]
  · intro y hy
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hy ⊢
    rw [map_mul, hx0, hy, mul_one]
  · intro x _
    simp only
    rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  · intro y _
    simp only
    rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]

variable (k l) in
/-- The number of elements of norm `1` in `l`, as a complex number. -/
noncomputable def cNorm : ℂ := ((univ.filter fun x : l => Algebra.norm k x = 1).card : ℂ)

/-- The number of elements of norm `1` is nonzero. -/
theorem cNorm_ne_zero : cNorm k l ≠ 0 :=
  Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨1, by simp⟩)

/-- A sum over `l` of a function of the norm, vanishing at `0`, is a multiple of the sum over `k`. -/
theorem sum_norm_comp (G : k → ℂ) (hG : G 0 = 0) :
    ∑ x : l, G (Algebra.norm k x) = cNorm k l * ∑ a : k, G a := by
  rw [← Finset.sum_fiberwise univ (Algebra.norm k) (fun x : l => G (Algebra.norm k x)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => G a) fun x hx => by rw [(mem_filter.1 hx).2],
    Finset.sum_const, nsmul_eq_mul]
  rcases eq_or_ne a 0 with rfl | ha
  · rw [hG, mul_zero, mul_zero]
  · rw [card_norm_fiber ha, cNorm]

variable (θ θ' : MulChar l ℂ) (ψ : AddChar k ℂ)

/-- The product of the embeddings for `θ⁻¹` and `θ` only depends on the norm. -/
theorem iota_mul_iota (h : ∀ x, θ' x = (θ x)⁻¹) (f g : kˣ → ℂ) (x : l) :
    iota θ' f x * iota θ g x = extZero f (Algebra.norm k x) * extZero g (Algebra.norm k x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [iota, iota, (norm_eq_zero_iff (k := k) (0 : l)).2 rfl, extZero_zero, extZero_zero]
    ring
  · rw [iota, iota, h, inv_inv]
    have := theta_ne_zero θ hx
    field_simp

/-- The pairing of the embeddings for `θ⁻¹` and `θ` is a multiple of the pairing on `kˣ`. -/
theorem sum_iota_mul (h : ∀ x, θ' x = (θ x)⁻¹) (f g : kˣ → ℂ) :
    ∑ x : l, iota θ' f x * iota θ g x = cNorm k l * ∑ u : kˣ, f u * g u := by
  simp only [iota_mul_iota θ θ' h]
  refine (sum_norm_comp (fun a => extZero f a * extZero g a) (by rw [extZero_zero, zero_mul])).trans ?_
  congr 1
  have := sum_units_eq (fun a => extZero f a * extZero g a)
  rw [extZero_zero, zero_mul, sub_zero] at this
  rw [← this]
  simp only [extZero_units]

/-- The Fourier transform on `l` is symmetric for the pairing `∑ x, Φ x * Ξ x`. -/
theorem sum_fourier_mul (Φ Ξ : l → ℂ) :
    ∑ x, fourier ψ Φ x * Ξ x = ∑ y, Φ y * fourier ψ Ξ y := by
  simp only [fourier, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [trace_mul_frob x y]
  ring

/-- The pairing of two Fourier transforms on `l`. -/
theorem sum_fourier_mul_fourier (hψ : ψ ≠ 1) (Φ Ξ : l → ℂ) :
    ∑ x, fourier ψ Φ x * fourier ψ Ξ x = ∑ y, Φ y * Ξ (-y) := by
  rw [sum_fourier_mul]
  simp only [fourier_fourier hψ]

/-- The Weyl element operators for `θ⁻¹` and `θ` multiply the pairing `∑ u, f u * g u` by `θ (-1)`. -/
theorem sum_kirW_mul_kirW (hψ : ψ ≠ 1) (h : ∀ x, θ' x = (θ x)⁻¹)
    (hreg : ∃ u : l, Algebra.norm k u = 1 ∧ θ u ≠ 1)
    (hreg' : ∃ u : l, Algebra.norm k u = 1 ∧ θ' u ≠ 1) (f g : kˣ → ℂ) :
    ∑ u : kˣ, kirW θ' ψ f u * kirW θ ψ g u = θ (-1) * ∑ u : kˣ, f u * g u := by
  apply mul_left_cancel₀ (cNorm_ne_zero (k := k) (l := l))
  rw [← sum_iota_mul θ θ' h (kirW θ' ψ f) (kirW θ ψ g), iota_kirW θ' ψ hreg', iota_kirW θ ψ hreg,
    sum_fourier_mul_fourier ψ hψ,
    show cNorm k l * (θ (-1) * ∑ u, f u * g u) = θ (-1) * (cNorm k l * ∑ u, f u * g u) by ring,
    ← sum_iota_mul θ θ' h f g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [iota_neg]
  ring

/-- Extension by zero commutes with negation. -/
theorem extZero_neg (g : kˣ → ℂ) (a : k) : extZero g (-a) = extZero (fun u => g (-u)) a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [neg_zero, extZero_zero, extZero_zero]
  · rw [show -a = ((-(Units.mk0 a ha) : kˣ) : k) by rw [Units.val_neg, Units.val_mk0],
      extZero_units]
    exact (extZero_units (fun u => g (-u)) (Units.mk0 a ha)).symm

/-- The Weyl element operator commutes with negation, up to the sign `θ (-1)`. -/
theorem kirW_neg (g : kˣ → ℂ) (v : kˣ) :
    kirW θ ψ g (-v) = θ (-1) * kirW θ ψ (fun u => g (-u)) v := by
  rw [kirW_apply, kirW_apply, Units.val_neg,
    show centralChar k θ (-(v : k)) = θ (-1) * centralChar k θ v by
      rw [neg_eq_neg_one_mul, centralChar_mul, centralChar_neg_one], kerSum, kerSum]
  simp only [div_neg, extZero_neg]
  ring

/-- The Weyl element operators for `θ⁻¹` and `θ` preserve the pairing `pairB`. -/
theorem pairB_kirW (hψ : ψ ≠ 1) (h : ∀ x, θ' x = (θ x)⁻¹)
    (hreg : ∃ u : l, Algebra.norm k u = 1 ∧ θ u ≠ 1)
    (hreg' : ∃ u : l, Algebra.norm k u = 1 ∧ θ' u ≠ 1) (f g : kˣ → ℂ) :
    pairB (kirW θ' ψ f) (kirW θ ψ g) = pairB f g := by
  have e : pairB (kirW θ' ψ f) (kirW θ ψ g) =
      θ (-1) * ∑ u, kirW θ' ψ f u * kirW θ ψ (fun v => g (-v)) u := by
    rw [pairB, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [kirW_neg]; ring
  rw [e, sum_kirW_mul_kirW θ θ' ψ hψ h hreg hreg', ← mul_assoc, theta_neg_one_mul_self, one_mul]
  rfl

/-- The upper triangular operators for `θ⁻¹` and `θ` preserve the pairing `pairB`. -/
theorem pairB_upperOp (h : ∀ x, θ' x = (θ x)⁻¹) {α δ : k} (hα : α ≠ 0) (hδ : δ ≠ 0) (β : k)
    (f g : kˣ → ℂ) : pairB (upperOp θ' ψ α β δ f) (upperOp θ ψ α β δ g) = pairB f g := by
  have hω : centralChar k θ' δ * centralChar k θ δ = 1 := by
    rw [centralChar, centralChar, h]
    exact inv_mul_cancel₀ (centralChar_ne_zero θ hδ)
  obtain ⟨c, hc⟩ : ∃ c : kˣ, (c : k) = α / δ := ⟨Units.mk0 _ (div_ne_zero hα hδ), rfl⟩
  rw [pairB, pairB]
  refine Fintype.sum_bijective (fun u => c * u) (Group.mulLeft_bijective c) _ _ fun u => ?_
  rw [upperOp_apply, upperOp_apply, Units.val_neg]
  have e1 : α * (u : k) / δ = ((c * u : kˣ) : k) := by rw [Units.val_mul, hc]; ring
  have e2 : α * -(u : k) / δ = ((-(c * u) : kˣ) : k) := by rw [Units.val_neg, ← e1]; ring
  have e3 : ψ (β * u / δ) * ψ (β * -(u : k) / δ) = 1 := by
    rw [← AddChar.map_add_eq_mul, show β * (u : k) / δ + β * -(u : k) / δ = 0 by ring,
      AddChar.map_zero_eq_one]
  rw [e1, e2, extZero_units, extZero_units]
  linear_combination (f (c * u) * g (-(c * u)) * (ψ (β * u / δ) * ψ (β * -(u : k) / δ))) * hω +
    f (c * u) * g (-(c * u)) * e3

/-- The operators `opE` for `θ⁻¹` and `θ` preserve the pairing `pairB`. -/
theorem pairB_opE (hψ : ψ ≠ 1) (h : ∀ x, θ' x = (θ x)⁻¹)
    (hreg : ∃ u : l, Algebra.norm k u = 1 ∧ θ u ≠ 1)
    (hreg' : ∃ u : l, Algebra.norm k u = 1 ∧ θ' u ≠ 1) {a b c d : k} (hΔ : a * d - b * c ≠ 0)
    (f g : kˣ → ℂ) : pairB (opE θ' ψ a b c d f) (opE θ ψ a b c d g) = pairB f g := by
  rcases eq_or_ne c 0 with rfl | hc
  · have ha : a ≠ 0 := by rintro rfl; simp at hΔ
    have hd : d ≠ 0 := by rintro rfl; simp at hΔ
    rw [opE, opE, ite_eq_left rfl, ite_eq_left rfl]
    exact pairB_upperOp θ θ' ψ h ha hd b f g
  · rw [opE, opE, ite_eq_right hc, ite_eq_right hc]
    simp only [LinearMap.comp_apply]
    rw [pairB_upperOp θ θ' ψ h (div_ne_zero (neg_ne_zero.2 hΔ) hc) (neg_ne_zero.2 hc),
      pairB_kirW θ θ' ψ hψ h hreg hreg', pairB_upperOp θ θ' ψ h one_ne_zero one_ne_zero]

/-- The operators `opM` for `θ⁻¹` and `θ` preserve the pairing `pairB`. -/
theorem pairB_opM (hψ : ψ ≠ 1) (h : ∀ x, θ' x = (θ x)⁻¹)
    (hreg : ∃ u : l, Algebra.norm k u = 1 ∧ θ u ≠ 1)
    (hreg' : ∃ u : l, Algebra.norm k u = 1 ∧ θ' u ≠ 1) {M : Matrix (Fin 2) (Fin 2) k}
    (hM : M.det ≠ 0) (f g : kˣ → ℂ) : pairB (opM θ' ψ M f) (opM θ ψ M g) = pairB f g := by
  rw [Matrix.det_fin_two] at hM
  exact pairB_opE θ θ' ψ hψ h hreg hreg' hM f g

end Dual

section Public

/-- Evaluation of the Frobenius conjugate of a character. -/
theorem ofUnitHom_comp_frobUnits (θ : lˣ →* ℂˣ) (x : l) :
    MulChar.ofUnitHom (θ.comp (frobUnits k l)) x = MulChar.ofUnitHom θ (frob k l x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [MulChar.map_zero, show frob k l (0 : l) = 0 from map_zero _, MulChar.map_zero]
  · rw [show x = ((Units.mk0 x hx : lˣ) : l) from rfl, ← coe_frobUnits, MulChar.ofUnitHom_coe,
      MulChar.ofUnitHom_coe]
    rfl

/-- The Frobenius automorphism of `lˣ` is an involution. -/
theorem frobUnits_comp_frobUnits : (frobUnits k l).comp (frobUnits k l) = MonoidHom.id lˣ :=
  MonoidHom.ext fun x => Units.ext (frob_frob (k := k) (x : l))

/-- The Frobenius conjugate `θ ∘ σ` of a regular character `θ` is regular. -/
theorem IsRegular.comp_frob {θ : lˣ →* ℂˣ} (hθ : IsRegular k θ) :
    IsRegular k (θ.comp (frobUnits k l)) := by
  intro h
  apply hθ
  rw [MonoidHom.comp_assoc, frobUnits_comp_frobUnits, MonoidHom.comp_id] at h
  exact h.symm

/-- The cuspidal representations attached to `θ` and to `θ ∘ σ` are equal. -/
theorem cuspidalRep_comp_frob {θ : lˣ →* ℂˣ} (hθ : IsRegular k θ)
    (hθ' : IsRegular k (θ.comp (frobUnits k l))) :
    cuspidalRep (θ.comp (frobUnits k l)) hθ' = cuspidalRep θ hθ := by
  refine MonoidHom.ext fun g => ?_
  rw [cuspidalRep, cuspidalRep, kirRep_apply, kirRep_apply,
    opM_frob _ _ _ (ofUnitHom_comp_frobUnits θ)]

/-- The matrix `!![0, 1; -N r, tr r]`. Its eigenvalues are `r` and `σ r`. -/
noncomputable def ellip (r : lˣ) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; -Algebra.norm k (r : l), Algebra.trace k l r]
    (by
      rw [Matrix.det_fin_two_of, zero_mul, one_mul, zero_sub, neg_neg]
      exact (norm_eq_zero_iff (k := k) (r : l)).not.2 r.ne_zero)

/-- The character of `cuspidalRep θ` at `ellip r` is `-(θ r + θ (σ r))`, or `-θ r` when `σ r = r`. -/
theorem character_cuspidalRep_ellip {θ : lˣ →* ℂˣ} (hθ : IsRegular k θ) (r : lˣ) :
    (cuspidalRep θ hθ).character (ellip r) =
      -(if frob k l r = r then (θ r : ℂ) else θ r + θ (frobUnits k l r)) := by
  change LinearMap.trace ℂ (kˣ → ℂ) (opM (MulChar.ofUnitHom θ) psi0
    !![0, 1; -Algebra.norm k (r : l), Algebra.trace k l r]) = _
  rw [trace_opM_ellip_eq _ psi0_ne_one (exists_norm_one_of_isRegular hθ) r.ne_zero,
    ← coe_frobUnits, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]

/-- Two different characters of `lˣ` are orthogonal. -/
theorem sum_mul_inv_eq_zero {φ φ' : lˣ →* ℂˣ} (h : φ ≠ φ') :
    ∑ x : lˣ, (φ x : ℂ) * ((φ' x : ℂ))⁻¹ = 0 := by
  have hne : (Units.coeHom ℂ).comp (φ * φ'⁻¹) ≠ 1 := by
    intro h1
    apply h
    refine MonoidHom.ext fun x => Units.ext ?_
    have h2 := DFunLike.congr_fun h1 x
    simp only [MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.mul_apply,
      MonoidHom.inv_apply, Units.val_mul, MonoidHom.one_apply, Units.val_inv_eq_inv_val] at h2
    exact (mul_inv_eq_one₀ (φ' x).ne_zero).1 h2
  have := sum_hom_units_eq_zero _ hne
  simp only [MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.mul_apply,
    MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val] at this
  exact this

/-- If `θ + θ ∘ σ = θ' + θ' ∘ σ` for a regular character `θ`, then `θ' = θ` or `θ' = θ ∘ σ`. This is the linear independence of characters. -/
theorem eq_or_eq_of_add_eq {θ θ' : lˣ →* ℂˣ} (hθ : IsRegular k θ)
    (h : ∀ x : lˣ, (θ x : ℂ) + θ (frobUnits k l x) = θ' x + θ' (frobUnits k l x)) :
    θ' = θ ∨ θ' = θ.comp (frobUnits k l) := by
  by_contra hne
  push Not at hne
  have h1 : θ.comp (frobUnits k l) ≠ θ := fun e => hθ e.symm
  have h3 : θ'.comp (frobUnits k l) ≠ θ := by
    intro e
    apply hne.2
    rw [← e, MonoidHom.comp_assoc, frobUnits_comp_frobUnits, MonoidHom.comp_id]
  have hsum : ∑ x : lˣ, ((θ x : ℂ) + θ (frobUnits k l x) - θ' x - θ' (frobUnits k l x)) *
      ((θ x : ℂ))⁻¹ = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [h x]; ring
  have hexp : ∑ x : lˣ, ((θ x : ℂ) + θ (frobUnits k l x) - θ' x - θ' (frobUnits k l x)) *
      ((θ x : ℂ))⁻¹ = ∑ _x : lˣ, (1 : ℂ) +
        ∑ x : lˣ, ((θ.comp (frobUnits k l)) x : ℂ) * ((θ x : ℂ))⁻¹ -
        ∑ x : lˣ, (θ' x : ℂ) * ((θ x : ℂ))⁻¹ -
        ∑ x : lˣ, ((θ'.comp (frobUnits k l)) x : ℂ) * ((θ x : ℂ))⁻¹ := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := (θ x).ne_zero
    simp only [MonoidHom.comp_apply]
    field_simp
  rw [hexp, sum_mul_inv_eq_zero h1, sum_mul_inv_eq_zero hne.1, sum_mul_inv_eq_zero h3] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sub_zero,
    add_zero] at hsum
  exact Fintype.card_ne_zero (Nat.cast_eq_zero.1 hsum)

/-- **Isomorphism classes.** For regular characters `θ` and `θ'`, the representations `cuspidalRep θ` and `cuspidalRep θ'` are isomorphic if and only if `θ' = θ` or `θ' = θ ∘ σ`. -/
theorem cuspidalRep_equiv_iff {θ θ' : lˣ →* ℂˣ} (hθ : IsRegular k θ) (hθ' : IsRegular k θ') :
    Nonempty ((cuspidalRep θ hθ).Equiv (cuspidalRep θ' hθ')) ↔
      θ' = θ ∨ θ' = θ.comp (frobUnits k l) := by
  constructor
  · rintro ⟨e⟩
    refine eq_or_eq_of_add_eq hθ fun x => ?_
    have h := congr_fun (Representation.char_iso e) (ellip x)
    rw [character_cuspidalRep_ellip, character_cuspidalRep_ellip, neg_inj] at h
    by_cases hx : frob k l x = x
    · have hx' : frobUnits k l x = x := Units.ext hx
      rw [ite_eq_left hx, ite_eq_left hx] at h
      rw [hx', h]
    · rw [ite_eq_right hx, ite_eq_right hx] at h
      exact h
  · rintro (rfl | rfl)
    · exact ⟨Representation.Equiv.refl _⟩
    · rw [cuspidalRep_comp_frob hθ hθ']
      exact ⟨Representation.Equiv.refl _⟩

variable (k l) in
/-- The norm map `lˣ →* kˣ`. -/
noncomputable def normUnits : lˣ →* kˣ := Units.map (Algebra.norm k : l →* k)

omit hl in
/-- The value of `normUnits` is the norm. -/
theorem coe_normUnits (x : lˣ) : ((normUnits k l x : kˣ) : k) = Algebra.norm k (x : l) := rfl

/-- The norm is invariant under the Frobenius automorphism. -/
theorem normUnits_comp_frobUnits : (normUnits k l).comp (frobUnits k l) = normUnits k l :=
  MonoidHom.ext fun x => Units.ext (norm_frob (k := k) (x : l))

/-- The twist of a representation of `GL (Fin 2) k` by the character `χ ∘ det`. -/
noncomputable def detTwist {W : Type*} [AddCommMonoid W] [Module ℂ W] (χ : kˣ →* ℂˣ)
    (ρ : Representation ℂ (GL (Fin 2) k) W) : Representation ℂ (GL (Fin 2) k) W where
  toFun g := (χ (Matrix.GeneralLinearGroup.det g) : ℂ) • ρ g
  map_one' := by simp
  map_mul' g h := by simp only [map_mul, Units.val_mul, smul_mul_smul_comm]

/-- Evaluation of `detTwist`. -/
theorem detTwist_apply {W : Type*} [AddCommMonoid W] [Module ℂ W] (χ : kˣ →* ℂˣ)
    (ρ : Representation ℂ (GL (Fin 2) k) W) (g : GL (Fin 2) k) :
    detTwist χ ρ g = (χ (Matrix.GeneralLinearGroup.det g) : ℂ) • ρ g := rfl

/-- The twist `θ · (χ ∘ N)` of a regular character `θ` is regular. -/
theorem IsRegular.mul_comp_norm {θ : lˣ →* ℂˣ} (hθ : IsRegular k θ) (χ : kˣ →* ℂˣ) :
    IsRegular k (θ * χ.comp (normUnits k l)) := by
  intro h
  apply hθ
  rw [MonoidHom.mul_comp, MonoidHom.comp_assoc, normUnits_comp_frobUnits] at h
  exact mul_right_cancel h

/-- Evaluation of the twisted character `θ · (χ ∘ N)` on `l`. -/
theorem ofUnitHom_mul_comp_norm (θ : lˣ →* ℂˣ) (χ : kˣ →* ℂˣ) (x : l) :
    MulChar.ofUnitHom (θ * χ.comp (normUnits k l)) x =
      MulChar.ofUnitHom θ x * MulChar.ofUnitHom χ (Algebra.norm k x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [MulChar.map_zero, MulChar.map_zero, zero_mul]
  · rw [show x = ((Units.mk0 x hx : lˣ) : l) from rfl, ← coe_normUnits, MulChar.ofUnitHom_coe,
      MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe, MonoidHom.mul_apply, Units.val_mul]
    rfl

/-- **Twisting.** For a regular character `θ` of `lˣ` and a character `χ` of `kˣ`, the twist of `cuspidalRep θ` by `χ ∘ det` is isomorphic to `cuspidalRep (θ · (χ ∘ N))`. -/
theorem cuspidalRep_twist {θ : lˣ →* ℂˣ} (hθ : IsRegular k θ) (χ : kˣ →* ℂˣ) :
    Nonempty ((cuspidalRep (θ * χ.comp (normUnits k l)) (hθ.mul_comp_norm χ)).Equiv
      (detTwist χ (cuspidalRep θ hθ))) := by
  refine ⟨Representation.Equiv.mk (mulChiEquiv (MulChar.ofUnitHom χ)) fun g =>
    LinearMap.ext fun f => ?_⟩
  change mulChi _ (opM _ psi0 g f) =
    (χ (Matrix.GeneralLinearGroup.det g) : ℂ) • opM _ psi0 g (mulChi _ f)
  rw [mulChi_opM _ _ _ psi0 (ofUnitHom_mul_comp_norm θ χ) (det_ne_zero' g),
    ← Matrix.GeneralLinearGroup.val_det_apply, MulChar.ofUnitHom_coe]

/-- Evaluation of the inverse character `θ⁻¹` on `l`. -/
theorem ofUnitHom_inv (θ : lˣ →* ℂˣ) (x : l) :
    MulChar.ofUnitHom θ⁻¹ x = (MulChar.ofUnitHom θ x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [MulChar.map_zero, MulChar.map_zero, inv_zero]
  · rw [show x = ((Units.mk0 x hx : lˣ) : l) from rfl, MulChar.ofUnitHom_coe,
      MulChar.ofUnitHom_coe, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]

/-- The inverse of a regular character is regular. -/
theorem IsRegular.inv {θ : lˣ →* ℂˣ} (hθ : IsRegular k θ) : IsRegular k θ⁻¹ := by
  intro h
  apply hθ
  refine MonoidHom.ext fun x => ?_
  have := DFunLike.congr_fun h x
  simp only [MonoidHom.inv_apply, MonoidHom.comp_apply] at this ⊢
  exact inv_injective this

/-- **Contragredient.** For a regular character `θ`, the dual of `cuspidalRep θ` is isomorphic to `cuspidalRep θ⁻¹`. The isomorphism sends `f` to the functional `h ↦ ∑ u, f u * h (-u)`. -/
theorem cuspidalRep_dual {θ : lˣ →* ℂˣ} (hθ : IsRegular k θ) :
    Nonempty ((cuspidalRep θ⁻¹ hθ.inv).Equiv (cuspidalRep θ hθ).dual) := by
  have hfin : Module.finrank ℂ (kˣ → ℂ) = Module.finrank ℂ (Module.Dual ℂ (kˣ → ℂ)) :=
    (Subspace.dual_finrank_eq (K := ℂ) (V := kˣ → ℂ)).symm
  have hbij : Function.Bijective (pairBLin (k := k)) :=
    ⟨pairBLin_injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
      (f := pairBLin (k := k))).1 pairBLin_injective⟩
  have key : ∀ (g : GL (Fin 2) k) (f h : kˣ → ℂ),
      pairB (cuspidalRep θ⁻¹ hθ.inv g f) (cuspidalRep θ hθ g h) = pairB f h := fun g f h =>
    pairB_opM (MulChar.ofUnitHom θ) (MulChar.ofUnitHom θ⁻¹) psi0 psi0_ne_one (ofUnitHom_inv θ)
      (exists_norm_one_of_isRegular hθ) (exists_norm_one_of_isRegular hθ.inv) (det_ne_zero' g) f h
  refine ⟨Representation.Equiv.mk (LinearEquiv.ofBijective pairBLin hbij) fun g => ?_⟩
  refine LinearMap.ext fun f => LinearMap.ext fun h => ?_
  change pairB (cuspidalRep θ⁻¹ hθ.inv g f) h = pairB f (cuspidalRep θ hθ g⁻¹ h)
  rw [← key g f (cuspidalRep θ hθ g⁻¹ h), Representation.self_inv_apply]

end Public

end Langlands.FiniteGL2
