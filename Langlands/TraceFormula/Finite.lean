/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.TraceFormula.PreTrace
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Index

/-!
# The trace formula for a finite group

This file proves the trace formula for a finite group (corpus T7-01, spec 07.8), the teaching model of route R5. Let $\Gamma$ be a subgroup of a finite group $G$ and $f$ a function on $G$. The right regular operator $R(f)$ acts on the functions on $\Gamma \backslash G$ by $(R(f) \varphi)(x) = \sum_{y \in G} f(y) \varphi(x y)$. Its trace is a sum over the conjugacy classes of $\Gamma$:
$$\operatorname{tr} R(f) = \sum_{[\gamma]} \frac{1}{|\Gamma_\gamma|} \sum_{x \in G} f(x^{-1} \gamma x).$$
With the orbital integral $O_\gamma(f) = |G_\gamma|^{-1} \sum_{x \in G} f(x^{-1} \gamma x)$ and the volume $\operatorname{vol}(\Gamma_\gamma \backslash G_\gamma) = |G_\gamma| / |\Gamma_\gamma|$, this is the geometric side $\sum_{[\gamma]} \operatorname{vol}(\Gamma_\gamma \backslash G_\gamma) O_\gamma(f)$ of the Selberg trace formula.

## Main definitions

* `Langlands.TraceFormula.convKer`: the kernel $k_f(x, y) = f(x^{-1} y)$.
* `Langlands.TraceFormula.rightConv`: the operator $R(f)$ on the functions on $\Gamma \backslash G$.

## Main results

* `Langlands.TraceFormula.finsum_eq_finsum_orbits`: the sum of an invariant function is the sum over the orbits of the size of the orbit times the value.
* `Langlands.TraceFormula.trace_rightConv`: $\operatorname{tr} R(f) = \sum_{x \in \Gamma \backslash G} \sum_{\gamma \in \Gamma} f(x^{-1} \gamma x)$.
* `Langlands.TraceFormula.card_mul_trace_rightConv`: $|\Gamma| \operatorname{tr} R(f) = \sum_{x \in G} \sum_{\gamma \in \Gamma} f(x^{-1} \gamma x)$.
* `Langlands.TraceFormula.trace_rightConv_eq_sum_conjClasses`: the trace formula, as a sum over the conjugacy classes of $\Gamma$.

## Proof notes

$R(f)$ is the operator of the kernel $f(x^{-1} y)$, which is invariant under the left action of $\Gamma$. This action is free, so the pre-trace formula `Langlands.TraceFormula.trace_kerOp_of_free` gives the sum over the cosets. The function $x \mapsto \sum_\gamma f(x^{-1} \gamma x)$ is left $\Gamma$-invariant and each orbit has $|\Gamma|$ elements, which gives the sum over $G$. The function $\gamma \mapsto \sum_x f(x^{-1} \gamma x)$ is invariant under conjugation by $\Gamma$, and the class of $\gamma$ has $|\Gamma| / |\Gamma_\gamma|$ elements, which gives the sum over the classes.

## Still open

* The spectral side: $\operatorname{tr} R(f) = \sum_\pi m(\pi) \operatorname{tr} \pi(f)$, where $\pi$ runs over the irreducible representations of $G$ and $m(\pi)$ is the multiplicity of $\pi$ in the functions on $\Gamma \backslash G$.
* The Selberg trace formula for a cocompact discrete subgroup (T7-02).

## References

* A. Selberg, Harmonic analysis and discontinuous groups in weakly symmetric Riemannian spaces with applications to Dirichlet series, J. Indian Math. Soc. 20 (1956).
* J. Arthur, An introduction to the trace formula, Clay Math. Proc. 4 (2005), section 1.
* S. Gelbart, Lectures on the Arthur-Selberg trace formula, AMS University Lecture Series 9 (1996), lecture 1.
-/

namespace Langlands

namespace TraceFormula

open Function MulAction

universe u v

section Orbits

variable {H : Type u} {Y : Type v} [Group H] [MulAction H Y]

/-- The sum of an invariant function over a finite set is the sum over the orbits of the size of the orbit times the value at a point of the orbit. -/
theorem finsum_eq_finsum_orbits [Finite Y] {g : Y → ℂ} (hg : ∀ (h : H) (y : Y), g (h • y) = g y) :
    ∑ᶠ y, g y = ∑ᶠ q : orbitRel.Quotient H Y, (Nat.card (orbit H q.out) : ℂ) * g q.out := by
  classical
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite (orbitRel.Quotient H Y)
  rw [← finsum_comp_equiv (selfEquivSigmaOrbits H Y).symm, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hc : ∀ y : orbit H q.out, g ((selfEquivSigmaOrbits H Y).symm ⟨q, y⟩) = g q.out := by
    rintro ⟨y, h, rfl⟩
    exact hg h q.out
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

/-- Two finite sums over finite types commute. -/
theorem finsum_comm_of_finite {α β : Type*} [Finite α] [Finite β] (g : α → β → ℂ) :
    ∑ᶠ a, ∑ᶠ b, g a b = ∑ᶠ b, ∑ᶠ a, g a b := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  simp only [finsum_eq_sum_of_fintype]
  exact Finset.sum_comm

/-- The size of an orbit is the index of the stabilizer. -/
theorem card_orbit_mul_card_stabilizer [Finite H] (y : Y) :
    Nat.card (orbit H y) * Nat.card (stabilizer H y) = Nat.card H := by
  rw [mul_comm, Nat.card_congr (orbitEquivQuotientStabilizer H y)]
  exact (stabilizer H y).card_mul_index

end Orbits

variable {G : Type u} [Group G] (Γ : Subgroup G)

/-- The convolution kernel $k_f(x, y) = f(x^{-1} y)$ of a function $f$ on $G$. -/
def convKer (f : G → ℂ) (x y : G) : ℂ := f (x⁻¹ * y)

/-- The convolution kernel is invariant under the left action of `Γ`. -/
theorem isKernel_convKer [Finite G] (f : G → ℂ) : IsKernel Γ (convKer f) where
  inv γ x y := by
    simp only [convKer, Subgroup.smul_def, smul_eq_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left]
  fin _ := Set.toFinite _

/-- The right regular operator $R(f)$ on the functions on $\Gamma \backslash G$: $(R(f) \varphi)(x) = \sum_{y \in G} f(y) \varphi(x y)$. -/
noncomputable def rightConv [Finite G] (f : G → ℂ) : invFun Γ G →ₗ[ℂ] invFun Γ G :=
  kerOp (isKernel_convKer Γ f)

/-- The operator $R(f)$ in coordinates: $(R(f) \varphi)(x) = \sum_y f(y) \varphi(x y)$. -/
theorem rightConv_apply [Finite G] (f : G → ℂ) (φ : invFun Γ G) (x : G) :
    (rightConv Γ f φ : G → ℂ) x = ∑ᶠ y, f y * (φ : G → ℂ) (x * y) := by
  rw [rightConv, kerOp_apply, ← finsum_comp_equiv (Equiv.mulLeft x)]
  simp [convKer]

/-- The left multiplication of `Γ` on `G` is free. -/
theorem smul_eq_self {γ : Γ} {x : G} (h : γ • x = x) : γ = 1 := by
  rw [Subgroup.smul_def, smul_eq_mul, mul_eq_right] at h
  exact Subtype.ext h

/-- The trace of $R(f)$ as a sum over the cosets: $\operatorname{tr} R(f) = \sum_{x \in \Gamma \backslash G} \sum_{\gamma \in \Gamma} f(x^{-1} \gamma x)$. -/
theorem trace_rightConv [Finite G] (f : G → ℂ) :
    LinearMap.trace ℂ _ (rightConv Γ f) =
      ∑ᶠ q : orbitRel.Quotient Γ G, ∑ᶠ γ : Γ, f (q.out⁻¹ * γ * q.out) := by
  rw [rightConv, trace_kerOp_of_free _ fun γ x => smul_eq_self Γ]
  simp only [convKer, Subgroup.smul_def, smul_eq_mul, mul_assoc]

/-- The function $x \mapsto \sum_{\gamma \in \Gamma} f(x^{-1} \gamma x)$ is left `Γ`-invariant. -/
theorem finsum_conj_smul [Finite G] (f : G → ℂ) (δ : Γ) (x : G) :
    ∑ᶠ γ : Γ, f ((δ • x)⁻¹ * γ * (δ • x)) = ∑ᶠ γ : Γ, f (x⁻¹ * γ * x) := by
  rw [← finsum_comp_equiv (MulAut.conj δ).toEquiv]
  congr 1
  funext γ
  simp [Subgroup.smul_def, mul_assoc]

/-- The trace formula, first form: $|\Gamma| \operatorname{tr} R(f) = \sum_{x \in G} \sum_{\gamma \in \Gamma} f(x^{-1} \gamma x)$. -/
theorem card_mul_trace_rightConv [Finite G] (f : G → ℂ) :
    (Nat.card Γ : ℂ) * LinearMap.trace ℂ _ (rightConv Γ f) =
      ∑ᶠ x : G, ∑ᶠ γ : Γ, f (x⁻¹ * γ * x) := by
  rw [finsum_eq_finsum_orbits (H := Γ) (finsum_conj_smul Γ f), trace_rightConv, mul_finsum]
  congr 1
  funext q
  rw [show orbit Γ q.out = Set.range fun γ : Γ => γ • q.out from rfl,
    Nat.card_range_of_injective]
  intro γ δ h
  have h' : (δ⁻¹ * γ) • q.out = q.out := by
    rw [mul_smul]
    exact inv_smul_eq_iff.2 h
  exact (inv_mul_eq_one.1 (smul_eq_self Γ h')).symm

/-- The sum $\sum_{x \in G} f(x^{-1} \gamma x)$ only depends on the conjugacy class of $\gamma$ in `Γ`. -/
theorem finsum_conjAct_smul [Finite G] (f : G → ℂ) (δ : ConjAct Γ) (γ : Γ) :
    ∑ᶠ x : G, f (x⁻¹ * ((δ • γ : Γ) : G) * x) = ∑ᶠ x : G, f (x⁻¹ * γ * x) := by
  rw [← finsum_comp_equiv (Equiv.mulLeft ((ConjAct.ofConjAct δ : Γ) : G))]
  congr 1
  funext x
  simp [ConjAct.smul_def, mul_assoc]

/-- **The trace formula for a finite group** (T7-01). Let $\Gamma$ be a subgroup of a finite group $G$ and $f$ a function on $G$. The trace of the right regular operator $R(f)$ on the functions on $\Gamma \backslash G$ is a sum over the conjugacy classes of $\Gamma$:
$$\operatorname{tr} R(f) = \sum_{[\gamma]} \frac{1}{|\Gamma_\gamma|} \sum_{x \in G} f(x^{-1} \gamma x),$$
where $\Gamma_\gamma$ is the centralizer of $\gamma$ in $\Gamma$, here the stabilizer of $\gamma$ under conjugation. -/
theorem trace_rightConv_eq_sum_conjClasses [Finite G] (f : G → ℂ) :
    LinearMap.trace ℂ _ (rightConv Γ f) =
      ∑ᶠ c : orbitRel.Quotient (ConjAct Γ) Γ,
        (Nat.card (stabilizer (ConjAct Γ) c.out) : ℂ)⁻¹ * ∑ᶠ x : G, f (x⁻¹ * c.out * x) := by
  have hΓ : (Nat.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hfin : Finite (ConjAct Γ) := inferInstanceAs (Finite Γ)
  have hcard : Nat.card (ConjAct Γ) = Nat.card Γ := Nat.card_congr ConjAct.ofConjAct.toEquiv
  rw [← mul_right_inj' hΓ, card_mul_trace_rightConv, finsum_comm_of_finite,
    finsum_eq_finsum_orbits (H := ConjAct Γ) (finsum_conjAct_smul Γ f), mul_finsum]
  congr 1
  funext c
  have hs : (Nat.card (stabilizer (ConjAct Γ) c.out) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [← mul_assoc]
  congr 1
  rw [eq_mul_inv_iff_mul_eq₀ hs, ← Nat.cast_mul, card_orbit_mul_card_stabilizer, hcard]

end TraceFormula

end Langlands
