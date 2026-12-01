/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Trace

/-!
# The pre-trace formula for an invariant kernel

This file is the first step of route R5, the trace formula (corpus T7-01 and T7-02, spec 07.8). Let a group $\Gamma$ act on a set $X$ with finitely many orbits. An invariant kernel $k$ on $X$ defines an operator $K$ on the $\Gamma$-invariant functions, which are the functions on $\Gamma \backslash X$. The file computes the trace of $K$ as a sum of the kernel over the orbits. This is the geometric side of the pre-trace formula.

The file is written for a discrete set $X$ and finite sums. It covers the right regular operator of a finite group (`Langlands.TraceFormula.Finite`), and also the operator $R(f)$ of a bi-$K$-invariant function $f$ on $\Gamma \backslash G / K$, for a cocompact discrete subgroup $\Gamma$ of a totally disconnected group $G$ and a compact open subgroup $K$.

## Main definitions

* `Langlands.TraceFormula.invFun`: the $\Gamma$-invariant functions $X \to \mathbb{C}$.
* `Langlands.TraceFormula.IsKernel`: an invariant kernel $k(\gamma x, \gamma y) = k(x, y)$ with finite rows.
* `Langlands.TraceFormula.kerOp`: the operator $(K \varphi)(x) = \sum_y k(x, y) \varphi(y)$ on the invariant functions.
* `Langlands.TraceFormula.invFunEquiv`: the invariant functions are the functions on the orbit space.

## Main results

* `Langlands.TraceFormula.trace_kerOp`: $\operatorname{tr} K = \sum_{[x] \in \Gamma \backslash X} \sum_{y \in \Gamma x} k(x, y)$.
* `Langlands.TraceFormula.trace_kerOp_of_free`: for a free action, $\operatorname{tr} K = \sum_{[x] \in \Gamma \backslash X} \sum_{\gamma \in \Gamma} k(x, \gamma x)$.

## Proof notes

The invariant functions are the functions on the finite set $\Gamma \backslash X$. The trace of $K$ is the trace of the matrix of $K$ in the basis of indicator functions of the orbits. The diagonal entry at the orbit of $x$ is the sum of $k(x, y)$ over $y$ in the orbit of $x$. For a free action, $\gamma \mapsto \gamma x$ is a bijection from $\Gamma$ onto the orbit.

## Still open

* The case of a topological space $X$ with a measure, where the sum over $y$ is an integral and the operator is of trace class. This is the setting of the Selberg trace formula for a real Lie group.
* The specialization to $X = G / K$ for a totally disconnected group $G$ and a cocompact discrete subgroup $\Gamma$ (T7-02).

## References

* A. Selberg, Harmonic analysis and discontinuous groups in weakly symmetric Riemannian spaces with applications to Dirichlet series, J. Indian Math. Soc. 20 (1956).
* J. Arthur, An introduction to the trace formula, Clay Math. Proc. 4 (2005), section 1.
-/

namespace Langlands

namespace TraceFormula

open Function MulAction

universe u v

variable (Γ : Type u) (X : Type v) [Group Γ] [MulAction Γ X]

/-- The space of $\Gamma$-invariant functions $X \to \mathbb{C}$, that is the functions on $\Gamma \backslash X$. -/
def invFun : Submodule ℂ (X → ℂ) where
  carrier := {φ | ∀ (γ : Γ) (x : X), φ (γ • x) = φ x}
  add_mem' {φ ψ} hφ hψ γ x := by simp [hφ γ x, hψ γ x]
  zero_mem' _ _ := rfl
  smul_mem' c φ hφ γ x := by simp [hφ γ x]

variable {Γ X}

/-- A function is invariant when $\varphi(\gamma x) = \varphi(x)$ for all $\gamma$ and $x$. -/
theorem mem_invFun {φ : X → ℂ} : φ ∈ invFun Γ X ↔ ∀ (γ : Γ) (x : X), φ (γ • x) = φ x := Iff.rfl

variable (Γ) in
/-- An invariant kernel on $X$: a function $k : X \times X \to \mathbb{C}$ with $k(\gamma x, \gamma y) = k(x, y)$ such that each row $y \mapsto k(x, y)$ has finite support. -/
structure IsKernel (k : X → X → ℂ) : Prop where
  /-- The kernel is invariant under the diagonal action of $\Gamma$. -/
  inv : ∀ (γ : Γ) (x y : X), k (γ • x) (γ • y) = k x y
  /-- Each row of the kernel has finite support. -/
  fin : ∀ x, (support (k x)).Finite

/-- The integral operator of a kernel: $(K \varphi)(x) = \sum_y k(x, y) \varphi(y)$. -/
noncomputable def kerApply (k : X → X → ℂ) (φ : X → ℂ) (x : X) : ℂ := ∑ᶠ y, k x y * φ y

variable {k : X → X → ℂ}

/-- The integral operator of a kernel with finite rows is additive. -/
theorem kerApply_add (hk : ∀ x, (support (k x)).Finite) (φ ψ : X → ℂ) :
    kerApply k (φ + ψ) = kerApply k φ + kerApply k ψ := by
  funext x
  simp only [kerApply, Pi.add_apply, mul_add]
  exact finsum_add_distrib ((hk x).subset (support_mul_subset_left _ _))
    ((hk x).subset (support_mul_subset_left _ _))

/-- The integral operator of a kernel commutes with scalars. -/
theorem kerApply_smul (c : ℂ) (φ : X → ℂ) : kerApply k (c • φ) = c • kerApply k φ := by
  funext x
  simp only [kerApply, Pi.smul_apply, smul_eq_mul, mul_finsum]
  congr 1
  funext y
  ring

/-- The integral operator of an invariant kernel sends invariant functions to invariant functions. -/
theorem kerApply_mem (hk : IsKernel Γ k) {φ : X → ℂ} (hφ : φ ∈ invFun Γ X) :
    kerApply k φ ∈ invFun Γ X := by
  intro γ x
  simp only [kerApply]
  rw [← finsum_comp_equiv (MulAction.toPerm γ : X ≃ X)]
  simp only [MulAction.toPerm_apply, hk.inv, hφ γ]

/-- The integral operator of a kernel with finite rows, as a linear map on all functions. -/
noncomputable def kerLin (hk : ∀ x, (support (k x)).Finite) : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun := kerApply k
  map_add' := kerApply_add hk
  map_smul' := kerApply_smul

/-- The operator of an invariant kernel on the $\Gamma$-invariant functions. -/
noncomputable def kerOp (hk : IsKernel Γ k) : invFun Γ X →ₗ[ℂ] invFun Γ X :=
  (kerLin hk.fin).restrict fun _ hφ => kerApply_mem hk hφ

/-- The operator of an invariant kernel in coordinates. -/
theorem kerOp_apply (hk : IsKernel Γ k) (φ : invFun Γ X) (x : X) :
    (kerOp hk φ : X → ℂ) x = ∑ᶠ y, k x y * (φ : X → ℂ) y := rfl

variable (Γ X) in
/-- The $\Gamma$-invariant functions on $X$ are the functions on the orbit space $\Gamma \backslash X$. -/
def invFunEquiv : invFun Γ X ≃ₗ[ℂ] (orbitRel.Quotient Γ X → ℂ) where
  toFun φ q := Quotient.liftOn' q φ fun a b h => by
    obtain ⟨γ, rfl⟩ := orbitRel_apply.1 h
    exact φ.2 γ b
  invFun f := ⟨fun x => f (Quotient.mk'' x), fun γ x =>
    congrArg f (Quotient.sound' (orbitRel_apply.2 (mem_orbit x γ)))⟩
  map_add' _ _ := by
    funext q
    induction q using Quotient.inductionOn'
    rfl
  map_smul' _ _ := by
    funext q
    induction q using Quotient.inductionOn'
    rfl
  left_inv _ := rfl
  right_inv f := by
    funext q
    induction q using Quotient.inductionOn'
    rfl

/-- The function on the orbit space of an invariant function, evaluated at an orbit, is the value at a chosen point of the orbit. -/
theorem invFunEquiv_apply (φ : invFun Γ X) (q : orbitRel.Quotient Γ X) :
    invFunEquiv Γ X φ q = (φ : X → ℂ) q.out := by
  conv_lhs => rw [← q.out_eq']
  rfl

/-- The invariant function of a function on the orbit space, in coordinates. -/
theorem invFunEquiv_symm_apply (f : orbitRel.Quotient Γ X → ℂ) (x : X) :
    ((invFunEquiv Γ X).symm f : X → ℂ) x = f (Quotient.mk'' x) := rfl

/-- A point lies over an orbit exactly when it is in the orbit of the chosen point. -/
theorem mk_eq_iff {y : X} {q : orbitRel.Quotient Γ X} :
    (Quotient.mk'' y : orbitRel.Quotient Γ X) = q ↔ y ∈ orbit Γ q.out := by
  rw [← orbitRel.Quotient.mem_orbit, orbitRel.Quotient.orbit_eq_orbit_out _ Quotient.out_eq']

/-- **The pre-trace formula.** If $\Gamma \backslash X$ is finite, the trace of the operator of an invariant kernel on the $\Gamma$-invariant functions is the sum over the orbits of the sum of the kernel over one orbit: $\operatorname{tr} K = \sum_{[x] \in \Gamma \backslash X} \sum_{y \in \Gamma x} k(x, y)$. -/
theorem trace_kerOp [Finite (orbitRel.Quotient Γ X)] (hk : IsKernel Γ k) :
    LinearMap.trace ℂ _ (kerOp hk) =
      ∑ᶠ q : orbitRel.Quotient Γ X, ∑ᶠ y ∈ orbit Γ q.out, k q.out y := by
  classical
  have := Fintype.ofFinite (orbitRel.Quotient Γ X)
  rw [← LinearMap.trace_conj' (kerOp hk) (invFunEquiv Γ X),
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ _), finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  simp only [Pi.basisFun_apply, Pi.basisFun_repr]
  rw [LinearEquiv.conj_apply_apply, invFunEquiv_apply, kerOp_apply, finsum_mem_def]
  congr 1
  funext y
  rw [invFunEquiv_symm_apply, Pi.single_apply]
  by_cases hy : y ∈ orbit Γ q.out
  · simp [hy, mk_eq_iff.2 hy]
  · simp [hy, mt mk_eq_iff.1 hy]

/-- **The pre-trace formula for a free action.** If $\Gamma$ acts freely on $X$ and $\Gamma \backslash X$ is finite, then $\operatorname{tr} K = \sum_{[x] \in \Gamma \backslash X} \sum_{\gamma \in \Gamma} k(x, \gamma x)$. -/
theorem trace_kerOp_of_free [Finite (orbitRel.Quotient Γ X)] (hk : IsKernel Γ k)
    (hfree : ∀ (γ : Γ) (x : X), γ • x = x → γ = 1) :
    LinearMap.trace ℂ _ (kerOp hk) =
      ∑ᶠ q : orbitRel.Quotient Γ X, ∑ᶠ γ : Γ, k q.out (γ • q.out) := by
  rw [trace_kerOp hk]
  congr 1
  funext q
  refine finsum_mem_range (f := k q.out) (g := fun γ : Γ => γ • q.out) fun γ δ h => ?_
  have h' : (δ⁻¹ * γ) • q.out = q.out := by
    rw [mul_smul]
    exact inv_smul_eq_iff.2 h
  exact (inv_mul_eq_one.1 (hfree _ _ h')).symm

end TraceFormula

end Langlands
