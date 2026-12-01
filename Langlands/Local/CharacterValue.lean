/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Statements.Smooth
import Mathlib.LinearAlgebra.Trace

/-!
# Character values of smooth representations

The statement `Langlands.JacquetLanglandsGL2` compares Harish-Chandra characters in the pointwise form `Langlands.SmoothRep.IsCharacterValue`. This file proves the first facts about that form. A character value is kept by an isomorphism. For a finite dimensional smooth representation the kernel is open, and the character value at $g$ is the trace of $\pi(g)$, as soon as each open subgroup contains a compact open subgroup. In particular the value is unique.

## Main results

* `Langlands.SmoothRep.sum_dual_eq_trace`: if $(x_i)$ spans $V$ and $(\lambda_i)$ is a dual family, then $\sum_i \lambda_i(f x_i) = \mathrm{tr} f$.
* `Langlands.SmoothRep.IsCharacterValue.of_iso`: a character value is kept by an isomorphism.
* `Langlands.SmoothRep.isOpen_ker`: a finite dimensional smooth representation has an open kernel.
* `Langlands.SmoothRep.isCharacterValue_iff_trace`: for a finite dimensional smooth representation of a group in which each open subgroup contains a compact open subgroup, $c$ is the character value at $g$ exactly when $c = \mathrm{tr}\,\pi(g)$.
* `Langlands.SmoothRep.IsCharacterValue.unique`: in that setting the character value is unique.

## Proof notes

A dual family $(\lambda_i)$ of a spanning family $(x_i)$ makes $(x_i)$ linearly independent, so $(x_i)$ is a basis and $\lambda_i$ is its $i$-th coordinate. Then $\sum_i \lambda_i(f x_i)$ is the trace of the matrix of $f$. The kernel of a finite dimensional smooth representation contains the intersection of the stabilizers of a basis, which is open. Below the kernel each vector is fixed, so the trace in `IsCharacterValue` is the full trace.

## Still open

* The character value of an infinite dimensional admissible representation. It needs a projection to $V^U$ that commutes with $\pi(U)$, by an average over the finite orbits of $U$.
* The invariance of the character value under conjugation.

## References

* C. J. Bushnell, G. Henniart, The local Langlands conjecture for GL(2), Grundlehren 335, Springer, 2006, section 56.
* Harish-Chandra, Admissible invariant distributions on reductive p-adic groups, University Lecture Series 16, AMS, 1999.
-/

namespace Langlands

namespace SmoothRep

universe u

open Module

section Trace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A spanning family with a dual family is a basis, and the sum $\sum_i \lambda_i(f x_i)$ is the trace of $f$. -/
theorem sum_dual_eq_trace [FiniteDimensional ℂ V] {m : ℕ} (x : Fin m → V) (l : Fin m → Dual ℂ V)
    (hd : ∀ i j, l i (x j) = if i = j then 1 else 0)
    (hs : ∀ y : V, y ∈ Submodule.span ℂ (Set.range x)) (f : V →ₗ[ℂ] V) :
    ∑ i, l i (f (x i)) = LinearMap.trace ℂ V f := by
  have hli : LinearIndependent ℂ x := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have := congrArg (l i) hc
    simpa [map_sum, hd] using this
  let b := Basis.mk hli (fun y _ => hs y)
  have hb : ∀ i, b i = x i := fun i => Basis.mk_apply _ _ _
  have hcoord : ∀ i (y : V), b.repr y i = l i y := by
    intro i y
    have : b.coord i = l i := by
      refine b.ext fun j => ?_
      rw [Basis.coord_apply, Basis.repr_self, hb, hd, Finsupp.single_apply]
      by_cases h : i = j <;> simp [h, eq_comm]
    exact LinearMap.congr_fun this y
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hcoord, hb]

end Trace

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A character value is kept by an isomorphism. -/
theorem IsCharacterValue.of_iso {π π' : SmoothRep G} (h : π.Iso π') {g : G} {c : ℂ}
    (hc : π.IsCharacterValue g c) : π'.IsCharacterValue g c := by
  obtain ⟨e, he⟩ := h
  have he' : ∀ g v, e.symm (π'.ρ g v) = π.ρ g (e.symm v) := fun g v => by
    apply e.injective
    simp [he]
  obtain ⟨U₀, hU₀, hU⟩ := hc
  refine ⟨U₀, hU₀, fun U hUo hUc hUle m x l hx hl hd hs => ?_⟩
  have key := hU U hUo hUc hUle m (fun i => e.symm (x i)) (fun i => (l i).comp (e : π.V →ₗ[ℂ] π'.V))
    (fun i u hu => by rw [← he', hx i u hu])
    (fun i u hu => by
      ext v
      have h1 := congrArg (fun φ : Dual ℂ π'.V => φ (e v)) (hl i u hu)
      simp only [Representation.dual_apply, Dual.transpose_apply, LinearMap.comp_apply] at h1 ⊢
      rw [LinearEquiv.coe_coe, he]
      exact h1)
    (fun i j => by simpa using hd i j)
    (fun y hy => by
      have hey : e y ∈ fixedVectors π'.ρ U := fun u hu => by rw [← he, hy u hu]
      have := Submodule.mem_map_of_mem (f := (e.symm : π'.V →ₗ[ℂ] π.V)) (hs _ hey)
      rw [Submodule.map_span, ← Set.range_comp] at this
      simpa [Function.comp_def] using this)
  rw [← key]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [← he']

/-- The kernel of a finite dimensional smooth representation is open. -/
theorem isOpen_ker [IsTopologicalGroup G] (π : SmoothRep G) [FiniteDimensional ℂ π.V] :
    IsOpen (π.ρ.ker : Set G) := by
  let b := Module.finBasis ℂ π.V
  refine Subgroup.isOpen_mono (H₁ := ⨅ i, vecStabilizer π.ρ (b i)) ?_ ?_
  · intro g hg
    rw [MonoidHom.mem_ker]
    refine b.ext fun i => ?_
    have := (Subgroup.mem_iInf.1 hg) i
    rw [mem_vecStabilizer] at this
    simpa using this
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => π.smooth (b i)

/-- For a finite dimensional smooth representation of a group in which each open subgroup contains a compact open subgroup, $c$ is the character value at $g$ exactly when $c$ is the trace of $\pi(g)$. -/
theorem isCharacterValue_iff_trace [IsTopologicalGroup G] (π : SmoothRep G)
    [FiniteDimensional ℂ π.V]
    (hG : ∀ U₀ : Subgroup G, IsOpen (U₀ : Set G) →
      ∃ U : Subgroup G, U ≤ U₀ ∧ IsOpen (U : Set G) ∧ IsCompact (U : Set G))
    (g : G) (c : ℂ) :
    π.IsCharacterValue g c ↔ c = LinearMap.trace ℂ π.V (π.ρ g) := by
  have hfix : ∀ U : Subgroup G, U ≤ π.ρ.ker → ∀ y, y ∈ fixedVectors π.ρ U := by
    intro U hU y u hu
    rw [hU hu]
    rfl
  have hfixd : ∀ U : Subgroup G, U ≤ π.ρ.ker → ∀ φ, φ ∈ fixedVectors π.ρ.dual U := by
    intro U hU φ u hu
    rw [Representation.dual_apply, (π.ρ.ker.inv_mem (hU hu) : u⁻¹ ∈ π.ρ.ker)]
    rfl
  constructor
  · rintro ⟨U₀, hU₀, hU⟩
    obtain ⟨U, hUle, hUo, hUc⟩ := hG (U₀ ⊓ π.ρ.ker) (hU₀.inter π.isOpen_ker)
    let b := Module.finBasis ℂ π.V
    have hd : ∀ i j, b.coord i (b j) = if i = j then 1 else 0 := by
      intro i j
      rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
      by_cases h : i = j <;> simp [h, eq_comm]
    have hs : ∀ y : π.V, y ∈ Submodule.span ℂ (Set.range b) := fun y => by
      rw [b.span_eq]
      trivial
    rw [← hU U hUo hUc (hUle.trans inf_le_left) _ b (fun i => b.coord i)
      (fun i => hfix U (hUle.trans inf_le_right) _) (fun i => hfixd U (hUle.trans inf_le_right) _)
      hd (fun y _ => hs y)]
    exact sum_dual_eq_trace _ _ hd hs _
  · rintro rfl
    refine ⟨π.ρ.ker, π.isOpen_ker, fun U _ _ hUle m x l _ _ hd hs => ?_⟩
    exact sum_dual_eq_trace x l hd (fun y => hs y (hfix U hUle y)) _

/-- In the setting of `isCharacterValue_iff_trace` the character value is unique. -/
theorem IsCharacterValue.unique [IsTopologicalGroup G] {π : SmoothRep G} [FiniteDimensional ℂ π.V]
    (hG : ∀ U₀ : Subgroup G, IsOpen (U₀ : Set G) →
      ∃ U : Subgroup G, U ≤ U₀ ∧ IsOpen (U : Set G) ∧ IsCompact (U : Set G))
    {g : G} {c c' : ℂ} (hc : π.IsCharacterValue g c) (hc' : π.IsCharacterValue g c') : c = c' := by
  rw [(isCharacterValue_iff_trace π hG g c).1 hc, (isCharacterValue_iff_trace π hG g c').1 hc']

end SmoothRep

end Langlands
