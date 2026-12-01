/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.TraceFormula.PreTrace
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# The pre-trace formula by conjugacy classes

This file regroups the pre-trace formula of `Langlands.TraceFormula.PreTrace` by the conjugacy classes of $\Gamma$, the step from the sum over $\Gamma \backslash X$ and $\Gamma$ to the geometric side of the trace formula. Let $\Gamma$ act freely on $X$ with finitely many orbits. For an invariant kernel $k$,
$$\operatorname{tr} K = \sum_{[\gamma]} \sum_{x \in \Gamma_\gamma \backslash X} k(x, \gamma x),$$
where $[\gamma]$ runs over the conjugacy classes of $\Gamma$ and $\Gamma_\gamma$ is the centralizer of $\gamma$.

## Main definitions

* `Langlands.TraceFormula.transp`: an element of $\Gamma$ that moves a point to the chosen point of its orbit.
* `Langlands.TraceFormula.ClassIdx`: the pairs of a conjugacy class $[\gamma]$ and an orbit of $\Gamma_\gamma$ on $X$.
* `Langlands.TraceFormula.classMap`: the map $([\gamma], \Gamma_\gamma x) \mapsto (\Gamma x, \delta \gamma \delta^{-1})$, where $\delta x$ is the chosen point of $\Gamma x$.

## Main results

* `Langlands.TraceFormula.finsum_sigma`: a sum with finite support over a sigma type is the iterated sum.
* `Langlands.TraceFormula.classMap_bijective`: for a free action, `classMap` is a bijection onto $\Gamma \backslash X \times \Gamma$.
* `Langlands.TraceFormula.finsum_eq_finsum_conjClasses`: the sum of an invariant function over $\Gamma \backslash X \times \Gamma$ by conjugacy classes.
* `Langlands.TraceFormula.trace_kerOp_eq_sum_conjClasses`: the pre-trace formula by conjugacy classes.

## Proof notes

The orbits of $\Gamma$ on $X \times \Gamma$ under $\delta (x, \gamma) = (\delta x, \delta \gamma \delta^{-1})$ have two parametrizations. For a free action each orbit meets $\{x_0\} \times \Gamma$ in one point, for $x_0$ the chosen point of an orbit on $X$. And each orbit meets $X \times \{\gamma_0\}$ in one orbit of the centralizer, for $\gamma_0$ the chosen point of a conjugacy class. The map `classMap` compares the two, and the proof checks by hand that it is injective and surjective.

## Still open

* A non free action, where the terms get the weights $1 / |\Gamma_x|$.

## References

* J. Arthur, An introduction to the trace formula, Clay Math. Proc. 4 (2005), section 1.
-/

namespace Langlands

namespace TraceFormula

open Function MulAction

universe u v w

/-- A sum with finite support over a sigma type is the iterated sum. -/
theorem finsum_sigma {ι : Type u} {β : ι → Type v} (g : (Σ i, β i) → ℂ)
    (hg : (support g).Finite) : ∑ᶠ s, g s = ∑ᶠ i, ∑ᶠ b, g ⟨i, b⟩ := by
  classical
  set S := hg.toFinset
  let A : Finset ι := S.image Sigma.fst
  let T : ∀ i, Finset (β i) := fun i => S.preimage (Sigma.mk i) sigma_mk_injective.injOn
  have hS : S = A.sigma T := by
    ext ⟨i, b⟩
    simp only [Finset.mem_sigma, Finset.mem_image, Finset.mem_preimage, A, T]
    exact ⟨fun h => ⟨⟨_, h, rfl⟩, h⟩, fun h => h.2⟩
  rw [finsum_eq_sum_of_support_subset g (s := S) (by simp [S]), hS, Finset.sum_sigma,
    finsum_eq_sum_of_support_subset (s := A)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [finsum_eq_sum_of_support_subset (s := T i)]
    intro b hb
    simpa [T, S] using hb
  · intro i hi
    obtain ⟨b, hb⟩ : ∃ b, g ⟨i, b⟩ ≠ 0 := by
      by_contra h
      push Not at h
      exact hi (by simp [h])
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, A, S, Set.Finite.mem_toFinset,
      mem_support]
    exact ⟨⟨i, b⟩, hb, rfl⟩

variable {Γ : Type u} {X : Type v} [Group Γ] [MulAction Γ X]

/-- Each point can be moved to the chosen point of its orbit. -/
theorem exists_smul_eq_out (x : X) :
    ∃ δ : Γ, δ • x = (Quotient.mk'' x : orbitRel.Quotient Γ X).out := by
  have := orbitRel_apply.1 (Quotient.exact' (Quotient.out_eq' (Quotient.mk'' x :
    orbitRel.Quotient Γ X)))
  exact this

/-- An element of `Γ` that moves $x$ to the chosen point of its orbit. -/
noncomputable def transp (x : X) : Γ := (exists_smul_eq_out (Γ := Γ) x).choose

/-- The defining property of `transp`. -/
theorem transp_smul (x : X) :
    transp (Γ := Γ) x • x = (Quotient.mk'' x : orbitRel.Quotient Γ X).out :=
  (exists_smul_eq_out x).choose_spec

variable (Γ X) in
/-- The index set of the sum by conjugacy classes: a conjugacy class $[\gamma]$ of `Γ` and an orbit of the centralizer $\Gamma_\gamma$ on $X$. -/
abbrev ClassIdx :=
  Σ c : orbitRel.Quotient (ConjAct Γ) Γ, orbitRel.Quotient (Subgroup.centralizer ({c.out} : Set Γ)) X

/-- The map from the pairs $([\gamma], \Gamma_\gamma x)$ to the pairs $(\Gamma x, \delta \gamma \delta^{-1})$, where $\delta$ moves $x$ to the chosen point of its `Γ`-orbit. -/
noncomputable def classMap (s : ClassIdx Γ X) : orbitRel.Quotient Γ X × Γ :=
  (Quotient.mk'' s.2.out, transp s.2.out * s.1.out * (transp s.2.out)⁻¹)

/-- The centralizer of $\gamma$ consists of the elements that commute with $\gamma$. -/
theorem mem_centralizer_singleton {γ θ : Γ} :
    θ ∈ Subgroup.centralizer ({γ} : Set Γ) ↔ γ * θ = θ * γ := by
  simp [Subgroup.mem_centralizer_iff]

/-- For a free action, `classMap` is a bijection. -/
theorem classMap_bijective (hfree : ∀ (γ : Γ) (x : X), γ • x = x → γ = 1) :
    Bijective (classMap (Γ := Γ) (X := X)) := by
  constructor
  · rintro ⟨c, z⟩ ⟨c', z'⟩ h
    simp only [classMap, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have ht : transp (Γ := Γ) z'.out • z'.out = transp (Γ := Γ) z.out • z.out := by
      rw [transp_smul, transp_smul, h1]
    set δ := transp (Γ := Γ) z.out
    set δ' := transp (Γ := Γ) z'.out
    have hc : c = c' := by
      rw [← Quotient.out_eq' c, ← Quotient.out_eq' c']
      refine Quotient.sound' (orbitRel_apply.2 ⟨ConjAct.toConjAct (δ⁻¹ * δ'), ?_⟩)
      change ConjAct.toConjAct (δ⁻¹ * δ') • c'.out = c.out
      rw [ConjAct.toConjAct_smul]
      calc δ⁻¹ * δ' * c'.out * (δ⁻¹ * δ')⁻¹ = δ⁻¹ * (δ' * c'.out * δ'⁻¹) * δ := by group
        _ = δ⁻¹ * (δ * c.out * δ⁻¹) * δ := by rw [h2]
        _ = c.out := by group
    subst hc
    have hz : z = z' := by
      rw [← Quotient.out_eq' z, ← Quotient.out_eq' z']
      refine Quotient.sound' (orbitRel_apply.2 ⟨⟨δ⁻¹ * δ', ?_⟩, ?_⟩)
      · rw [mem_centralizer_singleton]
        calc c.out * (δ⁻¹ * δ') = δ⁻¹ * (δ * c.out * δ⁻¹) * δ' := by group
          _ = δ⁻¹ * (δ' * c.out * δ'⁻¹) * δ' := by rw [h2]
          _ = δ⁻¹ * δ' * c.out := by group
      · change (δ⁻¹ * δ') • z'.out = z.out
        rw [mul_smul, ht, inv_smul_smul]
    rw [hz]
  · rintro ⟨q, γ'⟩
    set c : orbitRel.Quotient (ConjAct Γ) Γ := Quotient.mk'' γ'
    obtain ⟨ε, hε⟩ := orbitRel_apply.1 (Quotient.exact' (Quotient.out_eq' c))
    set e : Γ := ConjAct.ofConjAct ε
    have he : e * γ' * e⁻¹ = c.out := by
      have hε' : ε • γ' = c.out := hε
      rw [← hε', ConjAct.smul_def]
    set z : orbitRel.Quotient (Subgroup.centralizer ({c.out} : Set Γ)) X :=
      Quotient.mk'' (e • q.out)
    obtain ⟨θ, hθ⟩ := orbitRel_apply.1 (Quotient.exact' (Quotient.out_eq' z))
    have hθ' : ((θ : Γ) * e) • q.out = z.out := by
      rw [mul_smul]
      exact hθ
    have hq : (Quotient.mk'' z.out : orbitRel.Quotient Γ X) = q := by
      conv_rhs => rw [← Quotient.out_eq' q]
      exact Quotient.sound' (orbitRel_apply.2 ⟨(θ : Γ) * e, hθ'⟩)
    refine ⟨⟨c, z⟩, ?_⟩
    have hδ : transp (Γ := Γ) z.out * ((θ : Γ) * e) = 1 := by
      apply hfree _ q.out
      rw [mul_smul, hθ', transp_smul, hq]
    have hδ' : transp (Γ := Γ) z.out = e⁻¹ * (θ : Γ)⁻¹ := by
      rw [eq_inv_of_mul_eq_one_left hδ, mul_inv_rev]
    have hcomm : c.out * θ = θ * c.out := mem_centralizer_singleton.1 θ.2
    simp only [classMap, Prod.mk.injEq]
    refine ⟨hq, ?_⟩
    rw [hδ']
    calc e⁻¹ * (θ : Γ)⁻¹ * c.out * (e⁻¹ * (θ : Γ)⁻¹)⁻¹ = e⁻¹ * ((θ : Γ)⁻¹ * (c.out * θ)) * e := by
          group
      _ = e⁻¹ * ((θ : Γ)⁻¹ * (θ * c.out)) * e := by rw [hcomm]
      _ = e⁻¹ * (e * γ' * e⁻¹) * e := by rw [he]; group
      _ = γ' := by group

/-- The value of an invariant function at `classMap s`. -/
theorem apply_classMap {F : X → Γ → ℂ} (hF : ∀ (δ : Γ) (x : X) (γ : Γ), F (δ • x) (δ * γ * δ⁻¹) = F x γ)
    (s : ClassIdx Γ X) : F (classMap s).1.out (classMap s).2 = F s.2.out s.1.out := by
  simp only [classMap]
  rw [← transp_smul, hF]

/-- **The sum over the orbits by conjugacy classes.** Let `Γ` act freely on $X$ with finitely many orbits, and let $F(x, \gamma)$ be invariant under $(x, \gamma) \mapsto (\delta x, \delta \gamma \delta^{-1})$ with finite support in $\gamma$. Then
$$\sum_{x \in \Gamma \backslash X} \sum_{\gamma \in \Gamma} F(x, \gamma) = \sum_{[\gamma]} \sum_{x \in \Gamma_\gamma \backslash X} F(x, \gamma),$$
where $[\gamma]$ runs over the conjugacy classes of `Γ` and $\Gamma_\gamma$ is the centralizer of $\gamma$. -/
theorem finsum_eq_finsum_conjClasses [Finite (orbitRel.Quotient Γ X)]
    (hfree : ∀ (γ : Γ) (x : X), γ • x = x → γ = 1) {F : X → Γ → ℂ}
    (hF : ∀ (δ : Γ) (x : X) (γ : Γ), F (δ • x) (δ * γ * δ⁻¹) = F x γ)
    (hfin : ∀ x, (support (F x)).Finite) :
    ∑ᶠ q : orbitRel.Quotient Γ X, ∑ᶠ γ : Γ, F q.out γ =
      ∑ᶠ c : orbitRel.Quotient (ConjAct Γ) Γ,
        ∑ᶠ z : orbitRel.Quotient (Subgroup.centralizer ({c.out} : Set Γ)) X, F z.out c.out := by
  let F' : orbitRel.Quotient Γ X × Γ → ℂ := fun t => F t.1.out t.2
  have hF' : (support F').Finite := by
    refine (Set.finite_iUnion fun q : orbitRel.Quotient Γ X =>
      (Set.finite_singleton q).prod (hfin q.out)).subset ?_
    rintro ⟨q, γ⟩ h
    exact Set.mem_iUnion.2 ⟨q, rfl, h⟩
  have hbij := classMap_bijective hfree
  have h1 := finsum_curry F' hF'
  have h2 := finsum_comp (g := F') classMap hbij
  have hsupp : (support fun s : ClassIdx Γ X => F s.2.out s.1.out).Finite := by
    refine (hF'.preimage hbij.1.injOn).subset fun s hs => ?_
    simp only [Set.mem_preimage, mem_support, F', apply_classMap hF] at hs ⊢
    exact hs
  rw [← finsum_sigma _ hsupp]
  simp only [F'] at h1 h2
  rw [← h1, ← h2]
  simp only [apply_classMap hF]

/-- **The pre-trace formula by conjugacy classes.** If `Γ` acts freely on $X$ with finitely many orbits, then
$$\operatorname{tr} K = \sum_{[\gamma]} \sum_{x \in \Gamma_\gamma \backslash X} k(x, \gamma x).$$ -/
theorem trace_kerOp_eq_sum_conjClasses [Finite (orbitRel.Quotient Γ X)] {k : X → X → ℂ}
    (hk : IsKernel Γ k) (hfree : ∀ (γ : Γ) (x : X), γ • x = x → γ = 1) :
    LinearMap.trace ℂ _ (kerOp hk) =
      ∑ᶠ c : orbitRel.Quotient (ConjAct Γ) Γ,
        ∑ᶠ z : orbitRel.Quotient (Subgroup.centralizer ({c.out} : Set Γ)) X,
          k z.out (c.out • z.out) := by
  rw [trace_kerOp_of_free hk hfree]
  refine finsum_eq_finsum_conjClasses hfree (F := fun x γ => k x (γ • x)) (fun δ x γ => ?_)
    fun x => ?_
  · simp only [mul_smul, inv_smul_smul, hk.inv]
  · refine ((hk.fin x).preimage (f := fun γ : Γ => γ • x) fun γ _ δ _ h => ?_).subset
      fun γ hγ => hγ
    have h' : (δ⁻¹ * γ) • x = x := by
      rw [mul_smul]
      exact inv_smul_eq_iff.2 h
    exact (inv_mul_eq_one.1 (hfree _ _ h')).symm

end TraceFormula

end Langlands
