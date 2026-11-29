/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Smooth.JacquetFinite
import Langlands.Smooth.CuspidalCoefficients
import Langlands.Local.CIndSupercuspidal
import Langlands.Local.GL1EpsilonFull
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Irreducible smooth representations of GL(2) are admissible

This file proves that each irreducible smooth representation $\pi$ of $GL_2(K)$ is admissible
(Jacquet; Bushnell and Henniart, The local Langlands conjecture for GL(2), 10.1 and 10.2), and
with it `Langlands.LocalGL2.CompactCoeffAdmissible` (`compactCoeffAdmissible_holds`).

The group $GL_2(K)$ is second countable, so its open subgroups have countable index and $\pi$ has
countable dimension. The Schur lemma then holds by the uncountability of $\mathbb{C}$.

* If the Jacquet module $\pi_N$ is not zero, it is finitely generated over the torus. A maximal
  proper stable subspace gives, by Schur, a quotient character of $\pi_N$, hence an embedding of
  $\pi$ in a principal series representation, which is admissible.
* If $\pi_N = 0$, the coefficients of $\pi$ are compactly supported modulo the centre, and $\pi$
  has a central character. For a compact open subgroup $U$, a linear form equal to $1$ on a basis
  of $\pi^U$, composed with the averaging over $U$, gives a coefficient whose support is covered
  by finitely many cosets. This bounds the dimension of $\pi^U$.

## Main results

* `Langlands.SmoothRep.isAdmissible_of_isIrreducible`: each irreducible smooth representation of
  $GL_2(K)$ is admissible.
* `Langlands.LocalGL2.compactCoeffAdmissible_holds`: `Langlands.LocalGL2.CompactCoeffAdmissible K`.
-/

universe u

namespace Langlands

open Polynomial Cardinal Representation

open scoped Pointwise

section Schur

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- If $\varphi - c$ is injective for each $c \in \mathbb{C}$, then $p(\varphi)$ is injective for each nonzero polynomial $p$. -/
theorem injective_aeval_of_injective (φ : Module.End ℂ V)
    (h : ∀ c : ℂ, Function.Injective (φ - algebraMap ℂ (Module.End ℂ V) c))
    {p : ℂ[X]} (hp : p ≠ 0) : Function.Injective (aeval φ p) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hd : p.degree = 0
    · rw [eq_C_of_degree_eq_zero hd, aeval_C]
      intro x y hxy
      rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply] at hxy
      refine smul_right_injective V ?_ hxy
      intro h0
      exact hp (by rw [eq_C_of_degree_eq_zero hd, h0, C_0])
    · obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hd
      have hpq := (mul_divByMonic_eq_iff_isRoot (a := r) (p := p)).2 hr
      set q := p /ₘ (X - C r)
      have hq : q ≠ 0 := by
        rintro hq0
        rw [hq0, mul_zero] at hpq
        exact hp hpq.symm
      have hqn : q.natDegree < n := by
        rw [← hn, ← hpq, natDegree_mul (X_sub_C_ne_zero r) hq, natDegree_X_sub_C]
        omega
      rw [← hpq, map_mul, Module.End.mul_eq_comp, LinearMap.coe_comp]
      refine Function.Injective.comp ?_ (ih _ hqn hq rfl)
      simpa using h r

/-- If $\varphi - c$ is bijective for each $c \in \mathbb{C}$ and $v \neq 0$, then the vectors $(\varphi - c)^{-1} v$ for $c \in \mathbb{C}$ are linearly independent. -/
theorem linearIndependent_inv_sub (φ : Module.End ℂ V)
    (h : ∀ c : ℂ, Function.Bijective (φ - algebraMap ℂ (Module.End ℂ V) c)) {v : V} (hv : v ≠ 0) :
    LinearIndependent ℂ fun c => (LinearEquiv.ofBijective _ (h c)).symm v := by
  classical
  set f := fun c => (LinearEquiv.ofBijective _ (h c)).symm v with hfdef
  have hf : ∀ c, aeval φ (X - C c) (f c) = v := by
    intro c
    have := (LinearEquiv.ofBijective _ (h c)).apply_symm_apply v
    rw [LinearEquiv.ofBijective_apply] at this
    simp [f]
  refine linearIndependent_iff'.2 fun s m hm i hi ↦ ?_
  let Q : ℂ[X] := s.prod fun j ↦ X - C j
  let P : ℂ[X] := s.sum fun i ↦ C (m i) * (s.erase i).prod fun j ↦ X - C j
  have hQ : ∀ i ∈ s, aeval φ Q (f i) = aeval φ ((s.erase i).prod fun j ↦ X - C j) v := by
    intro i hi
    change aeval φ (s.prod fun j ↦ X - C j) (f i) = _
    rw [← s.prod_erase_mul _ hi, map_mul, mul_apply_eq_comp, hf]
  have hP : aeval φ P v = 0 := by
    have := congrArg (aeval φ Q) hm
    rw [map_zero, map_sum] at this
    rw [← this]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_smul, hQ i hi, map_mul, aeval_C, mul_apply_eq_comp, Module.algebraMap_end_apply]
  have hP0 : P = 0 := by
    by_contra hP0
    exact hv (injective_aeval_of_injective φ (fun c => (h c).1) hP0 (hP.trans (map_zero _).symm))
  have hm' := congrArg (Polynomial.aeval i) hP0
  have h2 : ∀ j ∈ s.erase i, m j * ((s.erase j).prod fun x ↦ i - x) = 0 := fun j hj ↦ by
    have := Finset.mem_erase_of_ne_of_mem (Finset.ne_of_mem_erase hj).symm hi
    simp_rw [← (s.erase j).prod_erase_mul _ this, sub_self, mul_zero]
  simp_rw [map_zero, P, map_sum, map_mul, map_prod, map_sub, aeval_X,
    aeval_C, Algebra.algebraMap_self_apply, ← s.sum_erase_add _ hi, Finset.sum_eq_zero h2, zero_add] at hm'
  exact eq_zero_of_ne_zero_of_mul_right_eq_zero (Finset.prod_ne_zero_iff.2 fun j hj ↦
    sub_ne_zero.2 (Finset.ne_of_mem_erase hj).symm) hm'

/-- **Countable Schur lemma**, linear form. On a nonzero complex vector space of countable dimension, an endomorphism $\varphi$ such that each nonzero $\varphi - c$ is bijective is a scalar. -/
theorem exists_eq_algebraMap_of_rank_le [Nontrivial V] (hV : Module.rank ℂ V ≤ ℵ₀)
    (φ : Module.End ℂ V)
    (hφ : ∀ c : ℂ, φ - algebraMap ℂ (Module.End ℂ V) c ≠ 0 →
      Function.Bijective (φ - algebraMap ℂ (Module.End ℂ V) c)) :
    ∃ c : ℂ, φ = algebraMap ℂ (Module.End ℂ V) c := by
  by_contra hne
  push Not at hne
  have h c := hφ c (sub_ne_zero.2 (hne c))
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have := (linearIndependent_inv_sub φ h hv).cardinal_lift_le_rank
  rw [Cardinal.mk_complex, Cardinal.lift_continuum] at this
  have h2 : Cardinal.lift.{0} (Module.rank ℂ V) ≤ ℵ₀ := Cardinal.lift_le_aleph0.2 hV
  exact absurd (this.trans h2) (not_le.2 Cardinal.aleph0_lt_continuum)

/-- **Schur lemma in countable dimension**. An endomorphism of an irreducible module of countable dimension over $\mathbb{C}$ that commutes with the action is a scalar. -/
theorem schur_of_rank_le {ι : Type*} (A : ι → Module.End ℂ V) [Nontrivial V]
    (hirr : ∀ W : Submodule ℂ V, (∀ i, W ≤ W.comap (A i)) → W = ⊥ ∨ W = ⊤)
    (hV : Module.rank ℂ V ≤ ℵ₀) (φ : Module.End ℂ V) (hφ : ∀ i, φ * A i = A i * φ) :
    ∃ c : ℂ, φ = algebraMap ℂ (Module.End ℂ V) c := by
  refine exists_eq_algebraMap_of_rank_le hV φ fun c hc => ?_
  set ψ := φ - algebraMap ℂ (Module.End ℂ V) c with hψ
  have hcomm : ∀ i x, ψ (A i x) = A i (ψ x) := by
    intro i x
    have := congrArg (fun F : Module.End ℂ V => F x) (hφ i)
    simp only [mul_apply_eq_comp] at this
    simp [ψ, this]
  have hker : LinearMap.ker ψ = ⊥ := by
    rcases hirr (LinearMap.ker ψ) (fun i x hx => by
      simp only [Submodule.mem_comap, LinearMap.mem_ker] at hx ⊢
      rw [hcomm, hx, map_zero]) with h | h
    · exact h
    · exact absurd (LinearMap.ker_eq_top.1 h) hc
  have hrange : LinearMap.range ψ = ⊤ := by
    rcases hirr (LinearMap.range ψ) (fun i x hx => by
      obtain ⟨y, rfl⟩ := hx
      exact ⟨A i y, hcomm i y⟩) with h | h
    · exact absurd (LinearMap.range_eq_bot.1 h) hc
    · exact h
  exact ⟨LinearMap.ker_eq_bot.1 hker, LinearMap.range_eq_top.1 hrange⟩

end Schur

/-- An open subgroup of a separable topological group has countable index. -/
theorem countable_quotient_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace.SeparableSpace G] (U : Subgroup G)
    (hU : IsOpen (U : Set G)) : Countable (G ⧸ U) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense G
  have : Function.Surjective fun d : D => ((d : G) : G ⧸ U) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
    have hgo : IsOpen ((fun x => g⁻¹ * x) ⁻¹' (U : Set G)) :=
      hU.preimage (continuous_const.mul continuous_id)
    obtain ⟨d, hdD, hdo⟩ := hDd.exists_mem_open hgo ⟨g, by simp [U.one_mem]⟩
    exact ⟨⟨d, hdD⟩, (QuotientGroup.eq.2 hdo).symm⟩
  have : Countable D := hDc.to_subtype
  exact Function.Surjective.countable ‹_›

/-- An irreducible smooth representation of a separable topological group has countable dimension. -/
theorem SmoothRep.rank_le_aleph0 {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace.SeparableSpace G] (π : SmoothRep G)
    (hπ : π.IsIrreducible) : Module.rank ℂ π.V ≤ ℵ₀ := by
  have := hπ.1
  obtain ⟨v, hv⟩ := exists_ne (0 : π.V)
  let S := vecStabilizer π.ρ v
  have hS : Countable (G ⧸ S) := countable_quotient_of_isOpen S (π.smooth v)
  let f : G ⧸ S → π.V := fun q => π.ρ q.out v
  have hsub : Set.range (fun g => π.ρ g v) ⊆ Set.range f := by
    rintro _ ⟨g, rfl⟩
    refine ⟨(g : G ⧸ S), ?_⟩
    have hmem : g⁻¹ * (g : G ⧸ S).out ∈ S := by
      have := QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ S))
      simpa using S.inv_mem this
    have hst : π.ρ (g⁻¹ * (g : G ⧸ S).out) v = v := hmem
    change π.ρ (g : G ⧸ S).out v = π.ρ g v
    conv_rhs => rw [← hst, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  let R : Set π.V := Set.range fun g => π.ρ g v
  have htop : Submodule.span ℂ R = ⊤ := by
    rcases hπ.2 (Submodule.span ℂ R) (fun g x hx => by
      rw [Submodule.mem_comap]
      refine Submodule.span_induction (fun y hy => ?_) (by simp) (fun a b _ _ ha hb => ?_)
        (fun c a _ ha => ?_) hx
      · obtain ⟨h, rfl⟩ := hy
        exact Submodule.subset_span ⟨g * h, by simp⟩
      · rw [map_add]; exact add_mem ha hb
      · rw [map_smul]; exact Submodule.smul_mem _ c ha) with h | h
    · have hvR : v ∈ Submodule.span ℂ R := Submodule.subset_span ⟨1, by simp⟩
      rw [h, Submodule.mem_bot] at hvR
      exact absurd hvR hv
    · exact h
  rw [← rank_top, ← htop]
  refine (rank_span_le _).trans ?_
  exact Cardinal.mk_le_aleph0_iff.2 (((Set.countable_range f).mono hsub).to_subtype)


namespace LocalGL2

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The group $GL_2(K)$ is second countable. -/
theorem secondCountableTopology_GL : SecondCountableTopology (GL (Fin 2) K) := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → K))
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) K)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

end LocalGL2

open LocalGL2

section Eigen

variable {T : Type u} [Group T] [TopologicalSpace T]

namespace SmoothRep

/-- A nonzero representation of countable dimension of a commutative group, finitely generated as a representation, has a nonzero linear form that is an eigenvector of the dual action. -/
theorem exists_dual_eigen_of_fg (σ : SmoothRep T) (hcomm : ∀ s t : T, s * t = t * s)
    [Nontrivial σ.V] (hV : Module.rank ℂ σ.V ≤ ℵ₀) (F : Finset σ.V)
    (hF : ∀ M : Submodule ℂ σ.V, IsStableSubspace σ.ρ M → (F : Set σ.V) ⊆ M → M = ⊤) :
    ∃ l : Module.Dual ℂ σ.V, l ≠ 0 ∧ ∀ t : T, ∃ c : ℂ, ∀ v, l (σ.ρ t v) = c * l v := by
  let S : Set (Submodule ℂ σ.V) := {M | M ≠ ⊤ ∧ IsStableSubspace σ.ρ M}
  obtain ⟨M, hM⟩ : ∃ M, Maximal (· ∈ S) M := by
    refine zorn_le₀ S fun c hcS hc => ?_
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⊥, ⟨bot_ne_top, fun g x hx => by
        rw [Submodule.mem_bot] at hx
        simp [hx]⟩, by simp⟩
    · have hd := hc.directedOn
      refine ⟨sSup c, ⟨?_, ?_⟩, fun z hz => le_sSup hz⟩
      · intro htop
        have hsub : (F : Set σ.V) ⊆ ⋃ M ∈ c, (M : Set σ.V) := by
          intro x _
          have hx : x ∈ sSup c := htop ▸ Submodule.mem_top
          rw [Submodule.mem_sSup_of_directed hne hd] at hx
          obtain ⟨M, hMc, hxM⟩ := hx
          exact Set.mem_biUnion hMc hxM
        obtain ⟨M, hMc, hFM⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion
          (f := fun M : Submodule ℂ σ.V => (M : Set σ.V)) hne
          (by simpa only [SetLike.coe_subset_coe] using hd) hsub
        exact (hcS hMc).1 (hF M (hcS hMc).2 hFM)
      · intro g x hx
        rw [Submodule.mem_sSup_of_directed hne hd] at hx
        obtain ⟨M, hMc, hxM⟩ := hx
        exact le_sSup hMc ((hcS hMc).2 g hxM)
  obtain ⟨⟨hMtop, hMst⟩, hMmax⟩ := hM
  let Q := σ.V ⧸ M
  let A : T → Module.End ℂ Q := fun t => M.mapQ M (σ.ρ t) (hMst t)
  have hA : ∀ t x, A t (M.mkQ x) = M.mkQ (σ.ρ t x) := fun t x => rfl
  have : Nontrivial Q := Submodule.Quotient.nontrivial_iff.2 hMtop
  have hirr : ∀ W : Submodule ℂ Q, (∀ t, W ≤ W.comap (A t)) → W = ⊥ ∨ W = ⊤ := by
    intro W hW
    let W' := W.comap M.mkQ
    have hW'st : IsStableSubspace σ.ρ W' := by
      intro t x hx
      change M.mkQ (σ.ρ t x) ∈ W
      rw [← hA]
      exact hW t hx
    have hMW' : M ≤ W' := by
      intro x hx
      change M.mkQ x ∈ W
      have h0 : M.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero M).2 hx
      rw [h0]
      exact W.zero_mem
    by_cases htop : W' = ⊤
    · right
      rw [eq_top_iff]
      intro q _
      obtain ⟨x, rfl⟩ := M.mkQ_surjective q
      exact (htop ▸ Submodule.mem_top : x ∈ W')
    · left
      have hle : W' ≤ M := hMmax ⟨htop, hW'st⟩ hMW'
      rw [eq_bot_iff]
      intro q hq
      obtain ⟨x, rfl⟩ := M.mkQ_surjective q
      rw [Submodule.mem_bot]
      exact (Submodule.Quotient.mk_eq_zero M).2 (hle hq)
  have hQ : Module.rank ℂ Q ≤ ℵ₀ := (rank_quotient_le M).trans hV
  have hAcomm : ∀ s t, A s * A t = A t * A s := by
    intro s t
    refine LinearMap.ext fun q => ?_
    obtain ⟨x, rfl⟩ := M.mkQ_surjective q
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hA, hA, hA, hA, ← mul_apply_eq_comp, ← map_mul,
      hcomm, map_mul, mul_apply_eq_comp]
  obtain ⟨q, hq⟩ := exists_ne (0 : Q)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℂ Q, f q ≠ 0 := by
    by_contra h
    push Not at h
    exact hq ((Module.forall_dual_apply_eq_zero_iff ℂ q).1 h)
  obtain ⟨x, rfl⟩ := M.mkQ_surjective q
  refine ⟨f ∘ₗ M.mkQ, fun h => hf (by rw [← LinearMap.comp_apply, h, LinearMap.zero_apply]),
    fun t => ?_⟩
  obtain ⟨c, hc⟩ := schur_of_rank_le A hirr hQ (A t) (hAcomm t)
  refine ⟨c, fun v => ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hA, hc, Module.algebraMap_end_apply, map_smul,
    smul_eq_mul]

variable [IsTopologicalGroup T]

/-- A nonzero smooth representation of countable dimension of a commutative topological group, finitely generated as a representation, has a quotient character: a nonzero linear form $l$ and a smooth character $\chi$ with $l(\sigma(t) v) = \chi(t) l(v)$. -/
theorem exists_dual_char_of_fg (σ : SmoothRep T) (hcomm : ∀ s t : T, s * t = t * s)
    [Nontrivial σ.V] (hV : Module.rank ℂ σ.V ≤ ℵ₀) (F : Finset σ.V)
    (hF : ∀ M : Submodule ℂ σ.V, IsStableSubspace σ.ρ M → (F : Set σ.V) ⊆ M → M = ⊤) :
    ∃ (l : Module.Dual ℂ σ.V) (θ : T →* ℂˣ), l ≠ 0 ∧ IsOpen (θ.ker : Set T) ∧
      ∀ t v, l (σ.ρ t v) = θ t * l v := by
  obtain ⟨l, hl0, hl⟩ := σ.exists_dual_eigen_of_fg hcomm hV F hF
  obtain ⟨v₀, hv₀⟩ : ∃ v, l v ≠ 0 := by
    by_contra h
    push Not at h
    exact hl0 (LinearMap.ext h)
  let c : T → ℂ := fun t => l (σ.ρ t v₀) / l v₀
  have hc : ∀ t v, l (σ.ρ t v) = c t * l v := by
    intro t v
    obtain ⟨d, hd⟩ := hl t
    have h0 := hd v₀
    have : c t = d := by
      simp only [c, h0]
      field_simp
    rw [this, hd]
  have hc1 : c 1 = 1 := by
    simp only [c, map_one, one_apply_eq_self]
    exact div_self hv₀
  have hcmul : ∀ s t, c (s * t) = c s * c t := by
    intro s t
    have h := hc (s * t) v₀
    rw [map_mul, mul_apply_eq_comp, hc s, hc t, ← mul_assoc] at h
    exact (mul_right_cancel₀ hv₀ h).symm
  have hcne : ∀ t, c t ≠ 0 := by
    intro t h
    have := hcmul t t⁻¹
    rw [mul_inv_cancel, hc1, h, zero_mul] at this
    exact one_ne_zero this
  let θ : T →* ℂˣ :=
    { toFun := fun t => Units.mk0 (c t) (hcne t)
      map_one' := Units.ext hc1
      map_mul' := fun s t => Units.ext (hcmul s t) }
  refine ⟨l, θ, hl0, ?_, fun t v => hc t v⟩
  refine Subgroup.isOpen_mono (H₁ := vecStabilizer σ.ρ v₀) ?_ (σ.smooth v₀)
  intro t ht
  rw [mem_vecStabilizer] at ht
  rw [MonoidHom.mem_ker]
  refine Units.ext ?_
  change c t = 1
  simp only [c, ht]
  exact div_self hv₀

end SmoothRep

end Eigen

section Embedding

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

open GL2 SmoothRep

attribute [local instance] secondCountableTopology_GL

namespace SmoothRep

/-- The Jacquet module of an irreducible smooth representation of $GL_2(K)$ has countable dimension. -/
theorem jacquetN_rank_le (π : SmoothRep (GL (Fin 2) K)) (hπ : π.IsIrreducible) :
    Module.rank ℂ π.jacquetN.V ≤ ℵ₀ :=
  (LinearMap.rank_le_of_surjective _ (π.jacquetMk_surjective _ _ _)).trans (π.rank_le_aleph0 hπ)

/-- The Jacquet module of an irreducible smooth representation of $GL_2(K)$ is finitely generated as a representation of the torus. -/
theorem jacquetN_fg (π : SmoothRep (GL (Fin 2) K)) (hπ : π.IsIrreducible) :
    ∃ F : Finset π.jacquetN.V, ∀ M : Submodule ℂ π.jacquetN.V,
      IsStableSubspace π.jacquetN.ρ M → (F : Set π.jacquetN.V) ⊆ M → M = ⊤ := by
  classical
  have := hπ.1
  obtain ⟨v, hv⟩ := exists_ne (0 : π.V)
  have := π.finiteIndex_stabIn (isCompact_maxCompact (K := K)) v
  have := Fintype.ofFinite (maxCompact K ⧸ π.stabIn (maxCompact K) v)
  let x : maxCompact K ⧸ π.stabIn (maxCompact K) v → π.jacquetN.V := fun q =>
    π.jacquetNMk (π.ρ ((Quotient.out q : maxCompact K) : GL (Fin 2) K) v)
  refine ⟨Finset.univ.image x, fun M hMst hFM => ?_⟩
  have hW : ∀ g, π.jacquetNMk (π.ρ g v) ∈ M := by
    intro g
    obtain ⟨b, k, hk, rfl⟩ := exists_borel_mul_maxCompact g
    obtain ⟨t, n, hn, hb⟩ := borel_eq_torus_mul_unipotent b
    let q : maxCompact K ⧸ π.stabIn (maxCompact K) v := ((⟨k, hk⟩ : maxCompact K) : _)
    have hkq : π.ρ k v = π.ρ ((Quotient.out q : maxCompact K) : GL (Fin 2) K) v :=
      π.ρ_eq_of_mk_eq (fun s hs => (π.mem_stabIn s).1 hs) (g := ⟨k, hk⟩)
        (QuotientGroup.out_eq' q).symm
    rw [hb, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hkq]
    change π.jacquetN.ρ t (π.jacquetNMk (π.ρ n _)) ∈ M
    rw [π.jacquetMk_ρ_of_mem _ hn]
    exact hMst t (hFM (Finset.mem_image_of_mem x (Finset.mem_univ q)))
  let O := Submodule.span ℂ (Set.range fun g => π.ρ g v)
  have hO : IsStableSubspace π.ρ O := by
    intro g
    refine Submodule.span_le.2 ?_
    rintro _ ⟨h, rfl⟩
    exact Submodule.subset_span ⟨g * h, by simp [map_mul]⟩
  have hOtop : O = ⊤ := by
    refine (hπ.2 O hO).resolve_left fun h => hv ?_
    have : v ∈ O := Submodule.subset_span ⟨1, by simp⟩
    rw [h] at this
    exact this
  have hOW : O ≤ M.comap π.jacquetNMk := Submodule.span_le.2 (by
    rintro _ ⟨g, rfl⟩
    exact hW g)
  rw [eq_top_iff]
  intro y _
  obtain ⟨u, rfl⟩ := π.jacquetMk_surjective _ _ _ y
  exact hOW (hOtop ▸ Submodule.mem_top)

/-- **Jacquet**. An irreducible smooth representation of $GL_2(K)$ with nonzero Jacquet module embeds in a principal series representation. -/
theorem exists_injective_principalSeriesInd_of_irreducible (π : SmoothRep (GL (Fin 2) K))
    (hπ : π.IsIrreducible) (hc : ¬ π.IsJacquetCuspidal) :
    ∃ (α₁ α₂ : Kˣ →* ℂˣ) (hα₁ : IsSmoothChar K α₁) (hα₂ : IsSmoothChar K α₂)
      (Φ : IntertwiningMap π.ρ (principalSeriesInd α₁ α₂ hα₁ hα₂).ρ), Function.Injective Φ := by
  have := not_subsingleton_iff_nontrivial.1 hc
  obtain ⟨F, hF⟩ := π.jacquetN_fg hπ
  obtain ⟨l, θ, hl0, hθ, hl⟩ :=
    π.jacquetN.exists_dual_char_of_fg torus_mul_comm (π.jacquetN_rank_le hπ) F hF
  obtain ⟨α₁, α₂, hα₁, hα₂, he⟩ := exists_torusChar_eq θ hθ
  have hl' : ∀ t v, l (π.jacquetN.ρ t v) = torusChar α₁ α₂ t * l v := by
    rw [he]
    exact hl
  let φ := charHom _ (isOpen_ker_torusChar hα₁ hα₂) l hl'
  refine ⟨α₁, α₂, hα₁, hα₂, (π.jacquetFrobenius hα₁ hα₂).symm φ, hπ.injective _ ?_⟩
  rw [LinearEquiv.map_ne_zero_iff]
  exact charHom_ne_zero _ _ hl' hl0

/-- An irreducible smooth representation of $GL_2(K)$ with nonzero Jacquet module is admissible. -/
theorem isAdmissible_of_not_isJacquetCuspidal (π : SmoothRep (GL (Fin 2) K))
    (hπ : π.IsIrreducible) (hc : ¬ π.IsJacquetCuspidal) : π.IsAdmissible := by
  obtain ⟨α₁, α₂, hα₁, hα₂, Φ, hΦ⟩ := π.exists_injective_principalSeriesInd_of_irreducible hπ hc
  intro U hU
  have := principalSeriesInd_isAdmissible hα₁ hα₂ U hU
  let f : fixedVectors π.ρ U →ₗ[ℂ] fixedVectors (principalSeriesInd α₁ α₂ hα₁ hα₂).ρ U :=
    { toFun := fun w => ⟨Φ w.1, fun g hg => by rw [← Φ.isIntertwining, w.2 g hg]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  exact FiniteDimensional.of_injective f fun a b hab =>
    Subtype.ext (hΦ (congrArg Subtype.val hab))

end SmoothRep

end Embedding

section Average

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace SmoothRep

/-- The normalized average over a compact subgroup $U$ is the normalized sum over the cosets of a subgroup of finite index that fixes the vector. -/
theorem nAverage_eq_of_le (π : SmoothRep G) {U : Subgroup G} (hU : IsCompact (U : Set G))
    {w : π.V} (S : Subgroup U) [S.FiniteIndex] (hS : S ≤ π.stabIn U w) :
    π.nAverage U w = ((S.index : ℂ))⁻¹ • π.cosetSum U S w := by
  have := π.finiteIndex_stabIn hU w
  have hmul := Subgroup.relIndex_mul_index hS
  have h1 : (S.relIndex (π.stabIn U w) : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    intro h0
    rw [h0, zero_mul] at hmul
    exact Subgroup.FiniteIndex.index_ne_zero hmul.symm
  rw [π.cosetSum_of_le hS (fun t ht => (π.mem_stabIn t).1 ht), nAverage, ← hmul,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have h2 : ((π.stabIn U w).index : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
  rw [← Subgroup.index_eq_card, Nat.cast_mul]
  field_simp

/-- The average over a compact subgroup `U`, as a linear map. -/
noncomputable def avgProj (π : SmoothRep G) {U : Subgroup G} (hU : IsCompact (U : Set G)) :
    π.V →ₗ[ℂ] π.V where
  toFun := π.nAverage U
  map_add' v w := by
    have := π.finiteIndex_stabIn hU v
    have := π.finiteIndex_stabIn hU w
    let S := π.stabIn U v ⊓ π.stabIn U w
    have hSv : S ≤ π.stabIn U v := inf_le_left
    have hSw : S ≤ π.stabIn U w := inf_le_right
    have hSvw : S ≤ π.stabIn U (v + w) := by
      intro s hs
      rw [π.mem_stabIn]
      rw [map_add, (π.mem_stabIn s).1 (hSv hs), (π.mem_stabIn s).1 (hSw hs)]
    rw [π.nAverage_eq_of_le hU S hSvw, π.nAverage_eq_of_le hU S hSv,
      π.nAverage_eq_of_le hU S hSw, cosetSum_add, smul_add]
  map_smul' c v := by
    have := π.finiteIndex_stabIn hU v
    have hS : π.stabIn U v ≤ π.stabIn U (c • v) := by
      intro s hs
      rw [π.mem_stabIn]
      rw [map_smul, (π.mem_stabIn s).1 hs]
    rw [π.nAverage_eq_of_le hU _ hS, π.nAverage_eq_of_le hU _ le_rfl, cosetSum_smul,
      RingHom.id_apply, smul_comm]

/-- The average over $U$ evaluated at a vector. -/
theorem avgProj_apply (π : SmoothRep G) {U : Subgroup G} (hU : IsCompact (U : Set G))
    (v : π.V) : π.avgProj hU v = π.nAverage U v :=
  rfl

/-- The average over $U$ is invariant under $U$ on the right. -/
theorem avgProj_ρ (π : SmoothRep G) {U : Subgroup G} (hU : IsCompact (U : Set G))
    {k : G} (hk : k ∈ U) (v : π.V) : π.avgProj hU (π.ρ k v) = π.avgProj hU v := by
  have := π.finiteIndex_stabIn hU v
  let S := (π.stabIn U v).normalCore
  have hSv : S ≤ π.stabIn U v := Subgroup.normalCore_le _
  have hSk : S ≤ π.stabIn U (π.ρ k v) := by
    intro s hs
    have h := hs (⟨k, hk⟩ : U)⁻¹
    rw [π.mem_stabIn] at h ⊢
    have e : (s : G) = k * (((⟨k, hk⟩ : U)⁻¹ * s * ((⟨k, hk⟩ : U)⁻¹)⁻¹ : U) : G) * k⁻¹ := by
      simp [mul_assoc]
    rw [e, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← mul_apply_eq_comp (π.ρ k⁻¹),
      ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, h]
  rw [avgProj_apply, avgProj_apply, π.nAverage_eq_of_le hU S hSk, π.nAverage_eq_of_le hU S hSv]
  congr 1
  exact π.cosetSum_ρ_of_normal (fun s hs => (π.mem_stabIn s).1 (hSv hs)) ⟨k, hk⟩

end SmoothRep

end Average

section Cuspidal

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

open GL2 SmoothRep

attribute [local instance] secondCountableTopology_GL

namespace SmoothRep

/-- An irreducible smooth representation of $GL_2(K)$ with zero Jacquet module is admissible: its coefficients are compactly supported modulo the centre, and the averaging over a compact open subgroup bounds the fixed vectors. -/
theorem isAdmissible_of_isJacquetCuspidal (π : SmoothRep (GL (Fin 2) K))
    (hπ : π.IsIrreducible) (hc : π.IsJacquetCuspidal) : π.IsAdmissible := by
  classical
  have hsc := π.isSupercuspidal_of_isJacquetCuspidal hc
  have := hπ.1
  have hcent : ∀ z : Kˣ, ∃ a : ℂ, ∀ w, π.ρ (scalarGL K 2 z) w = a • w := by
    intro z
    obtain ⟨a, ha⟩ := schur_of_rank_le (fun g => π.ρ g) hπ.2 (π.rank_le_aleph0 hπ)
      (π.ρ (scalarGL K 2 z)) (fun g => by rw [← map_mul, ← map_mul, scalarGL_mul_comm])
    exact ⟨a, fun w => by rw [ha, Module.algebraMap_end_apply]⟩
  intro U₀ hU₀
  obtain ⟨U, hUle, hUo, hUc⟩ := exists_isCompact_isOpen_le U₀ hU₀
  suffices h : FiniteDimensional ℂ (fixedVectors π.ρ U) from
    Submodule.finiteDimensional_of_le
      (show fixedVectors π.ρ U₀ ≤ fixedVectors π.ρ U from fun w hw g hg => hw g (hUle hg))
  let F := fixedVectors π.ρ U
  let e := π.avgProj hUc
  have he1 : ∀ w, e w ∈ F := π.nAverage_mem_fixedVectors hUc
  have he2 : ∀ w ∈ F, e w = w := fun w hw =>
    π.map_nAverage hUc LinearMap.id (fun g hg => hw g hg)
  let E : π.V →ₗ[ℂ] F := e.codRestrict F he1
  have hE : ∀ w, (E w : π.V) = e w := fun w => rfl
  obtain ⟨v, hv⟩ := exists_ne (0 : π.V)
  let O := Submodule.span ℂ (Set.range fun g => π.ρ g v)
  have hO : IsStableSubspace π.ρ O := by
    intro g
    refine Submodule.span_le.2 ?_
    rintro _ ⟨h, rfl⟩
    exact Submodule.subset_span ⟨g * h, by simp [map_mul]⟩
  have hOtop : O = ⊤ := by
    refine (hπ.2 O hO).resolve_left fun h => hv ?_
    have : v ∈ O := Submodule.subset_span ⟨1, by simp⟩
    rw [h] at this
    exact this
  let s : Set F := Set.range fun g => E (π.ρ g v)
  have hs : Submodule.span ℂ s = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w = E w.1 := Subtype.ext (he2 w.1 w.2).symm
    have : w.1 ∈ O := hOtop ▸ Submodule.mem_top
    rw [hw]
    have h2 : E w.1 ∈ O.map E := Submodule.mem_map_of_mem this
    rw [Submodule.map_span, ← Set.range_comp] at h2
    exact h2
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent ℂ s
  let B := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan, hs])
  let lam : Module.Dual ℂ F := B.constr ℂ fun _ => 1
  let lam' : Module.Dual ℂ π.V := lam ∘ₗ E
  have hlam' : lam' ∈ smoothVectors π.ρ.dual := by
    refine Subgroup.isOpen_mono (H₁ := U) (fun k hk => ?_) hUo
    rw [mem_vecStabilizer]
    refine LinearMap.ext fun w => ?_
    rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply]
    change lam (E (π.ρ k⁻¹ w)) = lam (E w)
    congr 1
    exact Subtype.ext (π.avgProj_ρ hUc (U.inv_mem hk) w)
  obtain ⟨C, hCc, hC⟩ := hsc v ⟨lam', hlam'⟩
  obtain ⟨t, ht⟩ := hCc.elim_finite_subcover
    (fun i : GL (Fin 2) K => i • (vecStabilizer π.ρ v : Set (GL (Fin 2) K)))
    (fun i => (π.smooth v).leftCoset i)
    (fun c _ => Set.mem_iUnion.2 ⟨c, ⟨1, (vecStabilizer π.ρ v).one_mem, mul_one c⟩⟩)
  have hct : ∀ c ∈ C, ∃ i ∈ t, π.ρ c v = π.ρ i v := by
    intro c hc
    have := ht hc
    simp only [Set.mem_iUnion] at this
    obtain ⟨i, hi, x, hx, rfl⟩ := this
    refine ⟨i, hi, ?_⟩
    change π.ρ (i * x) v = _
    rw [map_mul, mul_apply_eq_comp, (mem_vecStabilizer _ _ _).1 hx]
  let P : Submodule ℂ F := Submodule.span ℂ ((t.image fun i => E (π.ρ i v) : Finset F) : Set F)
  have hbP : b ⊆ P := by
    intro x hx
    obtain ⟨g, rfl⟩ := hbs hx
    have h1 : lam (E (π.ρ g v)) = 1 := by
      have := B.constr_basis ℂ (fun _ => (1 : ℂ)) ⟨_, hx⟩
      rwa [Module.Basis.mk_apply] at this
    have hne : π.coeff v lam' g ≠ 0 := by
      change lam (E (π.ρ g v)) ≠ 0
      rw [h1]
      exact one_ne_zero
    obtain ⟨c, hcC, z, rfl⟩ := hC g hne
    obtain ⟨i, hit, hci⟩ := hct c hcC
    obtain ⟨a, ha⟩ := hcent z
    change E (π.ρ (c * scalarGL K 2 z) v) ∈ P
    rw [map_mul, mul_apply_eq_comp, ha, map_smul, map_smul, hci]
    refine P.smul_mem a (Submodule.subset_span ?_)
    rw [Finset.coe_image]
    exact Set.mem_image_of_mem _ hit
  have hP : P = ⊤ := by
    rw [eq_top_iff, ← hs, ← hbspan]
    exact Submodule.span_le.2 hbP
  rw [FiniteDimensional, Module.finite_def, ← hP]
  exact Submodule.fg_span (Finset.finite_toSet _)

/-- **Irreducible smooth representations are admissible** (Jacquet). Each irreducible smooth representation of $GL_2(K)$ is admissible. -/
theorem isAdmissible_of_isIrreducible (π : SmoothRep (GL (Fin 2) K)) (hπ : π.IsIrreducible) :
    π.IsAdmissible := by
  by_cases hc : π.IsJacquetCuspidal
  · exact π.isAdmissible_of_isJacquetCuspidal hπ hc
  · exact π.isAdmissible_of_not_isJacquetCuspidal hπ hc

end SmoothRep

end Cuspidal

end Langlands

namespace Langlands.LocalGL2

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The fact `Langlands.LocalGL2.CompactCoeffAdmissible`: an irreducible smooth representation of
$GL_2(K)$ with a compact coefficient is admissible, since each irreducible smooth representation
is. -/
theorem compactCoeffAdmissible_holds : CompactCoeffAdmissible K :=
  fun π hπ _ _ _ _ => π.isAdmissible_of_isIrreducible hπ

end Langlands.LocalGL2
