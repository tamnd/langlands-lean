/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.TraceFormula.Classes
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Support

/-!
# The Selberg trace formula for a cocompact discrete subgroup

This file proves the Selberg trace formula for a cocompact discrete subgroup $\Gamma$ of a topological group $G$ with a compact open subgroup $K$ (corpus T7-02, spec 07.8), in the form of a sum over the double cosets. This is the setting of a totally disconnected group, such as $GL_n$ of a nonarchimedean local field or of the finite adeles. A bi-$K$-invariant function $f$ with compact support acts on the functions on the finite set $\Gamma \backslash G / K$ by the operator $R(f)$, and
$$\operatorname{tr} R(f) = \sum_{x \in \Gamma \backslash G / K} \sum_{\gamma \in \Gamma} f(x^{-1} \gamma x).$$
The functions on $\Gamma \backslash G / K$ are the $K$-fixed vectors of $L^2(\Gamma \backslash G)$, and with the Haar measure of volume $1$ on $K$ the operator $R(f)$ is the action of $f$ by right convolution. So this is the trace of $R(f)$ on $L^2(\Gamma \backslash G)$.

## Main definitions

* `Langlands.TraceFormula.IsBiInvariant`: bi-$K$-invariant functions.
* `Langlands.TraceFormula.heckeKer`: the kernel $f(x^{-1} y)$ on $G / K$.
* `Langlands.TraceFormula.IsCocompact`: $G = \Gamma C$ for a compact set $C$.
* `Langlands.TraceFormula.IsNeat`: no element of $\Gamma$ other than $1$ is conjugate into $K$.
* `Langlands.TraceFormula.heckeOp`: the operator $R(f)$ on the functions on $\Gamma \backslash G / K$.

## Main results

* `Langlands.TraceFormula.finite_quotient`: $\Gamma \backslash G / K$ is finite when $\Gamma$ is cocompact and $K$ is open.
* `Langlands.TraceFormula.isNeat_of_torsionFree`: a discrete torsion free subgroup is neat with respect to a compact subgroup.
* `Langlands.TraceFormula.trace_heckeOp`: the trace formula for a neat cocompact subgroup.
* `Langlands.TraceFormula.trace_heckeOp_of_torsionFree`: the trace formula for a discrete torsion free cocompact subgroup.
* `Langlands.TraceFormula.trace_heckeOp_eq_sum_conjClasses`: the trace formula by conjugacy classes, $\operatorname{tr} R(f) = \sum_{[\gamma]} \sum_{x \in \Gamma_\gamma \backslash G / K} f(x^{-1} \gamma x)$.

## Proof notes

The kernel $f(x^{-1} y)$ is well defined on $G / K$ because $f$ is bi-$K$-invariant, and it is invariant under $\Gamma$. Its rows are finite: the cosets $y K$ with $f(x^{-1} y) \neq 0$ lie in the image of the compact set $x \operatorname{supp} f$ in the discrete space $G / K$. The space $\Gamma \backslash G / K$ is finite because it is the image of the compact set $C$. A neat subgroup acts freely on $G / K$, so the pre-trace formula `Langlands.TraceFormula.trace_kerOp_of_free` applies, and its form by conjugacy classes `Langlands.TraceFormula.trace_kerOp_eq_sum_conjClasses`. For a discrete torsion free $\Gamma$, the group $\Gamma \cap x K x^{-1}$ is compact and discrete, so finite, so trivial.

## Still open

* The orbital integrals: the inner sum over $\Gamma_\gamma \backslash G / K$ is $\operatorname{vol}(\Gamma_\gamma \backslash G_\gamma) O_\gamma(f)$, which needs the Haar measures of $G_\gamma$ and $G$.
* The spectral side: the decomposition of $L^2(\Gamma \backslash G)$ into irreducible representations with finite multiplicities, and $\operatorname{tr} R(f) = \sum_\pi m(\pi) \operatorname{tr} \pi(f)$.
* A subgroup $\Gamma$ with torsion, where the action on $G / K$ is not free. The general pre-trace formula `Langlands.TraceFormula.trace_kerOp` still applies.
* A real Lie group $G$, where $\Gamma \backslash G / K$ is not finite and $R(f)$ is an operator of trace class.

## References

* A. Selberg, Harmonic analysis and discontinuous groups in weakly symmetric Riemannian spaces with applications to Dirichlet series, J. Indian Math. Soc. 20 (1956).
* J. Arthur, An introduction to the trace formula, Clay Math. Proc. 4 (2005), section 1.
* S. Gelbart, Lectures on the Arthur-Selberg trace formula, AMS University Lecture Series 9 (1996), lecture 1.
-/

namespace Langlands

namespace TraceFormula

open Function MulAction

universe u

variable {G : Type u} [Group G]

section Kernel

variable (K : Subgroup G)

/-- A function on $G$ is bi-$K$-invariant when $f(k g) = f(g) = f(g k)$ for $k \in K$. -/
def IsBiInvariant (f : G → ℂ) : Prop :=
  ∀ k ∈ K, ∀ g : G, f (k * g) = f g ∧ f (g * k) = f g

variable {K} {f : G → ℂ}

/-- The kernel of a bi-$K$-invariant function $f$ on $G / K$: $k_f(x K, y K) = f(x^{-1} y)$. -/
def heckeKer (hf : IsBiInvariant K f) (a b : G ⧸ K) : ℂ :=
  Quotient.liftOn₂' a b (fun x y => f (x⁻¹ * y)) fun a₁ a₂ b₁ b₂ h₁ h₂ => by
    rw [QuotientGroup.leftRel_apply] at h₁ h₂
    have e : b₁⁻¹ * b₂ = (a₁⁻¹ * b₁)⁻¹ * (a₁⁻¹ * a₂) * (a₂⁻¹ * b₂) := by group
    rw [e, (hf _ h₂ _).2, (hf _ (K.inv_mem h₁) _).1]

/-- The kernel $k_f$ on cosets. -/
theorem heckeKer_mk (hf : IsBiInvariant K f) (x y : G) :
    heckeKer hf (x : G ⧸ K) (y : G ⧸ K) = f (x⁻¹ * y) := rfl

variable (Γ : Subgroup G)

/-- The kernel $k_f$ is invariant under the left action of `Γ` on $G / K$, and its rows are finite when $K$ is open and $f$ has compact support. -/
theorem isKernel_heckeKer [TopologicalSpace G] [IsTopologicalGroup G] (hK : IsOpen (K : Set G))
    (hf : IsBiInvariant K f) (hc : HasCompactSupport f) : IsKernel Γ (heckeKer hf) where
  inv γ a b := by
    induction a using QuotientGroup.induction_on with | H x => ?_
    induction b using QuotientGroup.induction_on with | H y => ?_
    change f (((γ : G) * x)⁻¹ * ((γ : G) * y)) = f (x⁻¹ * y)
    simp [mul_assoc]
  fin a := by
    induction a using QuotientGroup.induction_on with | H x => ?_
    have : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology hK
    refine ((hc.isCompact.image (f := fun y : G => x * y) (by fun_prop)).image
      QuotientGroup.continuous_mk).finite_of_discrete.subset ?_
    intro b hb
    induction b using QuotientGroup.induction_on with | H y => ?_
    refine ⟨y, ⟨x⁻¹ * y, subset_tsupport _ hb, mul_inv_cancel_left x y⟩, rfl⟩

end Kernel

section Quotient

variable (Γ K : Subgroup G)

/-- `Γ` is cocompact: there is a compact set $C$ with $G = \Gamma C$. -/
def IsCocompact [TopologicalSpace G] : Prop :=
  ∃ C : Set G, IsCompact C ∧ ∀ g : G, ∃ γ ∈ Γ, γ * g ∈ C

/-- `Γ` is neat with respect to `K`: no element of `Γ` other than $1$ is conjugate into $K$. Then `Γ` acts freely on $G / K$. -/
def IsNeat : Prop :=
  ∀ (x : G) (γ : Γ), x⁻¹ * γ * x ∈ K → γ = 1

variable {Γ K}

/-- The action of `Γ` on $G / K$ in coordinates. -/
theorem smul_mk (γ : Γ) (x : G) : γ • (x : G ⧸ K) = ((γ * x : G) : G ⧸ K) := rfl

/-- For a cocompact subgroup `Γ` and an open subgroup $K$, the double coset space $\Gamma \backslash G / K$ is finite. -/
theorem finite_quotient [TopologicalSpace G] [IsTopologicalGroup G] (hK : IsOpen (K : Set G))
    (hΓ : IsCocompact Γ) : Finite (orbitRel.Quotient Γ (G ⧸ K)) := by
  obtain ⟨C, hC, hg⟩ := hΓ
  have : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology hK
  have hfin : ((QuotientGroup.mk : G → G ⧸ K) '' C).Finite :=
    (hC.image QuotientGroup.continuous_mk).finite_of_discrete
  refine Set.finite_univ_iff.1 ((hfin.image fun a => (Quotient.mk'' a :
    orbitRel.Quotient Γ (G ⧸ K))).subset fun q _ => ?_)
  induction q using Quotient.inductionOn' with | h a => ?_
  induction a using QuotientGroup.induction_on with | H g => ?_
  obtain ⟨γ, hγ, hgC⟩ := hg g
  refine ⟨((γ * g : G) : G ⧸ K), ⟨γ * g, hgC, rfl⟩, Quotient.sound' (orbitRel_apply.2 ?_)⟩
  exact ⟨⟨γ, hγ⟩, rfl⟩

/-- A neat subgroup acts freely on $G / K$. -/
theorem IsNeat.eq_one (h : IsNeat Γ K) {γ : Γ} {a : G ⧸ K} (ha : γ • a = a) : γ = 1 := by
  induction a using QuotientGroup.induction_on with | H x => ?_
  rw [smul_mk, QuotientGroup.eq] at ha
  refine h x γ ?_
  have := K.inv_mem ha
  simpa [mul_assoc] using this

/-- A discrete torsion free subgroup is neat with respect to each compact subgroup: the intersection $\Gamma \cap x K x^{-1}$ is compact and discrete, so it is finite, so it is trivial. -/
theorem isNeat_of_torsionFree [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [DiscreteTopology Γ] (hK : IsCompact (K : Set G)) (htf : ∀ γ : Γ, IsOfFinOrder γ → γ = 1) :
    IsNeat Γ K := by
  intro x γ hγ
  let H : Subgroup Γ := (K.comap (MulAut.conj x⁻¹).toMonoidHom).comap Γ.subtype
  have hmem : ∀ δ : Γ, δ ∈ H ↔ x⁻¹ * δ * x ∈ K := fun δ => by
    change (MulAut.conj x⁻¹) (δ : G) ∈ K ↔ _
    rw [MulAut.conj_apply, inv_inv]
  let e : G ≃ₜ G := (Homeomorph.mulLeft x⁻¹).trans (Homeomorph.mulRight x)
  have hc : IsCompact ((Subtype.val : Γ → G) ⁻¹' (e ⁻¹' K)) :=
    (Subgroup.isClosed_of_discreteTopology (U := Γ)).isClosedEmbedding_subtypeVal
      |>.isCompact_preimage (e.isCompact_preimage.2 hK)
  have hset : ((H : Set Γ)) = (Subtype.val : Γ → G) ⁻¹' (e ⁻¹' K) := by
    ext δ
    simp [hmem, e, mul_assoc]
  have : Finite H := by
    have := hc.finite_of_discrete
    rw [← hset] at this
    exact this.to_subtype
  have hfo := isOfFinOrder_of_finite (⟨γ, (hmem γ).2 hγ⟩ : H)
  exact htf γ (H.subtype.isOfFinOrder hfo)

end Quotient

section Trace

variable (Γ : Subgroup G) {K : Subgroup G} {f : G → ℂ}
variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The Hecke operator $R(f)$ of a bi-$K$-invariant function $f$ with compact support on the functions on $\Gamma \backslash G / K$: $(R(f) \varphi)(x) = \sum_{y \in G / K} f(x^{-1} y) \varphi(y)$. With the Haar measure of $G$ for which $K$ has volume $1$, this is the operator $\varphi \mapsto \int_G f(y) \varphi(x y) \, dy$ on the $K$-fixed vectors of $L^2(\Gamma \backslash G)$. -/
noncomputable def heckeOp (hK : IsOpen (K : Set G)) (hf : IsBiInvariant K f)
    (hc : HasCompactSupport f) : invFun Γ (G ⧸ K) →ₗ[ℂ] invFun Γ (G ⧸ K) :=
  kerOp (isKernel_heckeKer Γ hK hf hc)

/-- The Hecke operator in coordinates. -/
theorem heckeOp_apply (hK : IsOpen (K : Set G)) (hf : IsBiInvariant K f)
    (hc : HasCompactSupport f) (φ : invFun Γ (G ⧸ K)) (x : G) :
    (heckeOp Γ hK hf hc φ : G ⧸ K → ℂ) x = ∑ᶠ b : G ⧸ K, f (x⁻¹ * b.out) * (φ : G ⧸ K → ℂ) b := by
  rw [heckeOp, kerOp_apply]
  congr 1
  funext b
  have : heckeKer hf (x : G ⧸ K) b = f (x⁻¹ * b.out) := by
    conv_lhs => rw [← QuotientGroup.out_eq' b]
    rfl
  rw [this]

/-- **The Selberg trace formula for a cocompact discrete subgroup** (T7-02), in the form of a sum over the double cosets. Let `Γ` be a cocompact subgroup of $G$, $K$ an open subgroup with respect to which `Γ` is neat, and $f$ a bi-$K$-invariant function with compact support. Then $\Gamma \backslash G / K$ is finite and
$$\operatorname{tr} R(f) = \sum_{x \in \Gamma \backslash G / K} \sum_{\gamma \in \Gamma} f(x^{-1} \gamma x).$$ -/
theorem trace_heckeOp (hK : IsOpen (K : Set G)) (hΓ : IsCocompact Γ) (hn : IsNeat Γ K)
    (hf : IsBiInvariant K f) (hc : HasCompactSupport f) :
    LinearMap.trace ℂ _ (heckeOp Γ hK hf hc) =
      ∑ᶠ q : orbitRel.Quotient Γ (G ⧸ K), ∑ᶠ γ : Γ, f (q.out.out⁻¹ * γ * q.out.out) := by
  have := finite_quotient hK hΓ
  rw [heckeOp, trace_kerOp_of_free _ fun γ a => hn.eq_one]
  congr 1
  funext q
  congr 1
  funext γ
  conv_lhs => rw [← QuotientGroup.out_eq' q.out, smul_mk]
  rw [heckeKer_mk, mul_assoc]

/-- **The Selberg trace formula for a discrete torsion free cocompact subgroup** (T7-02). Here $G$ is Hausdorff, `Γ` is discrete, torsion free and cocompact, and $K$ is a compact open subgroup. -/
theorem trace_heckeOp_of_torsionFree [T2Space G] [DiscreteTopology Γ] (hK : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) (hΓ : IsCocompact Γ) (htf : ∀ γ : Γ, IsOfFinOrder γ → γ = 1)
    (hf : IsBiInvariant K f) (hc : HasCompactSupport f) :
    LinearMap.trace ℂ _ (heckeOp Γ hK hf hc) =
      ∑ᶠ q : orbitRel.Quotient Γ (G ⧸ K), ∑ᶠ γ : Γ, f (q.out.out⁻¹ * γ * q.out.out) :=
  trace_heckeOp Γ hK hΓ (isNeat_of_torsionFree hKc htf) hf hc

/-- **The Selberg trace formula by conjugacy classes** (T7-02). Under the assumptions of `Langlands.TraceFormula.trace_heckeOp`,
$$\operatorname{tr} R(f) = \sum_{[\gamma]} \sum_{x \in \Gamma_\gamma \backslash G / K} f(x^{-1} \gamma x),$$
where $[\gamma]$ runs over the conjugacy classes of `Γ` and $\Gamma_\gamma$ is the centralizer of $\gamma$ in `Γ`. Only finitely many terms are nonzero. -/
theorem trace_heckeOp_eq_sum_conjClasses (hK : IsOpen (K : Set G)) (hΓ : IsCocompact Γ)
    (hn : IsNeat Γ K) (hf : IsBiInvariant K f) (hc : HasCompactSupport f) :
    LinearMap.trace ℂ _ (heckeOp Γ hK hf hc) =
      ∑ᶠ c : orbitRel.Quotient (ConjAct Γ) Γ,
        ∑ᶠ z : orbitRel.Quotient (Subgroup.centralizer ({c.out} : Set Γ)) (G ⧸ K),
          f (z.out.out⁻¹ * c.out * z.out.out) := by
  have := finite_quotient hK hΓ
  rw [heckeOp, trace_kerOp_eq_sum_conjClasses _ fun γ a => hn.eq_one]
  congr 1
  funext c
  congr 1
  funext z
  conv_lhs => rw [← QuotientGroup.out_eq' z.out, smul_mk]
  rw [heckeKer_mk, mul_assoc]

/-- **The Selberg trace formula by conjugacy classes, for a discrete torsion free cocompact subgroup** (T7-02). -/
theorem trace_heckeOp_eq_sum_conjClasses_of_torsionFree [T2Space G] [DiscreteTopology Γ]
    (hK : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (hΓ : IsCocompact Γ)
    (htf : ∀ γ : Γ, IsOfFinOrder γ → γ = 1) (hf : IsBiInvariant K f) (hc : HasCompactSupport f) :
    LinearMap.trace ℂ _ (heckeOp Γ hK hf hc) =
      ∑ᶠ c : orbitRel.Quotient (ConjAct Γ) Γ,
        ∑ᶠ z : orbitRel.Quotient (Subgroup.centralizer ({c.out} : Set Γ)) (G ⧸ K),
          f (z.out.out⁻¹ * c.out * z.out.out) :=
  trace_heckeOp_eq_sum_conjClasses Γ hK hΓ (isNeat_of_torsionFree hKc htf) hf hc

end Trace

end TraceFormula

end Langlands
