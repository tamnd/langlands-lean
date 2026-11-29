/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.CIndSupercuspidal
import Langlands.Local.CIndIrreducible
import Langlands.Local.CompactCoeffProof
import Mathlib.RepresentationTheory.Irreducible

/-!
# Compact induction of finite-dimensional representations

Let $G$ be a topological group, $J$ an open subgroup of $G$ and $\Lambda$ a representation of $J$ on a complex vector space $W$ with open kernel. This file defines the compactly induced representation $c\text{-}\mathrm{Ind}_J^G \Lambda$ on the functions $f : G \to W$ with $f(jg) = \Lambda(j) f(g)$, that are smooth on the right and supported on finitely many cosets $J s$. For a character this is `Langlands.SmoothRep.cInd`. The types of Bushnell and Henniart for $GL_2$ of level zero and of even level are representations of dimension $q - 1$ and $q$, so they need this generality.

The file proves the two halves of BH 11.4. Let $Z$ be a subgroup of the centre such that $J$ is compact modulo $Z$, and assume that $W$ has finite dimension and that $\Lambda$ is irreducible. If each $g$ that intertwines $\Lambda$ lies in $J$, then $c\text{-}\mathrm{Ind}_J^G \Lambda$ is irreducible. If $c\text{-}\mathrm{Ind}_J^G \Lambda$ is admissible, then it is supercuspidal. For $GL_2(K)$ each irreducible representation is admissible, so both conclusions follow from the hypothesis on the intertwining.

## Main definitions

* `Langlands.cIndRepSpace`, `Langlands.SmoothRep.cIndRep`: the space and the representation $c\text{-}\mathrm{Ind}_J^G \Lambda$.
* `Langlands.cIndRepBasic`: the vector that is $j \mapsto \Lambda(j) w$ on $J$ and $0$ outside $J$.
* `Langlands.IntertwinesRep`: $g$ intertwines $\Lambda$, that is, some nonzero $T : W \to W$ has $T \circ \Lambda(x) = \Lambda(g x g^{-1}) \circ T$ on $J \cap g^{-1} J g$.

## Main results

* `Langlands.eq_sum_translate_cIndRepBasic`, `Langlands.span_translate_cIndRepBasic`: the translates of the vectors `cIndRepBasic` span $c\text{-}\mathrm{Ind}_J^G \Lambda$.
* `Langlands.eq_smul_one_of_isIrreducible`: the Schur lemma for a finite-dimensional irreducible $\Lambda$.
* `Langlands.isIrreducible_cIndRep`: the irreducibility criterion (BH 11.4).
* `Langlands.exists_finset_of_finiteDimensional_cIndRep`: if $V^{K'}$ has finite dimension, then only finitely many double cosets $J h K'$ carry a nonzero vector of $V^{K'}$.
* `Langlands.isSupercuspidal_cIndRep_of_isAdmissible`: an admissible $c\text{-}\mathrm{Ind}_J^G \Lambda$ is supercuspidal.
* `Langlands.LocalGL2.isIrreducible_isSupercuspidal_cIndRep`: for $GL_2(K)$, if the intertwining of $\Lambda$ is $J$, then $c\text{-}\mathrm{Ind}_J^G \Lambda$ is irreducible and supercuspidal.

## Proof

For the irreducibility, let $S$ be a nonzero stable subspace. Translate a nonzero vector of $S$ to $f \in S$ with $f(1) \neq 0$, and pick a linear form $\mu$ on $W$ with $\mu(f(1)) \neq 0$. Let $U$ be the open subgroup of $J$ of the elements that fix $f$ and lie in the kernel of $\Lambda$, and $H = (Z \cap J) U$, of finite index in $J$. Put $$A(w) = \sum_{j \in J / H} \mu(\Lambda(j)^{-1} w) \, \pi(j) f.$$ The terms do not depend on the representatives, because an element of $Z \cap J$ acts on $W$ and on $f$ by the same scalar. Then $A : W \to S$ is a map of representations of $J$. For $x \in G$, the map $w \mapsto A(w)(x)$ intertwines $\Lambda$ with its conjugate by $x$, so it is zero when $x \notin J$. For $x = 1$ it is a scalar $c$ by the Schur lemma, and its trace is $[J : H] \mu(f(1)) \neq 0$, so $c \neq 0$. So $A(w) = \mathtt{cIndRepBasic}(c w)$, and $S$ contains the vectors `cIndRepBasic`, which span.

For the supercuspidality, let $l$ be a linear form fixed by a compact open subgroup $K'$. If $l(\pi(g) \, \mathtt{cIndRepBasic}(w)) \neq 0$, then the sum of the translates of $\pi(g) \, \mathtt{cIndRepBasic}(w)$ by $K'$ is a nonzero vector of $V^{K'}$ with support in $J g^{-1} K'$. Nonzero vectors with support in distinct double cosets are linearly independent, so $g^{-1}$ lies in finitely many double cosets $J t K'$. As $J$ is compact modulo $Z$, the support of the coefficient is compact modulo $Z$.

## Still open

* The comparison of two induced representations (BH 11.5) and the Frobenius reciprocity for $c\text{-}\mathrm{Ind}_J^G \Lambda$.
* The types of level zero and of even level of BH 15, which are inputs of `Langlands.LocalGL2.UncoveredParametrization`.

## References

* C. J. Bushnell and G. Henniart, The local Langlands conjecture for GL(2), Grundlehren 335, Springer, 2006, §§10 and 11.
-/

namespace Langlands

universe w

open SmoothRep

section CIndRep

variable {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (J : Subgroup G) {W : Type w} [AddCommGroup W] [Module ℂ W] (Λ : Representation ℂ J W)

/-- The space of $c\text{-}\mathrm{Ind}_J^G \Lambda$ for a representation $\Lambda$ of $J$ on $W$: the functions $f : G \to W$ with $f(jg) = \Lambda(j) f(g)$ for $j \in J$, that are invariant on the right under an open subgroup, and whose support lies in finitely many cosets $J s$. -/
def cIndRepSpace : Submodule ℂ (G → W) where
  carrier := {f | (∀ (j : J) (g : G), f (j * g) = Λ j (f g)) ∧
    (∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ g, ∀ u ∈ U, f (g * u) = f g) ∧
    ∃ S : Finset G, ∀ g, f g ≠ 0 → ∃ s ∈ S, g * s⁻¹ ∈ J}
  add_mem' := by
    classical
    rintro f f' ⟨h1, ⟨U, hU, hfU⟩, S, hS⟩ ⟨h1', ⟨U', hU', hfU'⟩, S', hS'⟩
    refine ⟨fun j g => ?_, ⟨U ⊓ U', hU.inter hU', fun g u hu => ?_⟩, S ∪ S', fun g hg => ?_⟩
    · simp only [Pi.add_apply, h1, h1', map_add]
    · simp [hfU g u (Subgroup.mem_inf.1 hu).1, hfU' g u (Subgroup.mem_inf.1 hu).2]
    · by_cases h : f g = 0
      · have h' : f' g ≠ 0 := by simpa [h] using hg
        obtain ⟨s, hs, hsJ⟩ := hS' g h'
        exact ⟨s, Finset.mem_union_right _ hs, hsJ⟩
      · obtain ⟨s, hs, hsJ⟩ := hS g h
        exact ⟨s, Finset.mem_union_left _ hs, hsJ⟩
  zero_mem' := ⟨fun _ _ => by simp, ⟨⊤, by simp, fun _ _ _ => rfl⟩, ∅, fun _ hg => absurd rfl hg⟩
  smul_mem' c f := by
    rintro ⟨h1, ⟨U, hU, hfU⟩, S, hS⟩
    refine ⟨fun j g => ?_, ⟨U, hU, fun g u hu => ?_⟩, S, fun g hg => hS g ?_⟩
    · simp only [Pi.smul_apply, h1, map_smul]
    · simp [hfU g u hu]
    · intro h
      apply hg
      simp [h]

/-- The space $c\text{-}\mathrm{Ind}_J^G \Lambda$ is stable under right translation. -/
theorem cIndRepSpace_stable :
    IsStableSubspace (rightTranslation G W) (cIndRepSpace J Λ) := by
  classical
  rintro g f ⟨h1, ⟨U, hU, hfU⟩, S, hS⟩
  refine ⟨fun j x => ?_, ⟨U.comap (MulAut.conj g⁻¹).toMonoidHom, isOpen_comap_conj hU _,
    fun x u hu => ?_⟩, S.image (· * g⁻¹), fun x hx => ?_⟩
  · change f (j * x * g) = Λ j (f (x * g))
    rw [mul_assoc, h1]
  · change f (x * u * g) = f (x * g)
    have := hfU (x * g) _ (Subgroup.mem_comap.1 hu)
    simpa [mul_assoc] using this
  · obtain ⟨s, hs, hsJ⟩ := hS (x * g) hx
    refine ⟨s * g⁻¹, Finset.mem_image_of_mem _ hs, ?_⟩
    simpa [mul_assoc] using hsJ

namespace SmoothRep

/-- The compactly induced representation $c\text{-}\mathrm{Ind}_J^G \Lambda$ of a representation $\Lambda$ of a subgroup $J$, with $G$ acting by right translation $(g \cdot f)(x) = f(xg)$. -/
def cIndRep : SmoothRep G where
  V := cIndRepSpace J Λ
  ρ := (rightTranslation G W).subrepresentation _ (cIndRepSpace_stable J Λ)
  smooth f := by
    obtain ⟨U, hU, hfU⟩ := f.2.2.1
    refine Subgroup.isOpen_mono (H₁ := U) ?_ hU
    intro u hu
    rw [mem_vecStabilizer]
    exact Subtype.ext (funext fun g => hfU g u hu)

variable {J Λ}

/-- The function $G \to W$ of a vector of $c\text{-}\mathrm{Ind}_J^G \Lambda$. -/
def cIndRep.toFun (f : (cIndRep J Λ).V) : G → W :=
  (show cIndRepSpace J Λ from f).1

/-- A vector of $c\text{-}\mathrm{Ind}_J^G \Lambda$ satisfies $f(jg) = \Lambda(j) f(g)$. -/
theorem cIndRep.toFun_mul_left (f : (cIndRep J Λ).V) (j : J) (g : G) :
    cIndRep.toFun f (j * g) = Λ j (cIndRep.toFun f g) :=
  (show cIndRepSpace J Λ from f).2.1 j g

/-- The group $G$ acts on $c\text{-}\mathrm{Ind}_J^G \Lambda$ by right translation. -/
theorem cIndRep.toFun_ρ (f : (cIndRep J Λ).V) (g x : G) :
    cIndRep.toFun ((cIndRep J Λ).ρ g f) x = cIndRep.toFun f (x * g) :=
  rfl

/-- A vector of $c\text{-}\mathrm{Ind}_J^G \Lambda$ is determined by its function. -/
theorem cIndRep.ext {f f' : (cIndRep J Λ).V} (h : ∀ x, cIndRep.toFun f x = cIndRep.toFun f' x) :
    f = f' :=
  Subtype.ext (funext h)

/-- The function of a sum. -/
theorem cIndRep.toFun_add (f f' : (cIndRep J Λ).V) (x : G) :
    cIndRep.toFun (f + f') x = cIndRep.toFun f x + cIndRep.toFun f' x :=
  rfl

/-- The function of a multiple. -/
theorem cIndRep.toFun_smul (c : ℂ) (f : (cIndRep J Λ).V) (x : G) :
    cIndRep.toFun (c • f) x = c • cIndRep.toFun f x :=
  rfl

/-- The function of zero. -/
theorem cIndRep.toFun_zero (x : G) : cIndRep.toFun (0 : (cIndRep J Λ).V) x = 0 :=
  rfl

/-- The function of a finite sum. -/
theorem cIndRep.toFun_sum {ι : Type*} (s : Finset ι) (F : ι → (cIndRep J Λ).V) (x : G) :
    cIndRep.toFun (∑ i ∈ s, F i) x = ∑ i ∈ s, cIndRep.toFun (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cIndRep.toFun_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, cIndRep.toFun_add, ih, Finset.sum_insert ha]

variable (J Λ) in
/-- The evaluation $f \mapsto f(x)$ at a point $x \in G$, as a linear map to $W$. -/
def cIndRep.eval (x : G) : (cIndRep J Λ).V →ₗ[ℂ] W where
  toFun f := cIndRep.toFun f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The value of `cIndRep.eval`. -/
theorem cIndRep.eval_apply (x : G) (f : (cIndRep J Λ).V) :
    cIndRep.eval J Λ x f = cIndRep.toFun f x :=
  rfl

end SmoothRep

open scoped Classical in
/-- The function on $G$ that is $j \mapsto \Lambda(j) w$ on $J$ and $0$ outside $J$. -/
noncomputable def cIndRepBasicFun (w : W) (x : G) : W :=
  if h : x ∈ J then Λ ⟨x, h⟩ w else 0

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The value of `cIndRepBasicFun` on $J$. -/
theorem cIndRepBasicFun_of_mem (w : W) {x : G} (h : x ∈ J) :
    cIndRepBasicFun J Λ w x = Λ ⟨x, h⟩ w := by
  simp [cIndRepBasicFun, h]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The value of `cIndRepBasicFun` outside $J$. -/
theorem cIndRepBasicFun_of_not_mem (w : W) {x : G} (h : x ∉ J) :
    cIndRepBasicFun J Λ w x = 0 := by
  simp [cIndRepBasicFun, h]

omit [IsTopologicalGroup G] in
/-- For an open subgroup $J$ and a representation $\Lambda$ with open kernel, the function `cIndRepBasicFun` lies in $c\text{-}\mathrm{Ind}_J^G \Lambda$. -/
theorem cIndRepBasicFun_mem (hJ : IsOpen (J : Set G)) (hΛ : IsOpen (Λ.ker : Set J)) (w : W) :
    cIndRepBasicFun J Λ w ∈ cIndRepSpace J Λ := by
  refine ⟨fun j x => ?_, ⟨Λ.ker.map J.subtype, ?_, fun x u hu => ?_⟩, {1}, fun x hx => ?_⟩
  · by_cases hx : x ∈ J
    · rw [cIndRepBasicFun_of_mem J Λ w (J.mul_mem j.2 hx), cIndRepBasicFun_of_mem J Λ w hx,
        ← mul_apply_eq_comp, ← map_mul]
      rfl
    · rw [cIndRepBasicFun_of_not_mem J Λ w hx, cIndRepBasicFun_of_not_mem J Λ w
        (fun h => hx ((J.mul_mem_cancel_left j.2).1 h)), map_zero]
  · rw [Subgroup.coe_map]
    exact hJ.isOpenMap_subtype_val _ hΛ
  · obtain ⟨k, hk, rfl⟩ := hu
    change cIndRepBasicFun J Λ w (x * k) = _
    by_cases hx : x ∈ J
    · rw [cIndRepBasicFun_of_mem J Λ w (J.mul_mem hx k.2), cIndRepBasicFun_of_mem J Λ w hx]
      have e : (⟨x * k, J.mul_mem hx k.2⟩ : J) = ⟨x, hx⟩ * k := rfl
      rw [e, map_mul, MonoidHom.mem_ker.1 hk, mul_one]
    · rw [cIndRepBasicFun_of_not_mem J Λ w hx, cIndRepBasicFun_of_not_mem J Λ w
        (fun h => hx ((J.mul_mem_cancel_right k.2).1 h))]
  · by_cases h : x ∈ J
    · exact ⟨1, Finset.mem_singleton_self 1, by simpa using h⟩
    · exact absurd (cIndRepBasicFun_of_not_mem J Λ w h) hx

/-- The vector of $c\text{-}\mathrm{Ind}_J^G \Lambda$ that is $j \mapsto \Lambda(j) w$ on $J$ and $0$ outside $J$. -/
noncomputable def cIndRepBasic (hJ : IsOpen (J : Set G)) (hΛ : IsOpen (Λ.ker : Set J)) (w : W) :
    (SmoothRep.cIndRep J Λ).V :=
  (⟨cIndRepBasicFun J Λ w, cIndRepBasicFun_mem J Λ hJ hΛ w⟩ : cIndRepSpace J Λ)

/-- The function of `cIndRepBasic`. -/
theorem cIndRep.toFun_cIndRepBasic (hJ : IsOpen (J : Set G)) (hΛ : IsOpen (Λ.ker : Set J))
    (w : W) : SmoothRep.cIndRep.toFun (cIndRepBasic J Λ hJ hΛ w) = cIndRepBasicFun J Λ w :=
  rfl

variable {J Λ}

/-- The group $J$ acts on the vectors `cIndRepBasic` through $\Lambda$. -/
theorem ρ_cIndRepBasic_of_mem (hJ : IsOpen (J : Set G)) (hΛ : IsOpen (Λ.ker : Set J)) (j : J)
    (w : W) : (cIndRep J Λ).ρ j (cIndRepBasic J Λ hJ hΛ w) = cIndRepBasic J Λ hJ hΛ (Λ j w) := by
  refine cIndRep.ext fun x => ?_
  rw [cIndRep.toFun_ρ, cIndRep.toFun_cIndRepBasic, cIndRep.toFun_cIndRepBasic]
  by_cases hx : x ∈ J
  · rw [cIndRepBasicFun_of_mem J Λ w (J.mul_mem hx j.2), cIndRepBasicFun_of_mem J Λ _ hx]
    have e : (⟨x * j, J.mul_mem hx j.2⟩ : J) = ⟨x, hx⟩ * j := rfl
    rw [e, map_mul, mul_apply_eq_comp]
  · rw [cIndRepBasicFun_of_not_mem J Λ _ hx,
      cIndRepBasicFun_of_not_mem J Λ w fun h => hx ((J.mul_mem_cancel_right j.2).1 h)]

variable (J Λ) in
/-- Each vector $f$ of $c\text{-}\mathrm{Ind}_J^G \Lambda$ is a finite sum $\sum_{s \in T} \pi(s^{-1}) \, \mathtt{cIndRepBasic}(f(s))$ over elements $s$ of distinct cosets $J s$. -/
theorem eq_sum_translate_cIndRepBasic (hJ : IsOpen (J : Set G)) (hΛ : IsOpen (Λ.ker : Set J))
    (f : (cIndRep J Λ).V) : ∃ T : Finset G,
      f = ∑ s ∈ T, (cIndRep J Λ).ρ s⁻¹ (cIndRepBasic J Λ hJ hΛ (cIndRep.toFun f s)) := by
  classical
  obtain ⟨S, hS⟩ := (show cIndRepSpace J Λ from f).2.2.2
  let r : G → Quotient (QuotientGroup.rightRel J) := Quotient.mk _
  refine ⟨S.image fun s => (r s).out, cIndRep.ext fun x => ?_⟩
  simp only [cIndRep.toFun_sum, cIndRep.toFun_ρ, cIndRep.toFun_cIndRepBasic]
  have hT : ∀ s ∈ S.image (fun s => (r s).out), ∀ t ∈ S.image (fun s => (r s).out),
      x * s⁻¹ ∈ J → x * t⁻¹ ∈ J → s = t := by
    intro s hs t ht hxs hxt
    obtain ⟨s₀, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨t₀, -, rfl⟩ := Finset.mem_image.1 ht
    have e : r (r s₀).out = r (r t₀).out := by
      refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
      have := J.mul_mem (J.inv_mem hxt) hxs
      simpa [mul_assoc] using this
    simp only [r, Quotient.out_eq] at e
    exact congrArg Quotient.out e
  by_cases hx : ∃ s ∈ S.image (fun s => (r s).out), x * s⁻¹ ∈ J
  · obtain ⟨s, hs, hxs⟩ := hx
    rw [Finset.sum_eq_single_of_mem s hs fun t ht hts => ?_]
    · rw [cIndRepBasicFun_of_mem J Λ _ hxs, ← cIndRep.toFun_mul_left]
      simp
    · rw [cIndRepBasicFun_of_not_mem J Λ _ fun hxt => hts (hT t ht s hs hxt hxs)]
  · push Not at hx
    rw [Finset.sum_eq_zero fun t ht => by rw [cIndRepBasicFun_of_not_mem J Λ _ (hx t ht)]]
    by_contra h0
    obtain ⟨s₀, hs₀, hxs₀⟩ := hS x h0
    refine hx (r s₀).out (Finset.mem_image_of_mem _ hs₀) ?_
    have e : r (r s₀).out = r s₀ := Quotient.out_eq _
    have h := QuotientGroup.rightRel_apply.1 (Quotient.exact e)
    have := J.mul_mem hxs₀ h
    simpa [mul_assoc] using this

variable (J Λ) in
/-- The translates $\pi(g) \, \mathtt{cIndRepBasic}(w)$ span $c\text{-}\mathrm{Ind}_J^G \Lambda$. -/
theorem span_translate_cIndRepBasic (hJ : IsOpen (J : Set G)) (hΛ : IsOpen (Λ.ker : Set J)) :
    Submodule.span ℂ (Set.range fun p : G × W => (cIndRep J Λ).ρ p.1 (cIndRepBasic J Λ hJ hΛ p.2))
      = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨T, hT⟩ := eq_sum_translate_cIndRepBasic J Λ hJ hΛ f
  rw [hT]
  exact Submodule.sum_mem _ fun s _ => Submodule.subset_span ⟨(s⁻¹, _), rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
variable (Λ) in
/-- An irreducible representation is on a nonzero space. -/
theorem nontrivial_of_isIrreducible [Λ.IsIrreducible] : Nontrivial W := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact (bot_ne_top : (⊥ : Subrepresentation Λ) ≠ ⊤)
    (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The only stable subspaces of an irreducible representation $\Lambda$ on $W$ are $0$ and $W$. -/
theorem eq_bot_or_eq_top_of_isIrreducible [Λ.IsIrreducible] (S : Submodule ℂ W)
    (hS : IsStableSubspace Λ S) : S = ⊥ ∨ S = ⊤ :=
  (IsSimpleOrder.eq_bot_or_eq_top (⟨S, fun g _ hv => hS g hv⟩ : Subrepresentation Λ)).imp
    (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **The Schur lemma.** An endomorphism of a finite-dimensional irreducible representation that commutes with $\Lambda$ is a scalar. -/
theorem eq_smul_one_of_isIrreducible [FiniteDimensional ℂ W] [Λ.IsIrreducible]
    (T : Module.End ℂ W) (hT : ∀ j, T * Λ j = Λ j * T) : ∃ c : ℂ, T = c • 1 := by
  have := nontrivial_of_isIrreducible Λ
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  refine ⟨c, ?_⟩
  let E : Submodule ℂ W := LinearMap.ker (T - c • 1)
  have hE : IsStableSubspace Λ E := by
    intro j v hv
    simp only [Submodule.mem_comap, E, LinearMap.mem_ker] at hv ⊢
    have h := congrArg (Λ j) hv
    rw [map_zero] at h
    rw [← h]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul]
    rw [← mul_apply_eq_comp, hT j, mul_apply_eq_comp]
  rcases eq_bot_or_eq_top_of_isIrreducible E hE with h | h
  · exact absurd (by
      rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def] at hc
      exact hc) (by simpa [E] using h)
  · ext v
    have hv : v ∈ E := h ▸ Submodule.mem_top
    simp only [E, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hv
    exact hv

variable (J Λ) in
/-- An element $g \in G$ intertwines $\Lambda$ if there is a nonzero linear map $T : W \to W$ with $T \circ \Lambda(x) = \Lambda(g x g^{-1}) \circ T$ for each $x \in J \cap g^{-1} J g$. For a character this is `Langlands.Intertwines`. -/
def IntertwinesRep (g : G) : Prop :=
  ∃ T : W →ₗ[ℂ] W, T ≠ 0 ∧ ∀ (x : J) (h : g * x * g⁻¹ ∈ J), T ∘ₗ Λ x = Λ ⟨g * x * g⁻¹, h⟩ ∘ₗ T

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- If $\Lambda(h) = c$ for a scalar $c \neq 0$, then $\Lambda(h^{-1}) v = c^{-1} v$. -/
theorem Representation.apply_inv_of_eq_smul_one {h : J} {c : ℂ} (hc0 : c ≠ 0)
    (hc : Λ h = c • 1) (v : W) : Λ h⁻¹ v = c⁻¹ • v := by
  have e : Λ h (Λ h⁻¹ v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [hc, LinearMap.smul_apply, one_apply_eq_self] at e
  calc Λ h⁻¹ v = c⁻¹ • (c • Λ h⁻¹ v) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    _ = c⁻¹ • v := by rw [e]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- An element of the centre of $G$ in $J$ acts on a finite-dimensional irreducible representation $\Lambda$ by a nonzero scalar. -/
theorem exists_smul_one_of_mem_center [FiniteDimensional ℂ W] [Λ.IsIrreducible] {z : G} (hz : z ∈ Subgroup.center G) (hzJ : z ∈ J) :
    ∃ c : ℂ, c ≠ 0 ∧ Λ ⟨z, hzJ⟩ = c • 1 := by
  obtain ⟨c, hc⟩ := eq_smul_one_of_isIrreducible (Λ ⟨z, hzJ⟩) fun j => by
    rw [← map_mul, ← map_mul]
    congr 1
    exact Subtype.ext (Subgroup.mem_center_iff.1 hz j).symm
  refine ⟨c, fun h0 => ?_, hc⟩
  obtain ⟨v, hv⟩ := @exists_ne W (nontrivial_of_isIrreducible Λ) 0
  have e : Λ (⟨z, hzJ⟩ : J)⁻¹ (Λ ⟨z, hzJ⟩ v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  rw [hc, h0, zero_smul, LinearMap.zero_apply, map_zero] at e
  exact hv e.symm

/-- If an element $z$ of the centre of $G$ in $J$ acts on $W$ by a scalar $c$, then it acts on $c\text{-}\mathrm{Ind}_J^G \Lambda$ by $c$. -/
theorem cIndRep.ρ_center {z : G} (hz : z ∈ Subgroup.center G) (hzJ : z ∈ J) {c : ℂ}
    (hc : Λ ⟨z, hzJ⟩ = c • 1) (f : (cIndRep J Λ).V) : (cIndRep J Λ).ρ z f = c • f := by
  refine cIndRep.ext fun x => ?_
  rw [cIndRep.toFun_ρ, Subgroup.mem_center_iff.1 hz x]
  have h := cIndRep.toFun_mul_left f ⟨z, hzJ⟩ x
  rw [hc] at h
  exact h

variable (J Λ) in
/-- **The irreducibility criterion** (BH 11.4). Let $J$ be an open subgroup of $G$ and $\Lambda$ a finite-dimensional irreducible representation of $J$ with open kernel. Let $Z$ be a subgroup of the centre of $G$, and assume that $J$ is compact modulo $Z$. If each $g \in G$ that intertwines $\Lambda$ lies in $J$, then $c\text{-}\mathrm{Ind}_J^G \Lambda$ is irreducible.

For a nonzero stable subspace $S$, pick $f \in S$ with $f(1) \neq 0$ and a linear form $\mu$ with $\mu(f(1)) \neq 0$. The average $A(w) = \sum_{j \in J / H} \mu(\Lambda(j)^{-1} w) \, \pi(j) f$ is a $J$-map $W \to S$. Its values at $x \notin J$ intertwine $\Lambda$, so they vanish, and its value at $1$ is a scalar $c$ by the Schur lemma. The trace shows $c \neq 0$, so $S$ contains the vectors `cIndRepBasic`, which span. -/
theorem isIrreducible_cIndRep [FiniteDimensional ℂ W] (hJ : IsOpen (J : Set G))
    (hΛ : IsOpen (Λ.ker : Set J)) [Λ.IsIrreducible]
    {Z : Subgroup G} (hZc : Z ≤ Subgroup.center G) (hc : IsCompactModCenter J Z)
    (hI : ∀ g, IntertwinesRep J Λ g → g ∈ J) : (cIndRep J Λ).IsIrreducible := by
  classical
  have hW := nontrivial_of_isIrreducible Λ
  set π := (cIndRep J Λ).ρ with hπ
  have hb1 : ∀ w, cIndRep.toFun (cIndRepBasic J Λ hJ hΛ w) 1 = w := fun w => by
    rw [cIndRep.toFun_cIndRepBasic, cIndRepBasicFun_of_mem J Λ w J.one_mem]
    exact LinearMap.congr_fun (map_one Λ) w
  refine ⟨?_, fun S hS => ?_⟩
  · obtain ⟨w, hw⟩ := exists_ne (0 : W)
    exact ⟨⟨cIndRepBasic J Λ hJ hΛ w, 0, fun h => hw ((hb1 w).symm.trans (by rw [h]; rfl))⟩⟩
  by_cases hS0 : S = ⊥
  · exact Or.inl hS0
  refine Or.inr ?_
  obtain ⟨f, hfS, hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0
  obtain ⟨g, hg⟩ : ∃ g, cIndRep.toFun f g ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (cIndRep.ext fun x => h x)
  set f₁ := π g f with hf₁
  have hf₁S : f₁ ∈ S := hS g hfS
  have hf₁1 : cIndRep.toFun f₁ 1 ≠ 0 := by
    rw [hf₁, cIndRep.toFun_ρ, one_mul]
    exact hg
  have hf₁a : ∀ a : J, cIndRep.toFun f₁ a = Λ a (cIndRep.toFun f₁ 1) := fun a => by
    rw [← cIndRep.toFun_mul_left, mul_one]
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_ne_zero ℂ hf₁1
  -- The open subgroup `U` and the subgroup `H = Z U` of finite index.
  let U : Subgroup J := (vecStabilizer π f₁).comap J.subtype ⊓ Λ.ker
  have hU : IsOpen (U : Set J) :=
    (((cIndRep J Λ).smooth f₁).preimage continuous_subtype_val).inter hΛ
  let H : Subgroup J := Z.subgroupOf J ⊔ U
  have : H.FiniteIndex := hc U hU
  let : Fintype (J ⧸ H) := Fintype.ofFinite _
  -- The subgroup of the elements that act by the same scalar on `W` and on `f₁`.
  let K : Subgroup J :=
    { carrier := {h | ∃ c : ℂ, c ≠ 0 ∧ Λ h = c • 1 ∧ π h f₁ = c • f₁}
      one_mem' := ⟨1, one_ne_zero, by rw [map_one, one_smul], by
        rw [OneMemClass.coe_one, map_one, one_smul]; rfl⟩
      mul_mem' := by
        rintro a b ⟨c, hc0, hca, hcf⟩ ⟨d, hd0, hda, hdf⟩
        refine ⟨c * d, mul_ne_zero hc0 hd0, ?_, ?_⟩
        · rw [map_mul, hca, hda, smul_mul_smul_comm, one_mul]
        · rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp, hdf, map_smul, hcf, smul_smul,
            mul_comm d c]
      inv_mem' := by
        rintro a ⟨c, hc0, hca, hcf⟩
        refine ⟨c⁻¹, inv_ne_zero hc0, LinearMap.ext fun v => ?_, ?_⟩
        · rw [Representation.apply_inv_of_eq_smul_one (Λ := Λ) hc0 hca v, LinearMap.smul_apply,
            one_apply_eq_self]
        · have e : π (a⁻¹ : J) (π a f₁) = f₁ := by
            rw [← mul_apply_eq_comp, ← map_mul, InvMemClass.coe_inv, inv_mul_cancel, map_one,
              one_apply_eq_self]
          rw [hcf, map_smul] at e
          calc π (a⁻¹ : J) f₁ = c⁻¹ • (c • π (a⁻¹ : J) f₁) := by
                rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
            _ = c⁻¹ • f₁ := by rw [e] }
  have hK : ∀ h, h ∈ K ↔ ∃ c : ℂ, c ≠ 0 ∧ Λ h = c • 1 ∧ π h f₁ = c • f₁ := fun _ => Iff.rfl
  have hHK : H ≤ K := by
    refine sup_le (fun z hz => ?_) (fun u hu => ?_)
    · rw [Subgroup.mem_subgroupOf] at hz
      obtain ⟨c, hc0, hcz⟩ := exists_smul_one_of_mem_center (Λ := Λ) (hZc hz) z.2
      exact (hK z).2 ⟨c, hc0, hcz, cIndRep.ρ_center (hZc hz) z.2 hcz f₁⟩
    · obtain ⟨hu1, hu2⟩ := Subgroup.mem_inf.1 hu
      rw [Subgroup.mem_comap, mem_vecStabilizer] at hu1
      refine (hK u).2 ⟨1, one_ne_zero, by rw [MonoidHom.mem_ker.1 hu2, one_smul], ?_⟩
      rw [one_smul]
      exact hu1
  -- The terms of the average.
  let term : J → W →ₗ[ℂ] (cIndRep J Λ).V := fun j => (μ ∘ₗ Λ j⁻¹).smulRight (π j f₁)
  have hterm : ∀ a b : J, a⁻¹ * b ∈ H → term a = term b := by
    intro a b hab
    obtain ⟨h, hh, rfl⟩ : ∃ h ∈ H, b = a * h := ⟨a⁻¹ * b, hab, by group⟩
    obtain ⟨c, hc0, hcΛ, hcf⟩ := (hK h).1 (hHK hh)
    refine LinearMap.ext fun w => ?_
    simp only [term, LinearMap.smulRight_apply, LinearMap.comp_apply]
    rw [mul_inv_rev, map_mul Λ, mul_apply_eq_comp,
      Representation.apply_inv_of_eq_smul_one (Λ := Λ) hc0 hcΛ, map_smul, Subgroup.coe_mul, map_mul π,
      mul_apply_eq_comp, hcf, map_smul, smul_smul, smul_eq_mul, mul_right_comm,
      inv_mul_cancel₀ hc0, one_mul]
  have hout : ∀ (q : J ⧸ H) (j : J), (j : J ⧸ H) = q → term q.out = term j := fun q j hq =>
    hterm _ _ (QuotientGroup.eq.1 (by rw [QuotientGroup.out_eq', hq]))
  let A : W →ₗ[ℂ] (cIndRep J Λ).V := ∑ q : J ⧸ H, term q.out
  have hAS : ∀ w, A w ∈ S := fun w => by
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun q _ => S.smul_mem _ (hS _ hf₁S)
  have hAeq : ∀ (j : J) w, π j (A w) = A (Λ j w) := by
    intro j w
    have h1 : ∀ a : J, π j (term a w) = term (j * a) (Λ j w) := by
      intro a
      simp only [term, LinearMap.smulRight_apply, LinearMap.comp_apply, map_smul]
      congr 1
      · rw [← mul_apply_eq_comp, ← map_mul, mul_inv_rev, inv_mul_cancel_right]
      · rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp]
    simp only [A, LinearMap.sum_apply, map_sum, h1]
    have h2 : ∀ q : J ⧸ H, term (j * q.out) = term (j • q).out := fun q =>
      by
      have e : ((j * q.out : J) : J ⧸ H) = j • q := by
        conv_rhs => rw [← QuotientGroup.out_eq' q]
        rfl
      exact (hout (j • q) (j * q.out) e).symm
    simp only [h2]
    exact Fintype.sum_equiv (MulAction.toPerm j) _ _ fun _ => rfl
  have hE : ∀ (x : G) (y : J) (hy : x * y * x⁻¹ ∈ J) (w : W),
      cIndRep.toFun (A (Λ y w)) x = Λ ⟨x * y * x⁻¹, hy⟩ (cIndRep.toFun (A w) x) := by
    intro x y hy w
    rw [← hAeq, cIndRep.toFun_ρ, ← cIndRep.toFun_mul_left]
    congr 1
    simp [mul_assoc]
  have hoff : ∀ x, x ∉ J → ∀ w, cIndRep.toFun (A w) x = 0 := by
    intro x hx w
    by_contra h0
    refine hx (hI x ⟨cIndRep.eval J Λ x ∘ₗ A, fun h => h0 (LinearMap.congr_fun h w), fun y hy => ?_⟩)
    exact LinearMap.ext fun w' => hE x y hy w'
  obtain ⟨c, hcE⟩ := eq_smul_one_of_isIrreducible (cIndRep.eval J Λ 1 ∘ₗ A) fun y => LinearMap.ext fun w => by
    change cIndRep.toFun (A (Λ y w)) 1 = Λ y (cIndRep.toFun (A w) 1)
    rw [← hAeq, cIndRep.toFun_ρ, one_mul, ← cIndRep.toFun_mul_left, mul_one]
  have htr : LinearMap.trace ℂ W (cIndRep.eval J Λ 1 ∘ₗ A) =
      (Fintype.card (J ⧸ H) : ℂ) * μ (cIndRep.toFun f₁ 1) := by
    have e : cIndRep.eval J Λ 1 ∘ₗ A =
        ∑ q : J ⧸ H, (μ ∘ₗ Λ q.out⁻¹).smulRight (Λ q.out (cIndRep.toFun f₁ 1)) := by
      refine LinearMap.ext fun w => ?_
      simp only [A, LinearMap.comp_apply, LinearMap.sum_apply, map_sum, term,
        LinearMap.smulRight_apply, map_smul, cIndRep.eval_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hπ, cIndRep.toFun_ρ, one_mul, hf₁a]
    rw [e, map_sum]
    have h3 : ∀ a : J, μ (Λ a⁻¹ (Λ a (cIndRep.toFun f₁ 1))) = μ (cIndRep.toFun f₁ 1) := fun a => by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    simp only [LinearMap.trace_smulRight, LinearMap.comp_apply, h3, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [hcE, zero_smul, map_zero] at htr
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hμ htr.symm
  have hAb : ∀ w, A w = cIndRepBasic J Λ hJ hΛ (c • w) := by
    intro w
    refine cIndRep.ext fun x => ?_
    rw [cIndRep.toFun_cIndRepBasic]
    by_cases hx : x ∈ J
    · rw [cIndRepBasicFun_of_mem J Λ _ hx]
      have h := cIndRep.toFun_mul_left (A w) ⟨x, hx⟩ 1
      simp only [mul_one] at h
      rw [h]
      congr 1
      exact LinearMap.congr_fun hcE w
    · rw [cIndRepBasicFun_of_not_mem J Λ _ hx]
      exact hoff x hx w
  have hbS : ∀ w, cIndRepBasic J Λ hJ hΛ w ∈ S := by
    intro w
    have := hAS (c⁻¹ • w)
    rwa [hAb, smul_smul, mul_inv_cancel₀ hc0, one_smul] at this
  rw [eq_top_iff, ← span_translate_cIndRepBasic J Λ hJ hΛ, Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  exact hS p.1 (hbS p.2)

end CIndRep

section Supercuspidal

variable {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {J : Subgroup G} {W : Type w} [AddCommGroup W] [Module ℂ W] {Λ : Representation ℂ J W}

open scoped Pointwise

/-- Let $K'$ be a subgroup and assume that $V^{K'}$ has finite dimension, where $V = c\text{-}\mathrm{Ind}_J^G \Lambda$. Then there is a finite set $T$ such that each $h$ for which some nonzero vector of $V^{K'}$ has support in $J h K'$ lies in a double coset $J t K'$ with $t \in T$. Nonzero vectors with support in distinct double cosets are linearly independent. -/
theorem exists_finset_of_finiteDimensional_cIndRep {K' : Subgroup G}
    (hfd : FiniteDimensional ℂ (fixedVectors (cIndRep J Λ).ρ K')) :
    ∃ T : Finset G, ∀ h, (∃ F ∈ fixedVectors (cIndRep J Λ).ρ K', F ≠ 0 ∧
        ∀ x, cIndRep.toFun F x ≠ 0 → ∃ j ∈ J, ∃ k ∈ K', x = j * h * k) →
      ∃ t ∈ T, ∃ j ∈ J, ∃ k ∈ K', h = j * t * k := by
  classical
  let Good : G → Prop := fun h => ∃ F ∈ fixedVectors (cIndRep J Λ).ρ K', F ≠ 0 ∧
    ∀ x, cIndRep.toFun F x ≠ 0 → ∃ j ∈ J, ∃ k ∈ K', x = j * h * k
  let P := {q : DoubleCoset.Quotient (J : Set G) K' // ∃ h, DoubleCoset.mk J K' h = q ∧ Good h}
  let r : P → G := fun q => q.2.choose
  have hr : ∀ q : P, DoubleCoset.mk J K' (r q) = q.1 ∧ Good (r q) := fun q => q.2.choose_spec
  let F : P → (cIndRep J Λ).V := fun q => (hr q).2.choose
  have hF : ∀ q : P, F q ∈ fixedVectors (cIndRep J Λ).ρ K' ∧ F q ≠ 0 ∧
      ∀ x, cIndRep.toFun (F q) x ≠ 0 → ∃ j ∈ J, ∃ k ∈ K', x = j * r q * k :=
    fun q => (hr q).2.choose_spec
  let v : P → fixedVectors (cIndRep J Λ).ρ K' := fun q => ⟨F q, (hF q).1⟩
  have hsupp : ∀ q q' : P, ∀ x, cIndRep.toFun (F q) x ≠ 0 → cIndRep.toFun (F q') x ≠ 0 → q = q' := by
    intro q q' x hx hx'
    obtain ⟨j, hj, k, hk, e⟩ := (hF q).2.2 x hx
    obtain ⟨j', hj', k', hk', e'⟩ := (hF q').2.2 x hx'
    refine Subtype.ext ?_
    rw [← (hr q).1, ← (hr q').1, DoubleCoset.eq.2 ⟨j, hj, k, hk, e⟩,
      DoubleCoset.eq.2 ⟨j', hj', k', hk', e'⟩]
  have hv : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro s c hs i hi
    obtain ⟨x, hx⟩ : ∃ x, cIndRep.toFun (F i) x ≠ 0 := by
      by_contra h
      push Not at h
      exact (hF i).2.1 (cIndRep.ext fun x => h x)
    have h1 := congrArg (fun u : fixedVectors (cIndRep J Λ).ρ K' =>
      cIndRep.toFun (u : (cIndRep J Λ).V) x) hs
    simp only [Submodule.coe_sum, Submodule.coe_smul, cIndRep.toFun_sum, cIndRep.toFun_smul,
      ZeroMemClass.coe_zero, cIndRep.toFun_zero, v] at h1
    rw [Finset.sum_eq_single i (fun b _ hb => ?_) (fun h => absurd hi h)] at h1
    · exact (smul_eq_zero.1 h1).resolve_right hx
    · by_cases hb0 : cIndRep.toFun (F b) x = 0
      · rw [hb0, smul_zero]
      · exact absurd (hsupp b i x hb0 hx) hb
  have : Finite P := hv.finite_of_isNoetherian
  let : Fintype P := Fintype.ofFinite P
  refine ⟨Finset.univ.image r, fun h hh => ?_⟩
  let q : P := ⟨DoubleCoset.mk J K' h, h, rfl, hh⟩
  obtain ⟨j, hj, k, hk, e⟩ := DoubleCoset.eq.1 (hr q).1
  exact ⟨r q, Finset.mem_image_of_mem _ (Finset.mem_univ _), j, hj, k, hk, e⟩

/-- Let $K'$ be a compact open subgroup and $l$ a linear form fixed by $K'$. If $l(\pi(g) \, \mathtt{cIndRepBasic}(w)) \neq 0$, then a nonzero vector of $V^{K'}$ has support in $J g^{-1} K'$: the sum of the translates of $\pi(g) \, \mathtt{cIndRepBasic}(w)$ by $K'$. -/
theorem exists_fixed_of_apply_ne_zero (hJ : IsOpen (J : Set G)) (hΛ : IsOpen (Λ.ker : Set J))
    {K' : Subgroup G} (hK' : IsCompact (K' : Set G)) {l : Module.Dual ℂ (cIndRep J Λ).V}
    (hl : K' ≤ vecStabilizer (cIndRep J Λ).ρ.dual l) {g : G} {w : W}
    (hg : l ((cIndRep J Λ).ρ g (cIndRepBasic J Λ hJ hΛ w)) ≠ 0) :
    ∃ F ∈ fixedVectors (cIndRep J Λ).ρ K', F ≠ 0 ∧
      ∀ x, cIndRep.toFun F x ≠ 0 → ∃ j ∈ J, ∃ k ∈ K', x = j * g⁻¹ * k := by
  classical
  set π := (cIndRep J Λ).ρ with hπ
  set v := π g (cIndRepBasic J Λ hJ hΛ w) with hv
  let L : Subgroup K' := (vecStabilizer π v).subgroupOf K'
  have : CompactSpace K' := isCompact_iff_compactSpace.1 hK'
  have hL : IsOpen (L : Set K') := ((cIndRep J Λ).smooth v).preimage continuous_subtype_val
  have : Finite (K' ⧸ L) := Subgroup.quotient_finite_of_isOpen L hL
  let : Fintype (K' ⧸ L) := Fintype.ofFinite _
  have hout : ∀ (q : K' ⧸ L) (k : K'), (k : K' ⧸ L) = q → π (q.out : G) v = π k v := by
    intro q k hq
    have h := QuotientGroup.eq.1 (show ((q.out : K') : K' ⧸ L) = k by
      rw [QuotientGroup.out_eq', hq])
    have h' := (Subgroup.mem_subgroupOf.1 h)
    rw [mem_vecStabilizer] at h'
    have e : (k : G) = q.out * ((q.out⁻¹ * k : K') : G) := by
      rw [Subgroup.coe_mul, InvMemClass.coe_inv]
      group
    rw [e, map_mul, mul_apply_eq_comp, h']
  refine ⟨∑ q : K' ⧸ L, π (q.out : G) v, fun k hk => ?_, fun h0 => ?_, fun x hx => ?_⟩
  · rw [map_sum]
    have h1 : ∀ q : K' ⧸ L, π k (π (q.out : G) v) = π (((⟨k, hk⟩ : K') • q).out : G) v := by
      intro q
      rw [← mul_apply_eq_comp, ← map_mul]
      refine (hout _ ((⟨k, hk⟩ : K') * q.out) ?_).symm
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rfl
    simp only [h1]
    exact Fintype.sum_equiv (MulAction.toPerm (⟨k, hk⟩ : K')) _ _ fun _ => rfl
  · have h1 := congrArg l h0
    rw [map_sum, map_zero] at h1
    have h2 : ∀ q : K' ⧸ L, l (π (q.out : G) v) = l v := fun q =>
      apply_ρ_of_inv_mem_vecStabilizer (π := cIndRep J Λ) (hl (K'.inv_mem q.out.2)) v
    simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have hcard : (Fintype.card (K' ⧸ L) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    exact mul_ne_zero hcard hg h1
  · rw [cIndRep.toFun_sum] at hx
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    rw [hπ, cIndRep.toFun_ρ, hv, cIndRep.toFun_ρ, cIndRep.toFun_cIndRepBasic] at hq
    have hmem : x * (q.out : G) * g ∈ J := by
      by_contra hn
      exact hq (cIndRepBasicFun_of_not_mem J Λ w hn)
    refine ⟨_, hmem, ((q.out : K') : G)⁻¹, K'.inv_mem q.out.2, ?_⟩
    group

/-- **Admissible compact inductions are supercuspidal** (Bushnell and Henniart, 10.1 and 11.4). Let $\iota : Z \to G$ have central image, and assume that each open subgroup of $G$ contains a compact open subgroup. Let $J$ be open and compact modulo $\iota(Z)$, and $\Lambda$ a representation of $J$ with open kernel. If $c\text{-}\mathrm{Ind}_J^G \Lambda$ is admissible, then it is supercuspidal: each matrix coefficient has support in $C \iota(Z)$ for a compact set $C$. -/
theorem isSupercuspidal_cIndRep_of_isAdmissible {Z : Type*} [Group Z] (ι : Z →* G)
    (hι : ι.range ≤ Subgroup.center G)
    (hK : ∀ U : Subgroup G, IsOpen (U : Set G) →
      ∃ K' : Subgroup G, K' ≤ U ∧ IsOpen (K' : Set G) ∧ IsCompact (K' : Set G))
    (hJ : IsOpen (J : Set G)) (hΛ : IsOpen (Λ.ker : Set J)) (hc : IsCompactModCenter J ι.range)
    (hadm : (cIndRep J Λ).IsAdmissible) : (cIndRep J Λ).IsSupercuspidal ι := by
  classical
  intro f l
  obtain ⟨K₀, -, hK₀o, hK₀⟩ := hK ⊤ isOpen_univ
  obtain ⟨CJ, hCJ, hCJmem⟩ := exists_isCompact_of_isCompactModCenter hι hK₀ hK₀o hc
  obtain ⟨K', hK'l, hK'o, hK'⟩ := hK _ l.2
  obtain ⟨T, hT⟩ := exists_finset_of_finiteDimensional_cIndRep (hadm K' hK'o)
  let C₁ : Set G := (K' : Set G) * ((T.image (·⁻¹) : Finset G) : Set G) * CJ
  have hC₁ : IsCompact C₁ := (hK'.mul (Finset.finite_toSet _).isCompact).mul hCJ
  have key : ∀ g w,
      (l : Module.Dual ℂ (cIndRep J Λ).V) ((cIndRep J Λ).ρ g (cIndRepBasic J Λ hJ hΛ w)) ≠ 0 →
      ∃ c ∈ C₁, ∃ z ∈ ι.range, g = c * z := by
    intro g w hg
    obtain ⟨t, ht, j, hj, k, hk, e⟩ := hT g⁻¹ (exists_fixed_of_apply_ne_zero hJ hΛ hK' hK'l hg)
    obtain ⟨c, hc, z, hz, hjc⟩ := hCJmem j⁻¹ (J.inv_mem hj)
    refine ⟨k⁻¹ * t⁻¹ * c, Set.mul_mem_mul (Set.mul_mem_mul (K'.inv_mem hk)
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ ht))) hc, z, hz, ?_⟩
    rw [mul_assoc (k⁻¹ * t⁻¹), ← hjc, ← mul_inv_rev, ← mul_inv_rev, ← mul_assoc, ← e,
      inv_inv]
  obtain ⟨S, hS⟩ := eq_sum_translate_cIndRepBasic J Λ hJ hΛ f
  refine ⟨C₁ * (S : Set G), hC₁.mul S.finite_toSet.isCompact, fun g hg => ?_⟩
  unfold SmoothRep.coeff at hg
  rw [hS, map_sum, map_sum] at hg
  obtain ⟨s, hs, hs0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
  rw [← mul_apply_eq_comp, ← map_mul] at hs0
  obtain ⟨c, hc, _, ⟨z, rfl⟩, e⟩ := key _ _ hs0
  refine ⟨c * s, Set.mul_mem_mul hc (Finset.mem_coe.2 hs), z, ?_⟩
  have hz : ι z ∈ Subgroup.center G := hι ⟨z, rfl⟩
  calc g = g * s⁻¹ * s := by group
    _ = c * ι z * s := by rw [e]
    _ = c * s * ι z := by rw [mul_assoc, ← Subgroup.mem_center_iff.1 hz s, mul_assoc]

end Supercuspidal

end Langlands

namespace Langlands.LocalGL2

universe u

open SmoothRep

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Compact induction of types** for $GL_2(K)$ (Bushnell and Henniart, 11.4 and 15.1). Let $J$ be an open subgroup of $GL_2(K)$ that is compact modulo the centre, and $\Lambda$ a finite-dimensional irreducible representation of $J$ with open kernel. If each $g$ that intertwines $\Lambda$ lies in $J$, then $c\text{-}\mathrm{Ind}_J^{GL_2(K)} \Lambda$ is irreducible and supercuspidal. -/
theorem isIrreducible_isSupercuspidal_cIndRep {J : Subgroup (GL (Fin 2) K)} {W : Type u}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {Λ : Representation ℂ J W}
    (hJ : IsOpen (J : Set (GL (Fin 2) K))) (hΛ : IsOpen (Λ.ker : Set J))
    [Λ.IsIrreducible] (hc : IsCompactModCenter J (scalarGL K 2).range)
    (hI : ∀ g, IntertwinesRep J Λ g → g ∈ J) :
    (cIndRep J Λ).IsIrreducible ∧ (cIndRep J Λ).IsSupercuspidal (scalarGL K 2) := by
  have h := isIrreducible_cIndRep J Λ hJ hΛ range_scalarGL_le_center hc hI
  exact ⟨h, Langlands.isSupercuspidal_cIndRep_of_isAdmissible (scalarGL K 2)
    range_scalarGL_le_center exists_isCompact_isOpen_le hJ hΛ hc
    (SmoothRep.isAdmissible_of_isIrreducible _ h)⟩

end Langlands.LocalGL2
