/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.CharacterValue
import Langlands.Local.QuaternionEmbedding
import Langlands.Statements.LocalLanglands

/-!
# The local Jacquet-Langlands correspondence from five classical inputs

The statement `Langlands.JacquetLanglandsGL2` asks for a unique bijection $\mathrm{JL}$ from the discrete series of $GL_2(K)$ to the irreducible representations of $D^\times$, where $D$ is the quaternion division algebra over $K$, such that $\theta_\pi(g) = -\theta_{\mathrm{JL}(\pi)}(d)$ for each regular elliptic $g$ and each $d$ that matches $g$. This file proves it from five named classical results. The construction of the bijection, its injectivity and surjectivity, the independence of the choice of representatives and the uniqueness are proved here.

## Main definitions

* `Langlands.SmoothRep.HasCharacter`: the character values of $\pi$ are given by a function $\theta$.
* `Langlands.HasJLCharacterIdentity`: the character identity $\theta_{\pi'}(d) = -\theta_\pi(g)$ for matching $g$ and $d$.
* `Langlands.JLCharacterIdentityExists`: hypothesis 1, the local character identity of Jacquet and Langlands in both directions.
* `Langlands.DiscreteSeriesHasEllipticCharacter`: hypothesis 2, the character of a discrete series exists at each regular elliptic element.
* `Langlands.DiscreteSeriesEllipticDetermined`: hypothesis 3, a discrete series is determined by its character on the regular elliptic set.
* `Langlands.QuaternionCharacterTheory`: hypothesis 4, the characters of $D^\times$ are functions and determine the representation on the regular elliptic set.
* `Langlands.EllipticHasQuaternionMatch`: hypothesis 5, each regular elliptic $g$ matches some $d \in D^\times$.

## Main results

* `Langlands.HasJLCharacterIdentity.of_iso`: the character identity only depends on the isomorphism classes.
* `Langlands.HasJLCharacterIdentity.iso_right`: two representations of $D^\times$ in the identity with the same discrete series are isomorphic.
* `Langlands.HasJLCharacterIdentity.iso_left`: two discrete series in the identity with the same representation of $D^\times$ are isomorphic.
* `Langlands.jacquetLanglandsGL2_of_hypotheses`: the five hypotheses imply `Langlands.JacquetLanglandsGL2`.
* `Langlands.ellipticHasQuaternionMatch_of_localQuaternionSplitting`: hypothesis 5 follows from `Langlands.LocalQuaternionSplitting`.
* `Langlands.jacquetLanglandsGL2_of_splitting`: the same reduction, with `Langlands.LocalQuaternionSplitting` as hypothesis 5.

## Proof notes

For a class $x$ of discrete series, choose a representative $\pi$ and, by hypothesis 1, a representation $\pi'$ of $D^\times$ in the identity with $\pi$. Set $\mathrm{JL}(x) = [\pi']$. The identity is kept by isomorphisms (`Langlands.SmoothRep.IsCharacterValue.of_iso`), so it holds for all representatives.

If $\pi'_1$ and $\pi'_2$ are both in the identity with $\pi$, then for each regular elliptic $g$ hypothesis 2 gives a value $c$ of $\theta_\pi(g)$, so $\theta_{\pi'_1}(d) = -c = \theta_{\pi'_2}(d)$ for each matching $d$, and hypothesis 4 gives $\pi'_1 \cong \pi'_2$. This gives the uniqueness of $\mathrm{JL}$ and its surjectivity, with the second half of hypothesis 1.

If $\pi_1$ and $\pi_2$ are both in the identity with $\pi'$, take a regular elliptic $g$, the values $c_i$ of $\theta_{\pi_i}(g)$ from hypothesis 2 and a matching $d$ from hypothesis 5. Then $-c_1$ and $-c_2$ are both values of $\theta_{\pi'}(d)$, so $c_1 = c_2$ by hypothesis 4. Hypothesis 3 gives $\pi_1 \cong \pi_2$. This is the injectivity.

## Still open

* Hypothesis 5 follows from `Langlands.LocalQuaternionSplitting` (`Langlands.ellipticHasQuaternionMatch_of_localQuaternionSplitting`). That each separable quadratic extension of $K$ splits $D$ is not formalized.
* Hypothesis 4 holds since each irreducible smooth representation of the group $D^\times$, compact modulo its centre, has finite dimension; then `Langlands.SmoothRep.isCharacterValue_iff_trace` gives the character as a trace. The topology of $D^\times$ and the linear independence of characters are not formalized.
* Hypotheses 1, 2 and 3 are deep results of harmonic analysis on $GL_2(K)$: the comparison of trace formulas, the local constancy of characters on the regular set, and the orthogonality relations for elliptic characters.

## References

* H. Jacquet, R. P. Langlands, Automorphic forms on GL(2), LNM 114, Springer, 1970, sections 7 and 15.
* P. Deligne, D. Kazhdan, M.-F. Vignéras, Représentations des algèbres centrales simples p-adiques, in Représentations des groupes réductifs sur un corps local, Hermann, 1984.
* A. I. Badulescu, Correspondance de Jacquet-Langlands pour les corps locaux de caractéristique non nulle, Ann. Sci. ENS 35 (2002).
* D. Kazhdan, Cuspidal geometry of p-adic groups, J. Analyse Math. 47 (1986).
* L. Clozel, Invariant harmonic analysis on the Schwartz space of a reductive p-adic group, in Harmonic analysis on reductive groups, Birkhäuser, 1991.
* Harish-Chandra, Admissible invariant distributions on reductive p-adic groups, University Lecture Series 16, AMS, 1999.
* C. J. Bushnell, G. Henniart, The local Langlands conjecture for GL(2), Grundlehren 335, Springer, 2006, chapter 13.
* J.-P. Serre, Local fields, Graduate Texts in Mathematics 67, Springer, 1979, chapter XIII.
-/

namespace Langlands

universe u

open Matrix

/-- The character values of $\pi$ are given by the function $\theta$: $c$ is a value of the character at $g$ exactly when $c = \theta(g)$. -/
def SmoothRep.HasCharacter {G : Type u} [Group G] [TopologicalSpace G] (π : SmoothRep G)
    (θ : G → ℂ) : Prop :=
  ∀ g c, π.IsCharacterValue g c ↔ c = θ g

section Identity

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (D : Type u) [DivisionRing D] [Algebra K D] [FiniteDimensional K D] [TopologicalSpace D]

/-- The character identity of Jacquet and Langlands between $\pi$ of $GL_2(K)$ and $\pi'$ of $D^\times$: if $c$ is a value of $\theta_\pi$ at a regular elliptic $g$ and $d$ matches $g$, then $-c$ is a value of $\theta_{\pi'}$ at $d$. This is the condition in `Langlands.JacquetLanglandsGL2`. -/
def HasJLCharacterIdentity (π : SmoothRep (GL (Fin 2) K)) (π' : SmoothRep Dˣ) : Prop :=
  ∀ (g : GL (Fin 2) K) (d : Dˣ), IsRegularElliptic K g → IsMatching K g d →
    ∀ c : ℂ, π.IsCharacterValue g c → π'.IsCharacterValue d (-c)

end Identity

/-- **Hypothesis 1: the local character identity** (Jacquet and Langlands, Theorem 15.1; Deligne, Kazhdan and Vignéras in characteristic zero; Badulescu in positive characteristic). Let $D$ be the quaternion division algebra over $K$. Each discrete series $\pi$ of $GL_2(K)$ is in the character identity with some irreducible representation of $D^\times$, and each irreducible representation of $D^\times$ is in the character identity with some discrete series. The proof compares the trace formulas of $GL_2$ and of $D^\times$ over a number field. -/
def JLCharacterIdentityExists : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (D : Type u) [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    [TopologicalSpace D] [IsModuleTopology K D], Module.finrank K D = 4 →
      (∀ π : IrrRep (GL (Fin 2) K), IsDiscreteSeries K π.1 →
        ∃ π' : IrrRep Dˣ, HasJLCharacterIdentity K D π.1 π'.1) ∧
      ∀ π' : IrrRep Dˣ, ∃ π : IrrRep (GL (Fin 2) K), IsDiscreteSeries K π.1 ∧
        HasJLCharacterIdentity K D π.1 π'.1

/-- **Hypothesis 2: the character on the regular elliptic set** (Harish-Chandra; Jacquet and Langlands, section 7, for $GL_2$). The Harish-Chandra character of an irreducible admissible representation of $GL_2(K)$ is a locally constant function near each regular element. So for each discrete series $\pi$ and each regular elliptic $g$, $\theta_\pi(g)$ has a value in the pointwise form of `Langlands.SmoothRep.IsCharacterValue`. -/
def DiscreteSeriesHasEllipticCharacter : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (π : IrrRep (GL (Fin 2) K)), IsDiscreteSeries K π.1 →
      ∀ g : GL (Fin 2) K, IsRegularElliptic K g → ∃ c : ℂ, π.1.IsCharacterValue g c

/-- **Hypothesis 3: discrete series are determined by their elliptic characters** (Kazhdan; Clozel; for $GL_2$ also Jacquet and Langlands, section 15). The characters of the discrete series satisfy orthogonality relations on the regular elliptic set. So two discrete series of $GL_2(K)$ whose characters agree at each regular elliptic element are isomorphic. -/
def DiscreteSeriesEllipticDetermined : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (π₁ π₂ : IrrRep (GL (Fin 2) K)), IsDiscreteSeries K π₁.1 → IsDiscreteSeries K π₂.1 →
      (∀ g : GL (Fin 2) K, IsRegularElliptic K g →
        ∃ c : ℂ, π₁.1.IsCharacterValue g c ∧ π₂.1.IsCharacterValue g c) →
      π₁.1.Iso π₂.1

/-- **Hypothesis 4: the characters of $D^\times$** (Bushnell and Henniart, section 54). The group $D^\times$ is compact modulo its centre, so each irreducible smooth representation $\pi'$ has finite dimension and its character is the function $d \mapsto \mathrm{tr}\,\pi'(d)$. This function is locally constant, and the elements of $D^\times$ that match a regular elliptic element of $GL_2(K)$ are dense. The characters of pairwise non isomorphic irreducible representations of finite dimension are linearly independent (Frobenius, Burnside). So two irreducible representations whose characters agree at each such element are isomorphic. -/
def QuaternionCharacterTheory : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (D : Type u) [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    [TopologicalSpace D] [IsModuleTopology K D], Module.finrank K D = 4 →
      (∀ π' : IrrRep Dˣ, ∃ θ : Dˣ → ℂ, π'.1.HasCharacter θ) ∧
      ∀ (π₁ π₂ : IrrRep Dˣ) (θ₁ θ₂ : Dˣ → ℂ), π₁.1.HasCharacter θ₁ → π₂.1.HasCharacter θ₂ →
        (∀ (g : GL (Fin 2) K) (d : Dˣ), IsRegularElliptic K g → IsMatching K g d → θ₁ d = θ₂ d) →
          π₁.1.Iso π₂.1

/-- **Hypothesis 5: each regular elliptic element matches** (Hasse; Serre, Local fields, chapter XIII). Each separable quadratic extension of $K$ embeds in the quaternion division algebra $D$. So for each regular elliptic $g \in GL_2(K)$ there is $d \in D^\times$ whose reduced characteristic polynomial is the characteristic polynomial of $g$. -/
def EllipticHasQuaternionMatch : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (D : Type u) [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D],
      Module.finrank K D = 4 →
        ∀ g : GL (Fin 2) K, IsRegularElliptic K g → ∃ d : Dˣ, IsMatching K g d

section Core

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {D : Type u} [DivisionRing D] [Algebra K D] [FiniteDimensional K D] [TopologicalSpace D]

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
/-- The character identity only depends on the isomorphism classes of the two representations. -/
theorem HasJLCharacterIdentity.of_iso {π₁ π₂ : SmoothRep (GL (Fin 2) K)} {σ₁ σ₂ : SmoothRep Dˣ}
    (h : HasJLCharacterIdentity K D π₁ σ₁) (hπ : π₂.Iso π₁) (hσ : σ₁.Iso σ₂) :
    HasJLCharacterIdentity K D π₂ σ₂ :=
  fun g d hg hm c hc => (h g d hg hm c (hc.of_iso hπ)).of_iso hσ

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
/-- If $\pi$ has a character value at each regular elliptic element, then two representations of $D^\times$ in the character identity with $\pi$ are isomorphic, as soon as characters of $D^\times$ are functions that determine the representation on the matching elements. -/
theorem HasJLCharacterIdentity.iso_right {π : SmoothRep (GL (Fin 2) K)} {σ₁ σ₂ : IrrRep Dˣ}
    (hπ : ∀ g : GL (Fin 2) K, IsRegularElliptic K g → ∃ c : ℂ, π.IsCharacterValue g c)
    (hθ : ∀ σ : IrrRep Dˣ, ∃ θ : Dˣ → ℂ, σ.1.HasCharacter θ)
    (hdet : ∀ (σ₁ σ₂ : IrrRep Dˣ) (θ₁ θ₂ : Dˣ → ℂ), σ₁.1.HasCharacter θ₁ →
      σ₂.1.HasCharacter θ₂ →
      (∀ (g : GL (Fin 2) K) (d : Dˣ), IsRegularElliptic K g → IsMatching K g d → θ₁ d = θ₂ d) →
        σ₁.1.Iso σ₂.1)
    (h₁ : HasJLCharacterIdentity K D π σ₁.1) (h₂ : HasJLCharacterIdentity K D π σ₂.1) :
    σ₁.1.Iso σ₂.1 := by
  obtain ⟨θ₁, hθ₁⟩ := hθ σ₁
  obtain ⟨θ₂, hθ₂⟩ := hθ σ₂
  refine hdet σ₁ σ₂ θ₁ θ₂ hθ₁ hθ₂ fun g d hg hm => ?_
  obtain ⟨c, hc⟩ := hπ g hg
  rw [← (hθ₁ d (-c)).1 (h₁ g d hg hm c hc), ← (hθ₂ d (-c)).1 (h₂ g d hg hm c hc)]

/-- Two discrete series in the character identity with the same representation $\sigma$ of $D^\times$ are isomorphic, given the character values of the discrete series, the matching of regular elliptic elements, the uniqueness of the character values of $\sigma$ and the determination of discrete series by their elliptic characters. -/
theorem HasJLCharacterIdentity.iso_left {π₁ π₂ : IrrRep (GL (Fin 2) K)} {σ : SmoothRep Dˣ}
    (hds₁ : IsDiscreteSeries K π₁.1) (hds₂ : IsDiscreteSeries K π₂.1)
    (hπ : ∀ π : IrrRep (GL (Fin 2) K), IsDiscreteSeries K π.1 →
      ∀ g : GL (Fin 2) K, IsRegularElliptic K g → ∃ c : ℂ, π.1.IsCharacterValue g c)
    (hdet : ∀ π₁ π₂ : IrrRep (GL (Fin 2) K), IsDiscreteSeries K π₁.1 → IsDiscreteSeries K π₂.1 →
      (∀ g : GL (Fin 2) K, IsRegularElliptic K g →
        ∃ c : ℂ, π₁.1.IsCharacterValue g c ∧ π₂.1.IsCharacterValue g c) →
      π₁.1.Iso π₂.1)
    (hmatch : ∀ g : GL (Fin 2) K, IsRegularElliptic K g → ∃ d : Dˣ, IsMatching K g d)
    {θ : Dˣ → ℂ} (hθ : σ.HasCharacter θ)
    (h₁ : HasJLCharacterIdentity K D π₁.1 σ) (h₂ : HasJLCharacterIdentity K D π₂.1 σ) :
    π₁.1.Iso π₂.1 := by
  refine hdet π₁ π₂ hds₁ hds₂ fun g hg => ?_
  obtain ⟨c₁, hc₁⟩ := hπ π₁ hds₁ g hg
  obtain ⟨c₂, hc₂⟩ := hπ π₂ hds₂ g hg
  obtain ⟨d, hd⟩ := hmatch g hg
  have e₁ := (hθ d _).1 (h₁ g d hg hd c₁ hc₁)
  have e₂ := (hθ d _).1 (h₂ g d hg hd c₂ hc₂)
  have h : c₁ = c₂ := neg_inj.1 (e₁.trans e₂.symm)
  exact ⟨c₁, hc₁, h ▸ hc₂⟩

end Core

/-- Two irreducible representations with the same class are isomorphic. -/
theorem IrrSmooth.iso_of_mk_eq {G : Type u} [Group G] [TopologicalSpace G]
    {π π' : IrrRep G} (h : IrrSmooth.mk π = IrrSmooth.mk π') : π.1.Iso π'.1 :=
  Quotient.exact h

/-- Two isomorphic irreducible representations have the same class. -/
theorem IrrSmooth.mk_eq_of_iso {G : Type u} [Group G] [TopologicalSpace G]
    {π π' : IrrRep G} (h : π.1.Iso π'.1) : IrrSmooth.mk π = IrrSmooth.mk π' :=
  Quotient.sound h

/-- Each class of irreducible representations has a representative. -/
theorem IrrSmooth.exists_mk_eq {G : Type u} [Group G] [TopologicalSpace G]
    (x : IrrSmooth G) : ∃ π : IrrRep G, IrrSmooth.mk π = x :=
  Quotient.exists_rep x

/-- **The local Jacquet-Langlands correspondence, proved modulo five classical results.** The local character identity (`Langlands.JLCharacterIdentityExists`), the existence of characters of discrete series on the regular elliptic set (`Langlands.DiscreteSeriesHasEllipticCharacter`), the determination of discrete series by their elliptic characters (`Langlands.DiscreteSeriesEllipticDetermined`), the character theory of $D^\times$ (`Langlands.QuaternionCharacterTheory`) and the matching of regular elliptic elements (`Langlands.EllipticHasQuaternionMatch`) imply `Langlands.JacquetLanglandsGL2`. -/
theorem jacquetLanglandsGL2_of_hypotheses (h₁ : JLCharacterIdentityExists.{u})
    (h₂ : DiscreteSeriesHasEllipticCharacter.{u}) (h₃ : DiscreteSeriesEllipticDetermined.{u})
    (h₄ : QuaternionCharacterTheory.{u}) (h₅ : EllipticHasQuaternionMatch.{u}) :
    JacquetLanglandsGL2.{u} := by
  intro K _ _ _ _ D _ _ _ _ _ _ h4
  obtain ⟨hex, hsurj⟩ := h₁ K D h4
  have hchar := h₂ K
  have hdet := h₃ K
  obtain ⟨hθ, hθdet⟩ := h₄ K D h4
  have hmatch := h₅ K D h4
  -- The type of classes of discrete series.
  let DS := {x : IrrSmooth (GL (Fin 2) K) // ∃ π : IrrRep (GL (Fin 2) K),
    IrrSmooth.mk π = x ∧ IsDiscreteSeries K π.1}
  -- The chosen representation of `Dˣ` for a class of discrete series.
  let σ : DS → IrrRep Dˣ := fun x => (hex x.2.choose x.2.choose_spec.2).choose
  have hσ : ∀ x : DS, HasJLCharacterIdentity K D x.2.choose.1 (σ x).1 :=
    fun x => (hex x.2.choose x.2.choose_spec.2).choose_spec
  let f : DS → IrrSmooth Dˣ := fun x => IrrSmooth.mk (σ x)
  -- The identity holds for all representatives.
  have hf : ∀ (x : DS) (π : IrrRep (GL (Fin 2) K)) (π' : IrrRep Dˣ), IrrSmooth.mk π = x.1 →
      IrrSmooth.mk π' = f x → HasJLCharacterIdentity K D π.1 π'.1 := by
    intro x π π' hπ hπ'
    refine (hσ x).of_iso (IrrSmooth.iso_of_mk_eq (hπ.trans x.2.choose_spec.1.symm))
      (IrrSmooth.iso_of_mk_eq hπ'.symm)
  have hinj : Function.Injective f := by
    intro x₁ x₂ h
    have e : (σ x₂).1.Iso (σ x₁).1 := IrrSmooth.iso_of_mk_eq h.symm
    have hi := HasJLCharacterIdentity.iso_left x₁.2.choose_spec.2 x₂.2.choose_spec.2 hchar hdet
      hmatch (hθ (σ x₁)).choose_spec (hσ x₁) ((hσ x₂).of_iso (SmoothRep.Iso.refl _) e)
    exact Subtype.ext (x₁.2.choose_spec.1.symm.trans
      ((IrrSmooth.mk_eq_of_iso hi).trans x₂.2.choose_spec.1))
  have hsur : Function.Surjective f := by
    intro y
    obtain ⟨π', rfl⟩ := IrrSmooth.exists_mk_eq y
    obtain ⟨π, hds, hπ⟩ := hsurj π'
    refine ⟨⟨IrrSmooth.mk π, π, rfl, hds⟩, IrrSmooth.mk_eq_of_iso ?_⟩
    exact HasJLCharacterIdentity.iso_right (hchar π hds) hθ hθdet (hf _ π _ rfl rfl) hπ
  refine ⟨Equiv.ofBijective f ⟨hinj, hsur⟩, fun x π π' hπ hπ' => hf x π π' hπ hπ', ?_⟩
  intro JL hJL
  ext x
  obtain ⟨π', hπ'⟩ := IrrSmooth.exists_mk_eq (JL x)
  rw [← hπ']
  refine IrrSmooth.mk_eq_of_iso (HasJLCharacterIdentity.iso_right
    (hchar _ x.2.choose_spec.2) hθ hθdet
    (hJL x x.2.choose π' x.2.choose_spec.1 hπ') (hσ x))

/-- **Matching follows from the splitting of quaternion algebras.** The local splitting fact `Langlands.LocalQuaternionSplitting` implies the matching hypothesis `Langlands.EllipticHasQuaternionMatch`. -/
theorem ellipticHasQuaternionMatch_of_localQuaternionSplitting
    (H : LocalQuaternionSplitting.{u}) : EllipticHasQuaternionMatch.{u} :=
  fun K _ _ _ _ D _ _ _ _ h4 _ hg => exists_isMatching_of_isRegularElliptic H K D h4 hg

/-- **The local Jacquet-Langlands correspondence, with the splitting hypothesis.** This is `Langlands.jacquetLanglandsGL2_of_hypotheses` with the matching hypothesis replaced by the splitting of the quaternion algebra over each separable quadratic extension (`Langlands.LocalQuaternionSplitting`). -/
theorem jacquetLanglandsGL2_of_splitting (h₁ : JLCharacterIdentityExists.{u})
    (h₂ : DiscreteSeriesHasEllipticCharacter.{u}) (h₃ : DiscreteSeriesEllipticDetermined.{u})
    (h₄ : QuaternionCharacterTheory.{u}) (h₅ : LocalQuaternionSplitting.{u}) :
    JacquetLanglandsGL2.{u} :=
  jacquetLanglandsGL2_of_hypotheses h₁ h₂ h₃ h₄
    (ellipticHasQuaternionMatch_of_localQuaternionSplitting h₅)

end Langlands
