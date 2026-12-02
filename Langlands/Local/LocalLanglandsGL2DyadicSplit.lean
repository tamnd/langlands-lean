/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.LocalLanglandsGL2Dyadic

/-!
# The local Langlands correspondence for $GL_2$ at $p = 2$: the dihedral and the primitive parts

This file splits the hypothesis `Langlands.LocalLanglandsGL2DyadicPositiveLevel` into two smaller hypotheses. A supercuspidal class $x$ is dihedral if $x \otimes \chi \cong x$ for a smooth quadratic character $\chi \ne 1$ of $K^\times$. An irreducible parameter $y$ is imprimitive if $y \otimes \varphi \cong y$ for a quadratic character $\varphi \ne 1$ of $W_K$ with open kernel. The positive level correspondence follows from a correspondence on the dihedral classes and a correspondence on the other classes. In the same way the dihedral correspondence follows from a correspondence on the classes with $x \otimes \kappa_u \cong x$ for the unramified quadratic character $\kappa_u$ and a correspondence on the other dihedral classes.

## Main definitions

* `Langlands.LocalGL2.IsDihedral`: $x \otimes (\chi \circ \det) \cong x$ for a smooth character $\chi \ne 1$ with $\chi^2 = 1$.
* `Langlands.LocalGL2.IsImprimitive`: $y \otimes \varphi \cong y$ for a character $\varphi \ne 1$ of $W_K$ with open kernel and $\varphi^2 = 1$.
* `Langlands.LocalGL2.IsClassEquiv`: the properties of `Langlands.LocalGL2.IsPositiveLevelEquiv` for a bijection between any set of classes and any set of parameters.
* `Langlands.LocalGL2.glueEquiv`: the bijection glued from a bijection on a part and a bijection on its complement.
* `Langlands.LocalLanglandsGL2DyadicDihedral`: at $p = 2$ there is a bijection with `Langlands.LocalGL2.IsClassEquiv` from the dihedral classes that are not of level zero to the imprimitive parameters that are not of level zero.
* `Langlands.LocalLanglandsGL2DyadicPrimitive`: at $p = 2$ there is a bijection with `Langlands.LocalGL2.IsClassEquiv` from the classes that are not of level zero and not dihedral to the parameters that are not of level zero and not imprimitive.
* `Langlands.LocalGL2.unramQuadChar`: the unramified quadratic character $\kappa_u(x) = (-1)^{\mathrm{ord}(x)}$.
* `Langlands.LocalGL2.IsUnramDihedral` and `Langlands.LocalGL2.IsUnramImprimitive`: invariance under $\kappa_u \circ \det$, and invariance under the character of $W_K$ that corresponds to $\kappa_u$.
* `Langlands.LocalLanglandsGL2DyadicUnramified` and `Langlands.LocalLanglandsGL2DyadicRamified`: the dihedral hypothesis on the unramified dihedral classes and on the other dihedral classes.

## Main results

* `Langlands.LocalGL2.isTwist_self_iff_of_isTwist`: a twist does not change the invariance under a twist.
* `Langlands.LocalGL2.isDihedral_iff_of_isTwist`: a twist of $x$ is dihedral exactly when $x$ is dihedral.
* `Langlands.LocalGL2.isUnramDihedral_iff_of_isTwist`: a twist of $x$ is unramified dihedral exactly when $x$ is unramified dihedral.
* `Langlands.LocalGL2.isClassEquiv_glueEquiv`: if the part is stable under twists, the glued bijection has the properties when the two pieces have them.
* `Langlands.localLanglandsGL2DyadicPositiveLevel_of_dihedral_primitive`: the two hypotheses give `Langlands.LocalLanglandsGL2DyadicPositiveLevel`.
* `Langlands.localLanglandsGL2_of_dyadicDihedral_primitive`: the two hypotheses give `Langlands.LocalLanglandsGL2`.
* `Langlands.localLanglandsGL2DyadicDihedral_of_unramified_ramified`: the unramified and the ramified hypotheses give `Langlands.LocalLanglandsGL2DyadicDihedral`.
* `Langlands.localLanglandsGL2_of_dyadicUnramified_ramified_primitive`: the three hypotheses give `Langlands.LocalLanglandsGL2`.

## Proof notes

The properties of `Langlands.LocalGL2.IsClassEquiv` are of three kinds. The central character property is about one class. The twist property is about two classes that are twists of each other, and a twist does not change the dihedral property, because twists commute: $(\pi \otimes \theta) \otimes \kappa \cong (\pi \otimes \kappa) \otimes \theta$. The contragredient property is about two classes that are contragredients of each other, and each piece is stable under contragredients by its own hypothesis. So each pair of classes in a property lies in one piece, and the property of the glued bijection is the property of that piece.

The stability of each piece under contragredients is part of its hypothesis, as for `Langlands.LocalGL2.IsPositiveLevelEquiv`. A proof of it needs $\check{\check\pi} \cong \pi$, which is not in the library.

## Still open

* `Langlands.LocalLanglandsGL2DyadicUnramified`. These classes come from the admissible pairs $(L/K, \xi)$ with $L/K$ unramified and $\xi$ of positive level. The pair is tame even when $p = 2$, but the construction of `Langlands.Local.GL2TameTypes` assumes $2 \ne 0$ in $k_K$ throughout.
* `Langlands.LocalLanglandsGL2DyadicRamified`. These classes come from the pairs with $L/K$ ramified. The ramified quadratic extensions are wild when $p = 2$, so the tame construction does not apply to them.
* `Langlands.LocalLanglandsGL2DyadicPrimitive`. These are the exceptional supercuspidals of Kutzko, whose parameters have projective image $A_4$ or $S_4$.
* The classes of level zero are dihedral and the tame parameters are imprimitive, so the condition "not of level zero" in `Langlands.LocalLanglandsGL2DyadicPrimitive` is not needed. This is not proved here.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Grundlehren 335, Springer, 2006, Chapter 10.
* P. C. Kutzko, *The Langlands conjecture for GL_2 of a local field*, Ann. of Math. 112 (1980).
* J.-P. Labesse and R. P. Langlands, *L-indistinguishability for SL(2)*, Canad. J. Math. 31 (1979).
-/

universe u

namespace Langlands

namespace SmoothRep

/-- The kernel of the inverse of a character $\theta$ is the kernel of $\theta$, so it is open when the kernel of $\theta$ is open. -/
theorem isOpen_ker_inv {G : Type*} [Group G] [TopologicalSpace G] {θ : G →* ℂˣ}
    (hθ : IsOpen (θ.ker : Set G)) : IsOpen ((θ⁻¹).ker : Set G) := by
  have h : (θ⁻¹).ker = θ.ker := by
    ext g
    simp [MonoidHom.mem_ker]
  rw [h]
  exact hθ

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **A twist keeps the invariance under a twist.** If $\pi' \cong \pi \otimes \theta$ and $\pi \cong \pi \otimes \kappa$, then $\pi' \cong \pi' \otimes \kappa$. The proof is $\pi' \cong (\pi \otimes \kappa) \otimes \theta \cong \pi \otimes \kappa\theta = \pi \otimes \theta\kappa \cong \pi' \otimes \kappa$. -/
theorem iso_twist_self_of_iso_twist {π π' : SmoothRep G} {θ κ : G →* ℂˣ}
    (hθ : IsOpen (θ.ker : Set G)) (hκ : IsOpen (κ.ker : Set G)) (h : π'.Iso (π.twist θ hθ))
    (hπ : π.Iso (π.twist κ hκ)) : π'.Iso (π'.twist κ hκ) := by
  have hκθ := Langlands.isOpen_ker_mul hκ hθ
  have hθκ := Langlands.isOpen_ker_mul hθ hκ
  exact h.trans ((hπ.twist θ hθ).trans (((π.twist_twist_iso κ hκ θ hθ hκθ).trans
    ((π.twist_congr_iso (κ * θ) hκθ hθκ (mul_comm κ θ)).trans
      (π.twist_twist_iso θ hθ κ hκ hθκ).symm)).trans (h.symm.twist κ hκ)))

end SmoothRep

open Langlands.WeilGroup ValuativeRel

namespace LocalGL2

open GL2 LocalGL1 SmoothRep

section Glue

variable {α β : Type*} {A : Set α} {B : Set β}

open Classical in
/-- The bijection from $A$ to $B$ glued from a bijection $e_1$ from $A \cap D$ to $B \cap E$ and a bijection $e_2$ from $A \setminus D$ to $B \setminus E$. -/
noncomputable def glueEquiv (D : α → Prop) (E : β → Prop)
    (e₁ : {x | x ∈ A ∧ D x} ≃ {y | y ∈ B ∧ E y})
    (e₂ : {x | x ∈ A ∧ ¬D x} ≃ {y | y ∈ B ∧ ¬E y}) : A ≃ B where
  toFun a := if h : D a.1 then ⟨(e₁ ⟨a.1, a.2, h⟩).1, (e₁ ⟨a.1, a.2, h⟩).2.1⟩
    else ⟨(e₂ ⟨a.1, a.2, h⟩).1, (e₂ ⟨a.1, a.2, h⟩).2.1⟩
  invFun b := if h : E b.1 then ⟨(e₁.symm ⟨b.1, b.2, h⟩).1, (e₁.symm ⟨b.1, b.2, h⟩).2.1⟩
    else ⟨(e₂.symm ⟨b.1, b.2, h⟩).1, (e₂.symm ⟨b.1, b.2, h⟩).2.1⟩
  left_inv a := by
    obtain ⟨a, ha⟩ := a
    by_cases h : D a
    · have hE : E (e₁ ⟨a, ha, h⟩).1 := (e₁ ⟨a, ha, h⟩).2.2
      simp only [dite_eq_left h, dite_eq_left hE, Subtype.coe_eta, Equiv.symm_apply_apply]
    · have hE : ¬E (e₂ ⟨a, ha, h⟩).1 := (e₂ ⟨a, ha, h⟩).2.2
      simp only [dite_eq_right h, dite_eq_right hE, Subtype.coe_eta, Equiv.symm_apply_apply]
  right_inv b := by
    obtain ⟨b, hb⟩ := b
    by_cases h : E b
    · have hD : D (e₁.symm ⟨b, hb, h⟩).1 := (e₁.symm ⟨b, hb, h⟩).2.2
      simp only [dite_eq_left h, dite_eq_left hD, Subtype.coe_eta, Equiv.apply_symm_apply]
    · have hD : ¬D (e₂.symm ⟨b, hb, h⟩).1 := (e₂.symm ⟨b, hb, h⟩).2.2
      simp only [dite_eq_right h, dite_eq_right hD, Subtype.coe_eta, Equiv.apply_symm_apply]

/-- On the part $D$, the glued bijection is $e_1$. -/
theorem glueEquiv_apply_of_pos (D : α → Prop) (E : β → Prop)
    (e₁ : {x | x ∈ A ∧ D x} ≃ {y | y ∈ B ∧ E y})
    (e₂ : {x | x ∈ A ∧ ¬D x} ≃ {y | y ∈ B ∧ ¬E y}) {x : α} (hx : x ∈ A) (h : D x) :
    (glueEquiv D E e₁ e₂ ⟨x, hx⟩).1 = (e₁ ⟨x, hx, h⟩).1 := by
  simp only [glueEquiv, Equiv.coe_fn_mk, dite_eq_left h]

/-- Off the part $D$, the glued bijection is $e_2$. -/
theorem glueEquiv_apply_of_neg (D : α → Prop) (E : β → Prop)
    (e₁ : {x | x ∈ A ∧ D x} ≃ {y | y ∈ B ∧ E y})
    (e₂ : {x | x ∈ A ∧ ¬D x} ≃ {y | y ∈ B ∧ ¬E y}) {x : α} (hx : x ∈ A) (h : ¬D x) :
    (glueEquiv D E e₁ e₂ ⟨x, hx⟩).1 = (e₂ ⟨x, hx, h⟩).1 := by
  simp only [glueEquiv, Equiv.coe_fn_mk, dite_eq_right h]

end Glue

section Split

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- A class $x$ of $\mathrm{Irr}(GL_2(K))$ is dihedral if $x \otimes (\chi \circ \det) \cong x$ for a smooth character $\chi \ne 1$ of $K^\times$ with $\chi^2 = 1$. For a supercuspidal class this means that $x$ comes from the quadratic extension of $K$ that belongs to $\chi$ (Labesse and Langlands). -/
def IsDihedral (x : IrrSmooth (GL (Fin 2) K)) : Prop :=
  ∃ (χ : Kˣ →* ℂˣ) (hχ : IsSmoothChar K χ), χ ≠ 1 ∧ χ * χ = 1 ∧
    IrrSmooth.IsTwist x x (detChar K 2 χ) (isOpen_ker_detChar K 2 χ hχ)

/-- A class $y$ of $\mathrm{WD}_2(W_K)$ is imprimitive if $y \otimes \varphi \cong y$ for a character $\varphi \ne 1$ of $W_K$ with open kernel and $\varphi^2 = 1$. For an irreducible class this means that $y$ is induced from the quadratic extension of $K$ that belongs to $\varphi$. -/
def IsImprimitive (y : WDIso K 2) : Prop :=
  ∃ φ : WeilGroup K →* ℂˣ, IsOpen (φ.ker : Set (WeilGroup K)) ∧ φ ≠ 1 ∧ φ * φ = 1 ∧
    WDIso.IsTwist y y φ

/-- If $x \otimes \theta \cong x$, then each representative $\pi$ of $x$ has $\pi \cong \pi \otimes \theta$. -/
theorem iso_twist_of_isTwist_self {x : IrrSmooth (GL (Fin 2) K)} {θ : GL (Fin 2) K →* ℂˣ}
    (hθ : IsOpen (θ.ker : Set (GL (Fin 2) K))) (h : IrrSmooth.IsTwist x x θ hθ)
    {π : IrrRep (GL (Fin 2) K)} (hπ : IrrSmooth.mk π = x) : π.1.Iso (π.1.twist θ hθ) := by
  obtain ⟨σ, σ', hσ, hσ', hiso⟩ := h
  have h1 : π.1.Iso σ'.1 := mk_eq_mk_iff_iso.1 (hπ.trans hσ'.symm)
  have h2 : σ.1.Iso π.1 := mk_eq_mk_iff_iso.1 (hσ.trans hπ.symm)
  exact h1.trans (hiso.trans (h2.twist θ hθ))

/-- **A twist keeps the invariance under a twist.** If $y$ is a twist of $x$ by $\theta$ and $x \otimes \kappa \cong x$, then $y \otimes \kappa \cong y$. -/
theorem isTwist_self_of_isTwist {x y : IrrSmooth (GL (Fin 2) K)} {θ κ : GL (Fin 2) K →* ℂˣ}
    (hθ : IsOpen (θ.ker : Set (GL (Fin 2) K))) (hκ : IsOpen (κ.ker : Set (GL (Fin 2) K)))
    (hxy : IrrSmooth.IsTwist y x θ hθ) (hx : IrrSmooth.IsTwist x x κ hκ) :
    IrrSmooth.IsTwist y y κ hκ := by
  obtain ⟨π, π', hπ, hπ', hiso⟩ := hxy
  exact ⟨π', π', hπ', hπ', iso_twist_self_of_iso_twist hθ hκ hiso (iso_twist_of_isTwist_self hκ hx hπ)⟩

/-- **A class with a twist invariant under a twist is invariant under it.** If $y$ is a twist of $x$ by $\theta$ and $y \otimes \kappa \cong y$, then $x \otimes \kappa \cong x$. -/
theorem isTwist_self_of_isTwist' {x y : IrrSmooth (GL (Fin 2) K)} {θ κ : GL (Fin 2) K →* ℂˣ}
    (hθ : IsOpen (θ.ker : Set (GL (Fin 2) K))) (hκ : IsOpen (κ.ker : Set (GL (Fin 2) K)))
    (hxy : IrrSmooth.IsTwist y x θ hθ) (hy : IrrSmooth.IsTwist y y κ hκ) :
    IrrSmooth.IsTwist x x κ hκ := by
  obtain ⟨π, π', hπ, hπ', hiso⟩ := hxy
  exact ⟨π, π, hπ, hπ, iso_twist_self_of_iso_twist (SmoothRep.isOpen_ker_inv hθ) hκ
    (iso_twist_inv_of_iso hθ (SmoothRep.isOpen_ker_inv hθ) hiso.symm)
    (iso_twist_of_isTwist_self hκ hy hπ')⟩

/-- **A twist does not change the invariance under a twist.** If $y$ is a twist of $x$, then $x \otimes \kappa \cong x$ exactly when $y \otimes \kappa \cong y$. -/
theorem isTwist_self_iff_of_isTwist {x y : IrrSmooth (GL (Fin 2) K)} {θ κ : GL (Fin 2) K →* ℂˣ}
    (hθ : IsOpen (θ.ker : Set (GL (Fin 2) K))) (hκ : IsOpen (κ.ker : Set (GL (Fin 2) K)))
    (hxy : IrrSmooth.IsTwist y x θ hθ) :
    IrrSmooth.IsTwist x x κ hκ ↔ IrrSmooth.IsTwist y y κ hκ :=
  ⟨isTwist_self_of_isTwist hθ hκ hxy, isTwist_self_of_isTwist' hθ hκ hxy⟩

/-- **A twist of a dihedral class is dihedral.** -/
theorem IsDihedral.of_isTwist {x y : IrrSmooth (GL (Fin 2) K)} {θ : GL (Fin 2) K →* ℂˣ}
    (hθ : IsOpen (θ.ker : Set (GL (Fin 2) K))) (hxy : IrrSmooth.IsTwist y x θ hθ)
    (hx : IsDihedral x) : IsDihedral y := by
  obtain ⟨χ, hχ, h1, h2, hκ⟩ := hx
  exact ⟨χ, hχ, h1, h2, isTwist_self_of_isTwist hθ _ hxy hκ⟩

/-- **A class with a dihedral twist is dihedral.** -/
theorem IsDihedral.of_isTwist' {x y : IrrSmooth (GL (Fin 2) K)} {θ : GL (Fin 2) K →* ℂˣ}
    (hθ : IsOpen (θ.ker : Set (GL (Fin 2) K))) (hxy : IrrSmooth.IsTwist y x θ hθ)
    (hy : IsDihedral y) : IsDihedral x := by
  obtain ⟨χ, hχ, h1, h2, hκ⟩ := hy
  exact ⟨χ, hχ, h1, h2, isTwist_self_of_isTwist' hθ _ hxy hκ⟩

/-- **A twist does not change the dihedral property.** If $y$ is a twist of $x$, then $y$ is dihedral exactly when $x$ is dihedral. -/
theorem isDihedral_iff_of_isTwist {x y : IrrSmooth (GL (Fin 2) K)} {θ : GL (Fin 2) K →* ℂˣ}
    (hθ : IsOpen (θ.ker : Set (GL (Fin 2) K))) (hxy : IrrSmooth.IsTwist y x θ hθ) :
    IsDihedral x ↔ IsDihedral y :=
  ⟨IsDihedral.of_isTwist hθ hxy, IsDihedral.of_isTwist' hθ hxy⟩

variable (K) in
/-- The properties of a bijection $e$ from a set $A$ of classes of $\mathrm{Irr}(GL_2(K))$ to a set $B$ of classes of $\mathrm{WD}_2(W_K)$: central characters, twists and contragredients, and the stability of $A$ under contragredients. For $A$ and $B$ the classes that are not of level zero these are the properties of `Langlands.LocalGL2.IsPositiveLevelEquiv`. -/
def IsClassEquiv (art : Kˣ ≃ₜ* WeilGroup.Ab K) (A : Set (IrrSmooth (GL (Fin 2) K)))
    (B : Set (WDIso K 2)) (e : A ≃ B) : Prop :=
  (∀ (π : IrrRep (GL (Fin 2) K)) (hπ : IrrSmooth.mk π ∈ A) (ω : Kˣ →* ℂˣ),
      π.1.HasCentralChar ω → ∀ ρ : WeilDeligneRep K 2, WDIso.mk ρ = (e ⟨_, hπ⟩).1 →
        CharCorrespond K art ω ρ.det) ∧
    (∀ x (hx : x ∈ A) y (hy : y ∈ A) (χ : Kˣ →* ℂˣ) (hχ : IsSmoothChar K χ),
      IrrSmooth.IsTwist y x (detChar K 2 χ) (isOpen_ker_detChar K 2 χ hχ) →
        ∀ φ : WeilGroup K →* ℂˣ, CharCorrespond K art χ φ →
          WDIso.IsTwist (e ⟨y, hy⟩).1 (e ⟨x, hx⟩).1 φ) ∧
    (∀ x (hx : x ∈ A) y (hy : y ∈ A), IrrSmooth.IsContragredient y x →
      WDIso.IsDual (e ⟨y, hy⟩).1 (e ⟨x, hx⟩).1) ∧
    ∀ x y, x ∈ A → IrrSmooth.IsContragredient y x → y ∈ A

/-- **Gluing.** Let $D$ be a property of classes that a twist does not change. If $e_1$ from $A \cap D$ to $B \cap E$ and $e_2$ from $A \setminus D$ to $B \setminus E$ have the properties of `Langlands.LocalGL2.IsClassEquiv`, then the glued bijection from $A$ to $B$ has them. -/
theorem isClassEquiv_glueEquiv (art : Kˣ ≃ₜ* WeilGroup.Ab K)
    {A : Set (IrrSmooth (GL (Fin 2) K))} {B : Set (WDIso K 2)}
    (D : IrrSmooth (GL (Fin 2) K) → Prop) (E : WDIso K 2 → Prop)
    (hD : ∀ x y (χ : Kˣ →* ℂˣ) (hχ : IsSmoothChar K χ),
      IrrSmooth.IsTwist y x (detChar K 2 χ) (isOpen_ker_detChar K 2 χ hχ) → (D x ↔ D y))
    (e₁ : {x | x ∈ A ∧ D x} ≃ {y | y ∈ B ∧ E y}) (h₁ : IsClassEquiv K art _ _ e₁)
    (e₂ : {x | x ∈ A ∧ ¬D x} ≃ {y | y ∈ B ∧ ¬E y}) (h₂ : IsClassEquiv K art _ _ e₂) :
    IsClassEquiv K art A B (glueEquiv D E e₁ e₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro π hπ ω hω ρ hρ
    by_cases h : D (IrrSmooth.mk π)
    · rw [glueEquiv_apply_of_pos D E e₁ e₂ hπ h] at hρ
      exact h₁.1 π ⟨hπ, h⟩ ω hω ρ hρ
    · rw [glueEquiv_apply_of_neg D E e₁ e₂ hπ h] at hρ
      exact h₂.1 π ⟨hπ, h⟩ ω hω ρ hρ
  · intro x hx y hy χ hχ hxy φ hφ
    by_cases h : D x
    · have h' : D y := (hD x y χ hχ hxy).1 h
      rw [glueEquiv_apply_of_pos D E e₁ e₂ hx h, glueEquiv_apply_of_pos D E e₁ e₂ hy h']
      exact h₁.2.1 x ⟨hx, h⟩ y ⟨hy, h'⟩ χ hχ hxy φ hφ
    · have h' : ¬D y := fun h' => h ((hD x y χ hχ hxy).2 h')
      rw [glueEquiv_apply_of_neg D E e₁ e₂ hx h, glueEquiv_apply_of_neg D E e₁ e₂ hy h']
      exact h₂.2.1 x ⟨hx, h⟩ y ⟨hy, h'⟩ χ hχ hxy φ hφ
  · intro x hx y hy hxy
    by_cases h : D x
    · have h' : D y := (h₁.2.2.2 x y ⟨hx, h⟩ hxy).2
      rw [glueEquiv_apply_of_pos D E e₁ e₂ hx h, glueEquiv_apply_of_pos D E e₁ e₂ hy h']
      exact h₁.2.2.1 x ⟨hx, h⟩ y ⟨hy, h'⟩ hxy
    · have h' : ¬D y := (h₂.2.2.2 x y ⟨hx, h⟩ hxy).2
      rw [glueEquiv_apply_of_neg D E e₁ e₂ hx h, glueEquiv_apply_of_neg D E e₁ e₂ hy h']
      exact h₂.2.2.1 x ⟨hx, h⟩ y ⟨hy, h'⟩ hxy
  · intro x y hx hxy
    by_cases h : D x
    · exact (h₁.2.2.2 x y ⟨hx, h⟩ hxy).1
    · exact (h₂.2.2.2 x y ⟨hx, h⟩ hxy).1

variable (K) in
/-- The supercuspidal classes that are not of level zero. -/
def positiveLevelClasses : Set (IrrSmooth (GL (Fin 2) K)) :=
  {x | x ∈ scClasses K ∧ x ∉ levelZeroClasses K}

variable (K) in
/-- The irreducible classes that are not the tame parameters of level zero. -/
def positiveLevelParams : Set (WDIso K 2) :=
  {y | y ∈ irrClasses K ∧ y ∉ levelZeroParams K}

/-- `Langlands.LocalGL2.IsPositiveLevelEquiv` is `Langlands.LocalGL2.IsClassEquiv` for the classes that are not of level zero. -/
theorem isPositiveLevelEquiv_iff_isClassEquiv (art : Kˣ ≃ₜ* WeilGroup.Ab K)
    (ep : {x // x ∈ scClasses K ∧ x ∉ levelZeroClasses K} ≃
      {y // y ∈ irrClasses K ∧ y ∉ levelZeroParams K}) :
    IsPositiveLevelEquiv K art ep ↔
      IsClassEquiv K art (positiveLevelClasses K) (positiveLevelParams K) ep :=
  Iff.rfl

variable (K) in
/-- The dihedral supercuspidal classes that are not of level zero. -/
def posDihedralClasses : Set (IrrSmooth (GL (Fin 2) K)) :=
  {x | x ∈ positiveLevelClasses K ∧ IsDihedral x}

variable (K) in
/-- The imprimitive irreducible classes that are not the tame parameters of level zero. -/
def posImprimitiveParams : Set (WDIso K 2) :=
  {y | y ∈ positiveLevelParams K ∧ IsImprimitive y}

variable (K) in
/-- The supercuspidal classes that are not of level zero and not dihedral. -/
def primitiveClasses : Set (IrrSmooth (GL (Fin 2) K)) :=
  {x | x ∈ positiveLevelClasses K ∧ ¬IsDihedral x}

variable (K) in
/-- The irreducible classes that are not the tame parameters of level zero and not imprimitive. -/
def primitiveParams : Set (WDIso K 2) :=
  {y | y ∈ positiveLevelParams K ∧ ¬IsImprimitive y}

variable (K) in
/-- The unramified quadratic character $x \mapsto (-1)^{\mathrm{ord}(x)}$ of $K^\times$. It is the square of `Langlands.LocalGL2.rectUnr`. -/
noncomputable def unramQuadChar : Kˣ →* ℂˣ :=
  rectUnr K * rectUnr K

/-- The unramified quadratic character is smooth. -/
theorem isSmoothChar_unramQuadChar : IsSmoothChar K (unramQuadChar K) :=
  isSmoothChar_mul isSmoothChar_rectUnr isSmoothChar_rectUnr

/-- A class $x$ of $\mathrm{Irr}(GL_2(K))$ is unramified dihedral if $x \otimes (\kappa_u \circ \det) \cong x$ for the unramified quadratic character $\kappa_u$. For a supercuspidal class this means that $x$ comes from the unramified quadratic extension of $K$. -/
def IsUnramDihedral (x : IrrSmooth (GL (Fin 2) K)) : Prop :=
  IrrSmooth.IsTwist x x (detChar K 2 (unramQuadChar K))
    (isOpen_ker_detChar K 2 _ isSmoothChar_unramQuadChar)

/-- A class $y$ of $\mathrm{WD}_2(W_K)$ is unramified imprimitive if $y \otimes \varphi \cong y$ for a character $\varphi$ of $W_K$ that corresponds to the unramified quadratic character $\kappa_u$ under the local Artin map. For an irreducible class this means that $y$ is induced from the unramified quadratic extension of $K$. -/
def IsUnramImprimitive (art : Kˣ ≃ₜ* WeilGroup.Ab K) (y : WDIso K 2) : Prop :=
  ∃ φ : WeilGroup K →* ℂˣ, CharCorrespond K art (unramQuadChar K) φ ∧ WDIso.IsTwist y y φ

/-- **A twist does not change the unramified dihedral property.** -/
theorem isUnramDihedral_iff_of_isTwist {x y : IrrSmooth (GL (Fin 2) K)}
    {θ : GL (Fin 2) K →* ℂˣ} (hθ : IsOpen (θ.ker : Set (GL (Fin 2) K)))
    (hxy : IrrSmooth.IsTwist y x θ hθ) : IsUnramDihedral x ↔ IsUnramDihedral y :=
  isTwist_self_iff_of_isTwist hθ _ hxy

variable (K) in
/-- The unramified dihedral supercuspidal classes that are not of level zero. -/
def posUnramDihedralClasses : Set (IrrSmooth (GL (Fin 2) K)) :=
  {x | x ∈ posDihedralClasses K ∧ IsUnramDihedral x}

variable (K) in
/-- The imprimitive irreducible classes that are not of level zero and are unramified imprimitive. -/
def posUnramImprimitiveParams (art : Kˣ ≃ₜ* WeilGroup.Ab K) : Set (WDIso K 2) :=
  {y | y ∈ posImprimitiveParams K ∧ IsUnramImprimitive art y}

variable (K) in
/-- The dihedral supercuspidal classes that are not of level zero and not unramified dihedral. -/
def posRamDihedralClasses : Set (IrrSmooth (GL (Fin 2) K)) :=
  {x | x ∈ posDihedralClasses K ∧ ¬IsUnramDihedral x}

variable (K) in
/-- The imprimitive irreducible classes that are not of level zero and not unramified imprimitive. -/
def posRamImprimitiveParams (art : Kˣ ≃ₜ* WeilGroup.Ab K) : Set (WDIso K 2) :=
  {y | y ∈ posImprimitiveParams K ∧ ¬IsUnramImprimitive art y}

end Split

end LocalGL2

open LocalGL2

/-- **The dihedral part of the dyadic case.** For each local field $K$ with $2 = 0$ in $k_K$ and each local Artin map, there is a bijection with `Langlands.LocalGL2.IsClassEquiv` from the dihedral supercuspidal classes that are not of level zero to the imprimitive irreducible classes that are not of level zero. -/
def LocalLanglandsGL2DyadicDihedral : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K],
    (2 : 𝓀[K]) = 0 → ∀ (art : Kˣ ≃ₜ* WeilGroup.Ab K), IsLocalArtinMap K art →
      ∃ e : posDihedralClasses K ≃ posImprimitiveParams K, IsClassEquiv K art _ _ e

/-- **The primitive part of the dyadic case.** For each local field $K$ with $2 = 0$ in $k_K$ and each local Artin map, there is a bijection with `Langlands.LocalGL2.IsClassEquiv` from the supercuspidal classes that are not of level zero and not dihedral to the irreducible classes that are not of level zero and not imprimitive. -/
def LocalLanglandsGL2DyadicPrimitive : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K],
    (2 : 𝓀[K]) = 0 → ∀ (art : Kˣ ≃ₜ* WeilGroup.Ab K), IsLocalArtinMap K art →
      ∃ e : primitiveClasses K ≃ primitiveParams K, IsClassEquiv K art _ _ e

/-- **The positive level part from the dihedral and the primitive parts.** The two bijections glue to a bijection between the classes that are not of level zero, by `Langlands.LocalGL2.isClassEquiv_glueEquiv` with the dihedral property. -/
theorem localLanglandsGL2DyadicPositiveLevel_of_dihedral_primitive
    (h₁ : LocalLanglandsGL2DyadicDihedral.{u}) (h₂ : LocalLanglandsGL2DyadicPrimitive.{u}) :
    LocalLanglandsGL2DyadicPositiveLevel.{u} := by
  intro K _ _ _ _ hp art hart
  obtain ⟨e₁, he₁⟩ := h₁ K hp art hart
  obtain ⟨e₂, he₂⟩ := h₂ K hp art hart
  exact ⟨glueEquiv (A := positiveLevelClasses K) (B := positiveLevelParams K) IsDihedral
      IsImprimitive e₁ e₂,
    isClassEquiv_glueEquiv art IsDihedral IsImprimitive
      (fun _ _ χ hχ hxy => isDihedral_iff_of_isTwist (isOpen_ker_detChar K 2 χ hχ) hxy)
      e₁ he₁ e₂ he₂⟩

/-- **The local Langlands correspondence for $GL_2$, modulo the dihedral and the primitive supercuspidals of positive level at $p = 2$.** -/
theorem localLanglandsGL2_of_dyadicDihedral_primitive (h₁ : LocalLanglandsGL2DyadicDihedral.{u})
    (h₂ : LocalLanglandsGL2DyadicPrimitive.{u}) : LocalLanglandsGL2.{u} :=
  localLanglandsGL2_of_dyadicPositiveLevel
    (localLanglandsGL2DyadicPositiveLevel_of_dihedral_primitive h₁ h₂)

/-- **The unramified dihedral part of the dyadic case.** For each local field $K$ with $2 = 0$ in $k_K$ and each local Artin map, there is a bijection with `Langlands.LocalGL2.IsClassEquiv` from the unramified dihedral supercuspidal classes that are not of level zero to the unramified imprimitive irreducible classes that are not of level zero. -/
def LocalLanglandsGL2DyadicUnramified : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K],
    (2 : 𝓀[K]) = 0 → ∀ (art : Kˣ ≃ₜ* WeilGroup.Ab K), IsLocalArtinMap K art →
      ∃ e : posUnramDihedralClasses K ≃ posUnramImprimitiveParams K art, IsClassEquiv K art _ _ e

/-- **The ramified dihedral part of the dyadic case.** For each local field $K$ with $2 = 0$ in $k_K$ and each local Artin map, there is a bijection with `Langlands.LocalGL2.IsClassEquiv` from the dihedral supercuspidal classes that are not of level zero and not unramified dihedral to the imprimitive irreducible classes that are not of level zero and not unramified imprimitive. -/
def LocalLanglandsGL2DyadicRamified : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K],
    (2 : 𝓀[K]) = 0 → ∀ (art : Kˣ ≃ₜ* WeilGroup.Ab K), IsLocalArtinMap K art →
      ∃ e : posRamDihedralClasses K ≃ posRamImprimitiveParams K art, IsClassEquiv K art _ _ e

/-- **The dihedral part from the unramified and the ramified parts.** The two bijections glue to a bijection between the dihedral classes, by `Langlands.LocalGL2.isClassEquiv_glueEquiv` with the unramified dihedral property. -/
theorem localLanglandsGL2DyadicDihedral_of_unramified_ramified
    (h₁ : LocalLanglandsGL2DyadicUnramified.{u}) (h₂ : LocalLanglandsGL2DyadicRamified.{u}) :
    LocalLanglandsGL2DyadicDihedral.{u} := by
  intro K _ _ _ _ hp art hart
  obtain ⟨e₁, he₁⟩ := h₁ K hp art hart
  obtain ⟨e₂, he₂⟩ := h₂ K hp art hart
  exact ⟨glueEquiv (A := posDihedralClasses K) (B := posImprimitiveParams K) IsUnramDihedral
      (IsUnramImprimitive art) e₁ e₂,
    isClassEquiv_glueEquiv art IsUnramDihedral (IsUnramImprimitive art)
      (fun _ _ χ hχ hxy => isUnramDihedral_iff_of_isTwist (isOpen_ker_detChar K 2 χ hχ) hxy)
      e₁ he₁ e₂ he₂⟩

/-- **The local Langlands correspondence for $GL_2$, modulo the unramified dihedral, the ramified dihedral and the primitive supercuspidals of positive level at $p = 2$.** -/
theorem localLanglandsGL2_of_dyadicUnramified_ramified_primitive
    (h₁ : LocalLanglandsGL2DyadicUnramified.{u}) (h₂ : LocalLanglandsGL2DyadicRamified.{u})
    (h₃ : LocalLanglandsGL2DyadicPrimitive.{u}) : LocalLanglandsGL2.{u} :=
  localLanglandsGL2_of_dyadicDihedral_primitive
    (localLanglandsGL2DyadicDihedral_of_unramified_ramified h₁ h₂) h₃

end Langlands
