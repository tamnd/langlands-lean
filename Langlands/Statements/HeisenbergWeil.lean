/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RepresentationTheory.Irreducible

/-!
# The Heisenberg-Weil representation over a finite field

This file pins the statement `Langlands.HeisenbergWeilFinite`. It is step 2 of Target T (spec 04.12): the finite group core of the construction of supercuspidal types of Fintzen and Kaletha. Their construction feeds a representation of a finite symplectic group, the Weil representation, into the construction of the type. This file states the existence and the uniqueness of that representation over a finite field $\mathbb{F}_q$ with $q$ odd.

## Main definitions

* `Langlands.HeisenbergWeil.Heis`: the Heisenberg group $W \times F$ of a bilinear form $B$ on $W$, with the product $(w, a)(w', a') = (w + w', a + a' + B(w, w'))$.
* `Langlands.HeisenbergWeil.Sp`: the isometry group of $B$, the symplectic group when $B$ is alternating and nondegenerate.
* `Langlands.HeisenbergWeil.spAct`: the action of `Sp B` on `Heis B` by $g \cdot (w, a) = (g w, a)$.
* `Langlands.HeisenbergWeil.IsHeisenbergRep`: a representation of `Heis B` that is irreducible and on which the center $\{0\} \times F$ acts by a character $\psi$.
* `Langlands.HeisenbergWeilFinite`: for each finite field $F$ of odd characteristic, each nondegenerate alternating form $B$ on a finite dimensional space $W$ and each nontrivial character $\psi$ of $F$:
  1. (Stone-von Neumann) there is a Heisenberg representation $\rho$ with central character $\psi$, of dimension $q^n$ where $\dim W = 2n$, and any two are isomorphic;
  2. (Weil) there is a representation $\omega$ of `Sp B` on the same space with $\omega(g) \rho(h) \omega(g)^{-1} = \rho(g \cdot h)$.

## Implementation notes

* The usual product on the Heisenberg group is $(w, a)(w', a') = (w + w', a + a' + \tfrac12 \langle w, w' \rangle)$. This is the product of `Heis B` for $B = \tfrac12 \langle \cdot, \cdot \rangle$, which is again nondegenerate and alternating. So the statement covers the usual form. The product of `Heis B` needs no division, so `Heis B` is a group for every bilinear form $B$.
* The pair $(\rho, \omega)$ is a representation of the semidirect product $\mathrm{Sp}(W) \ltimes H(W)$, the Heisenberg-Weil representation. The statement gives it as two representations on one space with the compatibility, to avoid a semidirect product of a subgroup.
* The statement asks for $\dim V^2 = |W|$, which is $\dim V = q^n$.
* The symplectic group is the group of $F$-linear automorphisms of $W$ that preserve $B$, not the matrix group `Matrix.symplecticGroup` of Mathlib. The two agree after a choice of a symplectic basis.

## Still open

* Over a $p$-adic field the Weil representation is a representation of a double cover of the symplectic group. Over a finite field with $q$ odd the cover splits, and the statement asks for a representation of $\mathrm{Sp}(W)$ itself.
* The Fourier model of Fintzen and Kaletha on an extension of $\mathrm{Sp}(W)$ by the Witt group, and the quadratic twisting character of Fintzen, Kaletha and Spice, are not in the statement. They need the twisted Levi subgroups of a tame group, which the library does not have.
* The uniqueness of $\omega$: it is unique up to a character of $\mathrm{Sp}(W)$, and unique when $\mathrm{Sp}(W)$ is perfect. This is not in the statement.

## References

* P. Gérardin, Weil representations associated to finite fields, J. Algebra 46 (1977).
* J. Fintzen, T. Kaletha, Supercuspidal representations and types via double covers and the Fourier-Weil representation, arXiv:2611.31396 (2026).
* J. Fintzen, T. Kaletha, L. Spice, A twisted Yu construction, Harish-Chandra characters, and endoscopy, Duke Math. J. 172 (2023).
-/

namespace Langlands

namespace HeisenbergWeil

universe u v

variable {F : Type u} {W : Type v} [Field F] [AddCommGroup W] [Module F W]

/-- The Heisenberg group of a bilinear form $B$ on $W$: the set $W \times F$ with the product $(w, a)(w', a') = (w + w', a + a' + B(w, w'))$. -/
@[ext]
structure Heis (B : LinearMap.BilinForm F W) where
  /-- The component in $W$. -/
  w : W
  /-- The central component in $F$. -/
  z : F

variable {B : LinearMap.BilinForm F W}

/-- The group structure of `Heis B`. The inverse of $(w, a)$ is $(-w, -a + B(w, w))$. -/
instance : Group (Heis B) where
  mul x y := ⟨x.w + y.w, x.z + y.z + B x.w y.w⟩
  one := ⟨0, 0⟩
  inv x := ⟨-x.w, -x.z + B x.w x.w⟩
  mul_assoc x y z := by
    ext
    · exact add_assoc _ _ _
    · change x.z + y.z + B x.w y.w + z.z + B (x.w + y.w) z.w =
        x.z + (y.z + z.z + B y.w z.w) + B x.w (y.w + z.w)
      simp only [map_add, LinearMap.add_apply]
      ring
  one_mul x := by
    ext
    · exact zero_add _
    · change 0 + x.z + B 0 x.w = x.z
      simp
  mul_one x := by
    ext
    · exact add_zero _
    · change x.z + 0 + B x.w 0 = x.z
      simp
  inv_mul_cancel x := by
    ext
    · exact neg_add_cancel _
    · change -x.z + B x.w x.w + x.z + B (-x.w) x.w = 0
      simp only [map_neg, LinearMap.neg_apply]
      ring

/-- The product of `Heis B` in coordinates. -/
theorem mul_def (x y : Heis B) : x * y = ⟨x.w + y.w, x.z + y.z + B x.w y.w⟩ := rfl

/-- The element $(0, a)$ of the center of `Heis B`. -/
def center (a : F) : Heis B := ⟨0, a⟩

variable (B) in
/-- The isometry group of $B$: the $F$-linear automorphisms $g$ of $W$ with $B(g x, g y) = B(x, y)$. When $B$ is alternating and nondegenerate this is the symplectic group $\mathrm{Sp}(W)$. -/
def Sp : Subgroup (W ≃ₗ[F] W) where
  carrier := {g | ∀ x y, B (g x) (g y) = B x y}
  one_mem' _ _ := rfl
  mul_mem' {g h} hg hh x y := by
    change B (g (h x)) (g (h y)) = B x y
    rw [hg, hh]
  inv_mem' {g} hg x y := by
    rw [← hg (g⁻¹ x) (g⁻¹ y)]
    simp

/-- The action of `Sp B` on `Heis B`: $g \cdot (w, a) = (g w, a)$. It is a group automorphism because $g$ preserves $B$. -/
def spAct (g : Sp B) : Heis B →* Heis B where
  toFun x := ⟨(g : W ≃ₗ[F] W) x.w, x.z⟩
  map_one' := by
    ext
    · exact map_zero _
    · rfl
  map_mul' x y := by
    ext
    · exact map_add _ _ _
    · change x.z + y.z + B x.w y.w = x.z + y.z + B ((g : W ≃ₗ[F] W) x.w) ((g : W ≃ₗ[F] W) y.w)
      rw [g.2]

/-- A Heisenberg representation with central character $\psi$: an irreducible representation of `Heis B` on which $(0, a)$ acts by the scalar $\psi(a)$. -/
def IsHeisenbergRep {V : Type*} [AddCommGroup V] [Module ℂ V] (ψ : AddChar F ℂ)
    (ρ : Representation ℂ (Heis B) V) : Prop :=
  ρ.IsIrreducible ∧ ∀ a : F, ρ (center a) = ψ a • (1 : Module.End ℂ V)

end HeisenbergWeil

open HeisenbergWeil

universe u

/-- **The Heisenberg-Weil representation over a finite field** (Target T step 2, spec 04.12). Let $F$ be a finite field of odd characteristic, $B$ a nondegenerate alternating form on a finite dimensional $F$-space $W$, and $\psi$ a nontrivial character of $F$. Then:
1. there is a Heisenberg representation $\rho$ of `Heis B` with central character $\psi$ on a space $V$ with $(\dim V)^2 = |W|$;
2. there is a representation $\omega$ of `Sp B` on $V$ with $\omega(g) \rho(h) = \rho(g \cdot h) \omega(g)$;
3. each Heisenberg representation with central character $\psi$ is isomorphic to $\rho$.

This is the theorem of Stone-von Neumann and Weil over $\mathbb{F}_q$ [Gérardin 1977, 1 and 2]. -/
def HeisenbergWeilFinite : Prop :=
  ∀ (F : Type u) [Field F] [Finite F], ringChar F ≠ 2 →
  ∀ (W : Type u) [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (B : LinearMap.BilinForm F W), B.IsAlt → B.Nondegenerate →
  ∀ ψ : AddChar F ℂ, ψ ≠ 1 →
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : Representation ℂ (Heis B) V) (ω : Representation ℂ (Sp B) V),
      IsHeisenbergRep ψ ρ ∧
      Module.finrank ℂ V ^ 2 = Nat.card W ∧
      (∀ (g : Sp B) (h : Heis B), ω g * ρ h = ρ (spAct g h) * ω g) ∧
      ∀ (V' : Type u) [AddCommGroup V'] [Module ℂ V'] (ρ' : Representation ℂ (Heis B) V'),
        IsHeisenbergRep ψ ρ' →
        ∃ e : V ≃ₗ[ℂ] V', ∀ (h : Heis B) (v : V), e (ρ h v) = ρ' h (e v)

end Langlands
