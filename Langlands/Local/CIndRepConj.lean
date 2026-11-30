/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.CIndRep

/-!
# Compact induction of a conjugate representation

Let $J$ be a subgroup of $G$, $\Lambda$ a representation of $J$ on $W$ and $g \in G$. Let $J' = g J g^{-1}$ and let $\Lambda'$ be a representation of $J'$ on $W'$ with $\Lambda'(x) \circ e = e \circ \Lambda(g^{-1} x g)$ for a linear isomorphism $e : W \cong W'$. Then $c\text{-}\mathrm{Ind}_J^G \Lambda \cong c\text{-}\mathrm{Ind}_{J'}^G \Lambda'$, by $f \mapsto (x \mapsto e(f(g^{-1} x)))$. This is the version for representations of `Langlands.LocalGL2.cInd_conj_iso`.

## Main definitions

* `Langlands.SmoothRep.cIndRepConjMap`: the map $f \mapsto (x \mapsto e(f(g^{-1} x)))$.

## Main results

* `Langlands.SmoothRep.cIndRep_conj_iso`: the isomorphism.
* `Langlands.SmoothRep.cIndRep_congr_iso`: compact induction from equal subgroups.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, §11.
-/

namespace Langlands

universe w

namespace SmoothRep

variable {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {J J' : Subgroup G} {W W' : Type w} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
  [Module ℂ W'] {Λ : Representation ℂ J W} {Λ' : Representation ℂ J' W'}

/-- The map $f \mapsto (x \mapsto e(f(g^{-1} x)))$ from $c\text{-}\mathrm{Ind}_J^G \Lambda$ to $c\text{-}\mathrm{Ind}_{J'}^G \Lambda'$, when $J' = g J g^{-1}$ and $\Lambda'(x) \circ e = e \circ \Lambda(g^{-1} x g)$. -/
noncomputable def cIndRepConjMap (g : G) (hJ : ∀ x, x ∈ J' ↔ g⁻¹ * x * g ∈ J)
    (e : W →ₗ[ℂ] W') (hΛ : ∀ (x : J') w, Λ' x (e w) = e (Λ ⟨g⁻¹ * x * g, (hJ x).1 x.2⟩ w)) :
    (cIndRep J Λ).V →ₗ[ℂ] (cIndRep J' Λ').V where
  toFun f := ⟨fun x => e (cIndRep.toFun f (g⁻¹ * x)), by
    classical
    obtain ⟨h1, ⟨U, hU, hfU⟩, S, hS⟩ := (show cIndRepSpace J Λ from f).2
    refine ⟨fun j x => ?_, ⟨U, hU, fun x u hu => ?_⟩, S.image (g * ·), fun x hx => ?_⟩
    · have e' : g⁻¹ * (j * x) = (⟨g⁻¹ * j * g, (hJ j).1 j.2⟩ : J) * (g⁻¹ * x) := by
        simp [mul_assoc]
      change e ((show cIndRepSpace J Λ from f).1 (g⁻¹ * (j * x))) =
        Λ' j (e ((show cIndRepSpace J Λ from f).1 (g⁻¹ * x)))
      rw [e', h1, hΛ]
    · change e ((show cIndRepSpace J Λ from f).1 (g⁻¹ * (x * u))) =
        e ((show cIndRepSpace J Λ from f).1 (g⁻¹ * x))
      rw [← mul_assoc, hfU _ u hu]
    · have hx' : (show cIndRepSpace J Λ from f).1 (g⁻¹ * x) ≠ 0 := fun h0 => hx (by
        change e ((show cIndRepSpace J Λ from f).1 (g⁻¹ * x)) = 0
        rw [h0, map_zero])
      obtain ⟨s, hs, hsJ⟩ := hS (g⁻¹ * x) hx'
      refine ⟨g * s, Finset.mem_image_of_mem _ hs, ?_⟩
      have e' : g⁻¹ * x * s⁻¹ = g⁻¹ * (x * (g * s)⁻¹) * g := by group
      exact (hJ _).2 (e' ▸ hsJ)⟩
  map_add' f f' := Subtype.ext (funext fun x => by
    change e (cIndRep.toFun (f + f') (g⁻¹ * x)) =
      e (cIndRep.toFun f (g⁻¹ * x)) + e (cIndRep.toFun f' (g⁻¹ * x))
    rw [cIndRep.toFun_add, map_add])
  map_smul' c f := Subtype.ext (funext fun x => by
    change e (cIndRep.toFun (c • f) (g⁻¹ * x)) = c • e (cIndRep.toFun f (g⁻¹ * x))
    rw [cIndRep.toFun_smul, map_smul])

/-- The value of `cIndRepConjMap` at $x$ is $e(f(g^{-1} x))$. -/
theorem cIndRep.toFun_cIndRepConjMap (g : G) (hJ : ∀ x, x ∈ J' ↔ g⁻¹ * x * g ∈ J)
    (e : W →ₗ[ℂ] W') (hΛ : ∀ (x : J') w, Λ' x (e w) = e (Λ ⟨g⁻¹ * x * g, (hJ x).1 x.2⟩ w))
    (f : (cIndRep J Λ).V) (x : G) :
    cIndRep.toFun (cIndRepConjMap g hJ e hΛ f) x = e (cIndRep.toFun f (g⁻¹ * x)) :=
  rfl

/-- **Compact induction of a conjugate representation.** Let $J' = g J g^{-1}$ and let $e : W \cong W'$ with $\Lambda'(x) \circ e = e \circ \Lambda(g^{-1} x g)$ for $x \in J'$. Then $c\text{-}\mathrm{Ind}_J^G \Lambda \cong c\text{-}\mathrm{Ind}_{J'}^G \Lambda'$. -/
theorem cIndRep_conj_iso (g : G) (hJ : ∀ x, x ∈ J' ↔ g⁻¹ * x * g ∈ J) (e : W ≃ₗ[ℂ] W')
    (hΛ : ∀ (x : J') w, Λ' x (e w) = e (Λ ⟨g⁻¹ * x * g, (hJ x).1 x.2⟩ w)) :
    (cIndRep J Λ).Iso (cIndRep J' Λ') := by
  have hJ' : ∀ y, y ∈ J ↔ g⁻¹⁻¹ * y * g⁻¹ ∈ J' := fun y => by
    rw [hJ, inv_inv]
    simp [mul_assoc]
  have hΛ' : ∀ (y : J) w, Λ y (e.symm w) =
      e.symm (Λ' ⟨g⁻¹⁻¹ * y * g⁻¹, (hJ' y).1 y.2⟩ w) := fun y w => by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    conv_rhs => rw [← e.apply_symm_apply w]
    rw [hΛ]
    congr 2
    exact congrArg Λ (Subtype.ext (by simp [mul_assoc]))
  refine ⟨{ cIndRepConjMap g hJ e.toLinearMap hΛ with
    invFun := cIndRepConjMap g⁻¹ hJ' e.symm.toLinearMap hΛ'
    left_inv := fun f => cIndRep.ext fun x => ?_
    right_inv := fun f => cIndRep.ext fun x => ?_ }, fun h f => cIndRep.ext fun x => ?_⟩
  · change cIndRep.toFun (cIndRepConjMap g⁻¹ hJ' e.symm.toLinearMap hΛ'
      (cIndRepConjMap g hJ e.toLinearMap hΛ f)) x = cIndRep.toFun f x
    rw [cIndRep.toFun_cIndRepConjMap, cIndRep.toFun_cIndRepConjMap, inv_inv, inv_mul_cancel_left]
    exact e.symm_apply_apply _
  · change cIndRep.toFun (cIndRepConjMap g hJ e.toLinearMap hΛ
      (cIndRepConjMap g⁻¹ hJ' e.symm.toLinearMap hΛ' f)) x = cIndRep.toFun f x
    rw [cIndRep.toFun_cIndRepConjMap, cIndRep.toFun_cIndRepConjMap, inv_inv, mul_inv_cancel_left]
    exact e.apply_symm_apply _
  · change cIndRep.toFun (cIndRepConjMap g hJ e.toLinearMap hΛ ((cIndRep J Λ).ρ h f)) x =
      cIndRep.toFun ((cIndRep J' Λ').ρ h (cIndRepConjMap g hJ e.toLinearMap hΛ f)) x
    rw [cIndRep.toFun_cIndRepConjMap, cIndRep.toFun_ρ, cIndRep.toFun_ρ,
      cIndRep.toFun_cIndRepConjMap, mul_assoc]

/-- **Compact induction from equal subgroups.** If $J = J'$ as sets and $e : W \cong W'$ intertwines $\Lambda$ and $\Lambda'$, then $c\text{-}\mathrm{Ind}_J^G \Lambda \cong c\text{-}\mathrm{Ind}_{J'}^G \Lambda'$. -/
theorem cIndRep_congr_iso (hJ : ∀ x, x ∈ J' ↔ x ∈ J) (e : W ≃ₗ[ℂ] W')
    (hΛ : ∀ (x : J') w, Λ' x (e w) = e (Λ ⟨x, (hJ x).1 x.2⟩ w)) :
    (cIndRep J Λ).Iso (cIndRep J' Λ') :=
  cIndRep_conj_iso 1 (fun x => by simp [hJ]) e fun x w => by
    rw [hΛ]
    congr 2
    exact congrArg Λ (Subtype.ext (by simp))

end SmoothRep

end Langlands
