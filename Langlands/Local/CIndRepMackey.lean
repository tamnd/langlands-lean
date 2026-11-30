/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.LevelZeroInjective
import Langlands.Local.LevelZeroNotDatum

/-!
# Intertwining from an isomorphism of induced representations

Let $J$ and $J'$ be open subgroups of $G$, with representations $\Lambda$ and $\Lambda'$. This file shows that an isomorphism between twists of $c\text{-}\mathrm{Ind}_J^G \Lambda$ and $c\text{-}\mathrm{Ind}_{J'}^G \Lambda'$ gives an element $y \in G$ and a nonzero linear map $T$ that intertwines $\Lambda$ with the conjugate of $\Lambda'$ by $y$ on $J \cap y^{-1} J' y$. This is the easy half of the Mackey formula (BH §11.4).

## Main results

* `Langlands.exists_intertwining_of_iso_cInd`: the case of a character $\Lambda'$.
* `Langlands.exists_intertwining_of_iso_cIndRep`: the case of a representation $\Lambda'$.

## Proof notes

Let $e$ be the isomorphism and $w_0 \neq 0$. The vector $e(\mathtt{cIndRepBasic}(w_0))$ is not zero, so its function is not zero at some $y \in G$. Put $T(w) = e(\mathtt{cIndRepBasic}(w))(y)$. For $x \in J$ we have $\pi(x) \, \mathtt{cIndRepBasic}(w) = \mathtt{cIndRepBasic}(\Lambda(x) w)$. As $e$ commutes with the actions, $T(\Lambda(x) w)$ is the value at $y x = (y x y^{-1}) y$ of the function of $e(\mathtt{cIndRepBasic}(w))$, up to the twists. When $y x y^{-1} \in J'$ this is $\Lambda'(y x y^{-1}) T(w)$.

## Still open

* Nothing in this file.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, §11.4.
-/

namespace Langlands

open SmoothRep

universe w

variable {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {J : Subgroup G} {W : Type w} [AddCommGroup W] [Module ℂ W] {Λ : Representation ℂ J W}

/-- The twist of $c\text{-}\mathrm{Ind}_J^G \Lambda$ by $\theta$ acts on `cIndRepBasic w`, for $x \in J$, as $\theta(x)$ times `cIndRepBasic (Λ x w)`. -/
theorem twist_ρ_cIndRepBasic (hJ : IsOpen (J : Set G)) (hΛ : IsOpen (Λ.ker : Set J))
    (θ : G →* ℂˣ) (hθ : IsOpen (θ.ker : Set G)) (x : J) (w : W) :
    ((cIndRep J Λ).twist θ hθ).ρ x (cIndRepBasic J Λ hJ hΛ w) =
      (θ x : ℂ) • (show ((cIndRep J Λ).twist θ hθ).V from cIndRepBasic J Λ hJ hΛ (Λ x w)) := by
  change (θ x : ℂ) • (cIndRep J Λ).ρ x _ = _
  rw [ρ_cIndRepBasic_of_mem]
  rfl

/-- For $W \neq 0$ some vector `cIndRepBasic w₀` is not zero. -/
theorem exists_ne_zero_cIndRepBasic [Nontrivial W] (hJ : IsOpen (J : Set G))
    (hΛ : IsOpen (Λ.ker : Set J)) : ∃ w₀ : W, cIndRepBasic J Λ hJ hΛ w₀ ≠ 0 := by
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  exact ⟨w₀, LocalGL2.cIndRepBasic_ne_zero hJ hΛ hw₀⟩

/-- **Intertwining from an isomorphism, for a character** (BH §11.4). An isomorphism from the twist of $c\text{-}\mathrm{Ind}_J^G \Lambda$ by $\theta$ to $c\text{-}\mathrm{Ind}_{J'}^G \Lambda'$, for a character $\Lambda'$, gives $y \in G$ and a nonzero linear form $T$ on $W$ with $\theta(x) T(\Lambda(x) w) = \Lambda'(y x y^{-1}) T(w)$ for $x \in J$ with $y x y^{-1} \in J'$. -/
theorem exists_intertwining_of_iso_cInd [Nontrivial W] (hJ : IsOpen (J : Set G))
    (hΛ : IsOpen (Λ.ker : Set J)) (θ : G →* ℂˣ) (hθ : IsOpen (θ.ker : Set G)) {J' : Subgroup G}
    (Λ' : J' →* ℂˣ) (e : ((cIndRep J Λ).twist θ hθ).Iso (cInd J' Λ')) :
    ∃ (y : G) (T : W →ₗ[ℂ] ℂ), T ≠ 0 ∧ ∀ (x : J) (hx : y * x * y⁻¹ ∈ J') (w : W),
      (θ x : ℂ) * T (Λ x w) = (Λ' ⟨_, hx⟩ : ℂ) * T w := by
  obtain ⟨e, he⟩ := e
  obtain ⟨w₀, hw₀⟩ := exists_ne_zero_cIndRepBasic hJ hΛ (Λ := Λ)
  have h0 : e (cIndRepBasic J Λ hJ hΛ w₀) ≠ 0 := by
    intro h
    exact hw₀ (e.injective (h.trans (map_zero e).symm))
  obtain ⟨y, hy⟩ : ∃ y, cInd.toFun (e (cIndRepBasic J Λ hJ hΛ w₀)) y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (cInd.ext fun x => (hc x).trans rfl)
  refine ⟨y, (cInd.toFunLin J' Λ' y).comp (e.toLinearMap.comp
    (cIndRepBasicLin J Λ hJ hΛ : W →ₗ[ℂ] ((cIndRep J Λ).twist θ hθ).V)),
    fun hT => hy (LinearMap.congr_fun hT w₀), fun x hx w => ?_⟩
  have h2 := he x (cIndRepBasic J Λ hJ hΛ w)
  rw [twist_ρ_cIndRepBasic hJ hΛ θ hθ x w, e.map_smul] at h2
  have h1 := congrArg (fun f => cInd.toFun f y) h2
  simp only [cInd.toFun_smul, cInd.toFun_ρ] at h1
  change (θ x : ℂ) * cInd.toFun (e (cIndRepBasic J Λ hJ hΛ (Λ x w))) y =
    (Λ' ⟨_, hx⟩ : ℂ) * cInd.toFun (e (cIndRepBasic J Λ hJ hΛ w)) y
  rw [h1, ← cInd.toFun_mul_left]
  congr 1
  change y * x = y * x * y⁻¹ * y
  group

/-- **Intertwining from an isomorphism, for a representation** (BH §11.4). An isomorphism from the twist of $c\text{-}\mathrm{Ind}_J^G \Lambda$ by $\theta$ to the twist of $c\text{-}\mathrm{Ind}_{J'}^G \Lambda'$ by $\theta'$ gives $y \in G$ and a nonzero linear map $T : W \to W'$ with $\theta(x) T(\Lambda(x) w) = \theta'(x) \Lambda'(y x y^{-1}) T(w)$ for $x \in J$ with $y x y^{-1} \in J'$. -/
theorem exists_intertwining_of_iso_cIndRep [Nontrivial W] (hJ : IsOpen (J : Set G))
    (hΛ : IsOpen (Λ.ker : Set J)) (θ : G →* ℂˣ) (hθ : IsOpen (θ.ker : Set G)) {J' : Subgroup G}
    {W' : Type w} [AddCommGroup W'] [Module ℂ W'] (Λ' : Representation ℂ J' W') (θ' : G →* ℂˣ)
    (hθ' : IsOpen (θ'.ker : Set G))
    (e : ((cIndRep J Λ).twist θ hθ).Iso ((cIndRep J' Λ').twist θ' hθ')) :
    ∃ (y : G) (T : W →ₗ[ℂ] W'), T ≠ 0 ∧ ∀ (x : J) (hx : y * x * y⁻¹ ∈ J') (w : W),
      (θ x : ℂ) • T (Λ x w) = (θ' x : ℂ) • Λ' ⟨_, hx⟩ (T w) := by
  obtain ⟨e, he⟩ := e
  obtain ⟨w₀, hw₀⟩ := exists_ne_zero_cIndRepBasic hJ hΛ (Λ := Λ)
  have h0 : e (cIndRepBasic J Λ hJ hΛ w₀) ≠ 0 := by
    intro h
    exact hw₀ (e.injective (h.trans (map_zero e).symm))
  obtain ⟨y, hy⟩ : ∃ y, cIndRep.toFun (show (cIndRep J' Λ').V from
      e (cIndRepBasic J Λ hJ hΛ w₀)) y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (cIndRep.ext fun x => (hc x).trans (cIndRep.toFun_zero x).symm)
  refine ⟨y, (cIndRep.eval J' Λ' y).comp (e.toLinearMap.comp
    (cIndRepBasicLin J Λ hJ hΛ : W →ₗ[ℂ] ((cIndRep J Λ).twist θ hθ).V)),
    fun hT => hy (LinearMap.congr_fun hT w₀), fun x hx w => ?_⟩
  have h2 := he x (cIndRepBasic J Λ hJ hΛ w)
  rw [twist_ρ_cIndRepBasic hJ hΛ θ hθ x w, e.map_smul] at h2
  have h1 := congrArg (fun f => cIndRep.toFun (show (cIndRep J' Λ').V from f) y) h2
  change cIndRep.toFun ((θ x : ℂ) • (show (cIndRep J' Λ').V from _)) y =
    cIndRep.toFun ((θ' x : ℂ) • (cIndRep J' Λ').ρ x _) y at h1
  rw [cIndRep.toFun_smul, cIndRep.toFun_smul] at h1
  change (θ x : ℂ) • cIndRep.toFun (show (cIndRep J' Λ').V from
    e (cIndRepBasic J Λ hJ hΛ (Λ x w))) y = (θ' x : ℂ) • cIndRep.toFun
      (show (cIndRep J' Λ').V from e (cIndRepBasic J Λ hJ hΛ w)) (y * x) at h1
  change (θ x : ℂ) • cIndRep.toFun (show (cIndRep J' Λ').V from
    e (cIndRepBasic J Λ hJ hΛ (Λ x w))) y = (θ' x : ℂ) • Λ' ⟨_, hx⟩
      (cIndRep.toFun (show (cIndRep J' Λ').V from e (cIndRepBasic J Λ hJ hΛ w)) y)
  rw [h1, ← cIndRep.toFun_mul_left]
  congr 2
  change y * x = y * x * y⁻¹ * y
  group

end Langlands
