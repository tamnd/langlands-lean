/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.CIndRep

/-!
# Twisting a compactly induced representation

Let $J$ be an open subgroup of a topological group $G$, $\Lambda$ a representation of $J$ and $\theta$ a character of $G$ with open kernel. The compact induction of $\Lambda \otimes \theta|_J$ is isomorphic to the twist of $c\text{-}\mathrm{Ind}_J^G \Lambda$ by $\theta$. The isomorphism sends $F$ to $x \mapsto \theta(x)^{-1} F(x)$.

## Main definitions

* `Langlands.twistRepr`: the twist $j \mapsto \theta(j) \Lambda(j)$ of a representation by a character.

## Main results

* `Langlands.SmoothRep.cIndRep_twistRepr_iso`: $c\text{-}\mathrm{Ind}_J^G (\Lambda \otimes \theta|_J) \cong (c\text{-}\mathrm{Ind}_J^G \Lambda) \otimes \theta$.
* `Langlands.SmoothRep.IsIrreducible.twist`, `Langlands.SmoothRep.IsAdmissible.twist` and `Langlands.SmoothRep.IsSupercuspidal.twist`: twisting by a character keeps each of the three properties.
* `Langlands.SmoothRep.twist_twist_iso`: $(\pi \otimes \theta) \otimes \theta' \cong \pi \otimes \theta\theta'$.
-/

namespace Langlands

universe w

open SmoothRep

section Twist

variable {H : Type*} [Group H] {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The twist $h \mapsto \theta(h) \Lambda(h)$ of a representation $\Lambda$ by a character $\theta$. -/
def twistRepr (Λ : Representation ℂ H W) (θ : H →* ℂˣ) : Representation ℂ H W where
  toFun h := (θ h : ℂ) • Λ h
  map_one' := by simp
  map_mul' a b := by rw [smul_mul_smul_comm, map_mul, map_mul, Units.val_mul]

/-- The value of the twist of a representation. -/
theorem twistRepr_apply (Λ : Representation ℂ H W) (θ : H →* ℂˣ) (h : H) (w : W) :
    twistRepr Λ θ h w = (θ h : ℂ) • Λ h w :=
  rfl

variable [TopologicalSpace H] [IsTopologicalGroup H]

/-- The product of two characters with open kernel has open kernel. -/
theorem isOpen_ker_mul {θ θ' : H →* ℂˣ} (hθ : IsOpen (θ.ker : Set H))
    (hθ' : IsOpen (θ'.ker : Set H)) : IsOpen ((θ * θ').ker : Set H) := by
  refine Subgroup.isOpen_mono (H₁ := θ.ker ⊓ θ'.ker) (fun x hx => ?_)
    (by rw [Subgroup.coe_inf]; exact hθ.inter hθ')
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hx
  rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.mem_ker.1 h1, MonoidHom.mem_ker.1 h2,
    mul_one]

/-- The twist of a representation with open kernel by a character with open kernel has open kernel. -/
theorem isOpen_ker_twistRepr {Λ : Representation ℂ H W} {θ : H →* ℂˣ}
    (hΛ : IsOpen (Λ.ker : Set H)) (hθ : IsOpen (θ.ker : Set H)) :
    IsOpen ((twistRepr Λ θ).ker : Set H) := by
  refine Subgroup.isOpen_mono (H₁ := Λ.ker ⊓ θ.ker) (fun x hx => ?_)
    (by rw [Subgroup.coe_inf]; exact hΛ.inter hθ)
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hx
  change (θ x : ℂ) • Λ x = 1
  rw [MonoidHom.mem_ker.1 h1, MonoidHom.mem_ker.1 h2, Units.val_one, one_smul]

end Twist

variable {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace SmoothRep

section SmoothTwist

variable (π : SmoothRep G) (θ : G →* ℂˣ) (hθ : IsOpen (θ.ker : Set G))

/-- The stable subspaces of $\pi \otimes \theta$ are the stable subspaces of $\pi$. -/
theorem isStableSubspace_twist_iff (W : Submodule ℂ π.V) :
    IsStableSubspace (π.twist θ hθ).ρ W ↔ IsStableSubspace π.ρ W := by
  refine ⟨fun h g w hw => ?_, fun h g w hw => ?_⟩
  · have h1 : (θ g : ℂ) • π.ρ g w ∈ W := h g hw
    have h2 := W.smul_mem (θ g : ℂ)⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ (θ g).ne_zero, one_smul] at h2
  · exact W.smul_mem (θ g : ℂ) (h g hw)

variable {π} in
/-- **The twist of an irreducible representation is irreducible.** -/
theorem IsIrreducible.twist (h : π.IsIrreducible) : (π.twist θ hθ).IsIrreducible :=
  ⟨h.1, fun W hW => h.2 W ((isStableSubspace_twist_iff π θ hθ W).1 hW)⟩

variable {π} in
/-- **The twist of an admissible representation is admissible.** A vector of $\pi \otimes \theta$ fixed by $U$ is a vector of $\pi$ fixed by $U \cap \ker \theta$. -/
theorem IsAdmissible.twist (h : π.IsAdmissible) : (π.twist θ hθ).IsAdmissible := by
  intro U hU
  have hle : fixedVectors (π.twist θ hθ).ρ U ≤ fixedVectors π.ρ (U ⊓ θ.ker) := by
    intro v hv g hg
    have h1 : (θ g : ℂ) • π.ρ g v = v := hv g (Subgroup.mem_inf.1 hg).1
    rwa [MonoidHom.mem_ker.1 (Subgroup.mem_inf.1 hg).2, Units.val_one, one_smul] at h1
  have := h (U ⊓ θ.ker) (by rw [Subgroup.coe_inf]; exact hU.inter hθ)
  exact Submodule.finiteDimensional_of_le (K := ℂ) (V := π.V) hle

/-- A smooth linear form of $\pi \otimes \theta$ is a smooth linear form of $\pi$. -/
theorem mem_smoothVectors_of_twist (l : Module.Dual ℂ π.V)
    (hl : l ∈ smoothVectors (π.twist θ hθ).ρ.dual) : l ∈ smoothVectors π.ρ.dual := by
  refine Subgroup.isOpen_mono (H₁ := vecStabilizer (π.twist θ hθ).ρ.dual l ⊓ θ.ker)
    (fun g hg => ?_) (by rw [Subgroup.coe_inf]; exact (show IsOpen _ from hl).inter hθ)
  obtain ⟨hg1, hg2⟩ := Subgroup.mem_inf.1 hg
  change (π.twist θ hθ).ρ.dual g l = l at hg1
  change π.ρ.dual g l = l
  refine LinearMap.ext fun w => ?_
  have h1 := LinearMap.congr_fun hg1 w
  have h2 : θ g⁻¹ = 1 := by rw [map_inv, MonoidHom.mem_ker.1 hg2, inv_one]
  change l ((θ g⁻¹ : ℂ) • π.ρ g⁻¹ w) = l w at h1
  rw [h2, Units.val_one, one_smul] at h1
  exact h1

variable {π} in
/-- **The twist of a supercuspidal representation is supercuspidal.** The coefficients of $\pi \otimes \theta$ are the coefficients of $\pi$ times $\theta$. -/
theorem IsSupercuspidal.twist {Z : Type*} [Group Z] {ι : Z →* G} (h : π.IsSupercuspidal ι) :
    (π.twist θ hθ).IsSupercuspidal ι := by
  intro v l
  obtain ⟨C, hC, hCs⟩ :=
    h v ⟨_, mem_smoothVectors_of_twist π θ hθ (show Module.Dual ℂ π.V from l.1) l.2⟩
  refine ⟨C, hC, fun g hg => hCs g fun h0 => hg ?_⟩
  change (show Module.Dual ℂ π.V from l.1) ((θ g : ℂ) • π.ρ g v) = 0
  rw [map_smul, show (show Module.Dual ℂ π.V from l.1) (π.ρ g v) = 0 from h0, smul_zero]

/-- **Twisting twice.** $(\pi \otimes \theta) \otimes \theta' \cong \pi \otimes \theta\theta'$. -/
theorem twist_twist_iso (θ' : G →* ℂˣ) (hθ' : IsOpen (θ'.ker : Set G))
    (hθθ' : IsOpen ((θ * θ').ker : Set G)) :
    ((π.twist θ hθ).twist θ' hθ').Iso (π.twist (θ * θ') hθθ') := by
  refine ⟨LinearEquiv.refl ℂ _, fun g v => ?_⟩
  change (θ' g : ℂ) • (θ g : ℂ) • π.ρ g v = ((θ * θ') g : ℂ) • π.ρ g v
  rw [smul_smul, MonoidHom.mul_apply, Units.val_mul, mul_comm]

/-- Equal characters give isomorphic twists. -/
theorem twist_congr_iso {θ' : G →* ℂˣ} (hθ' : IsOpen (θ'.ker : Set G)) (h : θ = θ') :
    (π.twist θ hθ).Iso (π.twist θ' hθ') := by
  subst h
  exact Iso.refl _

/-- The twist by the trivial character is isomorphic to $\pi$. -/
theorem twist_one_iso (h1 : IsOpen ((1 : G →* ℂˣ).ker : Set G)) : (π.twist 1 h1).Iso π := by
  refine ⟨LinearEquiv.refl ℂ _, fun g v => ?_⟩
  change ((1 : G →* ℂˣ) g : ℂ) • π.ρ g v = π.ρ g v
  rw [MonoidHom.one_apply, Units.val_one, one_smul]

end SmoothTwist

end SmoothRep

variable {J : Subgroup G} {W : Type w} [AddCommGroup W] [Module ℂ W] {Λ : Representation ℂ J W}

namespace SmoothRep

/-- The function $x \mapsto \theta(x)^{-1} F(x)$ of a vector $F$ of $c\text{-}\mathrm{Ind}_J^G (\Lambda \otimes \theta|_J)$ lies in $c\text{-}\mathrm{Ind}_J^G \Lambda$. -/
theorem untwist_mem (θ : G →* ℂˣ) (hθ : IsOpen (θ.ker : Set G))
    (F : (cIndRep J (twistRepr Λ (θ.comp J.subtype))).V) :
    (fun x => (θ x : ℂ)⁻¹ • cIndRep.toFun F x) ∈ cIndRepSpace J Λ := by
  obtain ⟨h1, ⟨U, hU, hFU⟩, S, hS⟩ := (show cIndRepSpace J _ from F).2
  refine ⟨fun j g => ?_, ⟨U ⊓ θ.ker, hU.inter hθ, fun g u hu => ?_⟩, S, fun g hg => hS g ?_⟩
  · change (θ (j * g) : ℂ)⁻¹ • F.1 (j * g) = Λ j ((θ g : ℂ)⁻¹ • F.1 g)
    rw [h1, twistRepr_apply, map_smul, smul_smul]
    congr 1
    rw [MonoidHom.comp_apply, Subgroup.coe_subtype, map_mul, Units.val_mul]
    field_simp [(θ (j : G)).ne_zero]
  · have hu' : θ u = 1 := (Subgroup.mem_inf.1 hu).2
    change (θ (g * u) : ℂ)⁻¹ • F.1 (g * u) = (θ g : ℂ)⁻¹ • F.1 g
    rw [hFU g u (Subgroup.mem_inf.1 hu).1, map_mul, hu', mul_one]
  · intro h
    apply hg
    change (θ g : ℂ)⁻¹ • cIndRep.toFun F g = 0
    rw [show cIndRep.toFun F g = 0 from h, smul_zero]

/-- The function $x \mapsto \theta(x) f(x)$ of a vector $f$ of $c\text{-}\mathrm{Ind}_J^G \Lambda$ lies in $c\text{-}\mathrm{Ind}_J^G (\Lambda \otimes \theta|_J)$. -/
theorem retwist_mem (θ : G →* ℂˣ) (hθ : IsOpen (θ.ker : Set G)) (f : (cIndRep J Λ).V) :
    (fun x => (θ x : ℂ) • cIndRep.toFun f x) ∈ cIndRepSpace J (twistRepr Λ (θ.comp J.subtype)) := by
  obtain ⟨h1, ⟨U, hU, hfU⟩, S, hS⟩ := (show cIndRepSpace J _ from f).2
  refine ⟨fun j g => ?_, ⟨U ⊓ θ.ker, hU.inter hθ, fun g u hu => ?_⟩, S, fun g hg => hS g ?_⟩
  · change (θ (j * g) : ℂ) • f.1 (j * g) = twistRepr Λ (θ.comp J.subtype) j ((θ g : ℂ) • f.1 g)
    rw [h1, twistRepr_apply, map_smul, smul_smul, MonoidHom.comp_apply, Subgroup.coe_subtype,
      map_mul, Units.val_mul]
  · have hu' : θ u = 1 := (Subgroup.mem_inf.1 hu).2
    change (θ (g * u) : ℂ) • f.1 (g * u) = (θ g : ℂ) • f.1 g
    rw [hfU g u (Subgroup.mem_inf.1 hu).1, map_mul, hu', mul_one]
  · intro h
    apply hg
    change (θ g : ℂ) • cIndRep.toFun f g = 0
    rw [show cIndRep.toFun f g = 0 from h, smul_zero]

/-- **Twisting a compactly induced representation.** For a character $\theta$ of $G$ with open kernel, $c\text{-}\mathrm{Ind}_J^G (\Lambda \otimes \theta|_J)$ is isomorphic to the twist of $c\text{-}\mathrm{Ind}_J^G \Lambda$ by $\theta$. -/
theorem cIndRep_twistRepr_iso (θ : G →* ℂˣ) (hθ : IsOpen (θ.ker : Set G)) :
    (cIndRep J (twistRepr Λ (θ.comp J.subtype))).Iso ((cIndRep J Λ).twist θ hθ) := by
  let e : (cIndRep J (twistRepr Λ (θ.comp J.subtype))).V ≃ₗ[ℂ] ((cIndRep J Λ).twist θ hθ).V :=
    { toFun := fun F => (⟨_, untwist_mem θ hθ F⟩ : cIndRepSpace J Λ)
      invFun := fun f => (⟨_, retwist_mem θ hθ f⟩ : cIndRepSpace J _)
      map_add' := fun F F' => Subtype.ext (funext fun x => smul_add _ _ _)
      map_smul' := fun c F => Subtype.ext (funext fun x => smul_comm _ c _)
      left_inv := fun F => Subtype.ext (funext fun x => by
        change (θ x : ℂ) • (θ x : ℂ)⁻¹ • F.1 x = F.1 x
        rw [smul_smul, mul_inv_cancel₀ (θ x).ne_zero, one_smul])
      right_inv := fun f => Subtype.ext (funext fun x => by
        change (θ x : ℂ)⁻¹ • (θ x : ℂ) • f.1 x = f.1 x
        rw [smul_smul, inv_mul_cancel₀ (θ x).ne_zero, one_smul]) }
  refine ⟨e, fun g F => Subtype.ext (funext fun x => ?_)⟩
  change (θ x : ℂ)⁻¹ • F.1 (x * g) = (θ g : ℂ) • ((θ (x * g) : ℂ)⁻¹ • F.1 (x * g))
  rw [smul_smul, map_mul, Units.val_mul, mul_inv, mul_left_comm, mul_inv_cancel₀ (θ g).ne_zero,
    mul_one]

variable {W' : Type w} [AddCommGroup W'] [Module ℂ W'] {Λ' : Representation ℂ J W'}

/-- The composition $e \circ f$ of a vector $f$ of $c\text{-}\mathrm{Ind}_J^G \Lambda$ with a $J$-map $e : \Lambda \to \Lambda'$ lies in $c\text{-}\mathrm{Ind}_J^G \Lambda'$. -/
theorem comp_mem_cIndRepSpace (e : W →ₗ[ℂ] W') (he : ∀ (j : J) w, e (Λ j w) = Λ' j (e w))
    (f : (cIndRep J Λ).V) : (fun x => e (cIndRep.toFun f x)) ∈ cIndRepSpace J Λ' := by
  obtain ⟨h1, ⟨U, hU, hfU⟩, S, hS⟩ := (show cIndRepSpace J _ from f).2
  refine ⟨fun j g => ?_, ⟨U, hU, fun g u hu => ?_⟩, S, fun g hg => hS g ?_⟩
  · change e (f.1 (j * g)) = Λ' j (e (f.1 g))
    rw [h1, he]
  · change e (f.1 (g * u)) = e (f.1 g)
    rw [hfU g u hu]
  · intro h
    apply hg
    change e (cIndRep.toFun f g) = 0
    rw [show cIndRep.toFun f g = 0 from h, map_zero]

/-- **Compact induction is a functor.** An isomorphism $\Lambda \cong \Lambda'$ of representations of $J$ gives an isomorphism $c\text{-}\mathrm{Ind}_J^G \Lambda \cong c\text{-}\mathrm{Ind}_J^G \Lambda'$. -/
theorem cIndRep_iso_of_equiv (e : W ≃ₗ[ℂ] W') (he : ∀ (j : J) w, e (Λ j w) = Λ' j (e w)) :
    (cIndRep J Λ).Iso (cIndRep J Λ') := by
  have he' : ∀ (j : J) w, e.symm (Λ' j w) = Λ j (e.symm w) := fun j w => e.injective (by
    rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
  let E : (cIndRep J Λ).V ≃ₗ[ℂ] (cIndRep J Λ').V :=
    { toFun := fun f => (⟨_, comp_mem_cIndRepSpace e.toLinearMap he f⟩ : cIndRepSpace J Λ')
      invFun := fun f => (⟨_, comp_mem_cIndRepSpace e.symm.toLinearMap he' f⟩ : cIndRepSpace J Λ)
      map_add' := fun f f' => Subtype.ext (funext fun x => map_add e _ _)
      map_smul' := fun c f => Subtype.ext (funext fun x => map_smul e c _)
      left_inv := fun f => Subtype.ext (funext fun x => e.symm_apply_apply _)
      right_inv := fun f => Subtype.ext (funext fun x => e.apply_symm_apply _) }
  exact ⟨E, fun g f => rfl⟩

end SmoothRep

end Langlands
