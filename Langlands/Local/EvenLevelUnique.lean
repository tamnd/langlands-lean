/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.EvenLevelTypes
import Langlands.Local.CyclicExtensionUnique

/-!
# Uniqueness of the even level types up to twist

Let $\alpha$ be a minimal element of even level $n = 2m \ge 2$. This file shows that the representations of $J_\alpha$ built in `Langlands.LocalGL2.exists_evenType` are unique up to a twist. Let $\Lambda$ and $\Lambda'$ be finite-dimensional irreducible representations of $J_\alpha$ that are $\theta$-scalar on $H^1$ and $\xi$-scalar on $F^\times$, with $\Lambda|_{J^1}$ irreducible. Then $\Lambda' \cong \varphi \otimes \Lambda$ for a character $\varphi$ of $J_\alpha$ that is trivial on $F^\times J^1$ (BH 15.6 and 19.3).

## Main results

* `Langlands.LocalGL2.evenType_iso_twist`: the uniqueness up to twist.

## Proof notes

The Heisenberg representation $\eta$ of $J^1$ receives nonzero $J^1$-maps from $\Lambda'|_{J^1}$ and from $\Lambda|_{J^1}$ (`Langlands.Heisenberg.IsHeisenbergDatum.exists_intertwiningMap_ne_zero`). The second one is bijective, since both sides are irreducible. Composing gives a nonzero $J^1$-map $\Lambda' \to \Lambda$, which also commutes with $F^\times$. As $J_\alpha / F^\times J^1$ is cyclic, `Langlands.CyclicExt.exists_iso_twist` gives the twist.

## Still open

* The choice of the twist that matches the character $\xi$ of $E^\times$ (BH 19.3).

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, 15.6 and 19.3.
-/

namespace Langlands.LocalGL2

universe u v

open LocalGL1 ValuativeRel Matrix Heisenberg

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]
variable {A : ChainOrder} {v : Module.Basis (Fin 2) F E}
variable {hv : IsAdapted A v} {ψ : AddChar F ℂ} {hψ : IsConductor ψ (-1)} {n : ℕ} {α : E}
  {hαA : Algebra.leftMulMatrix v α ∈ radPow F A (-n)} {ξ : Eˣ →* ℂˣ} {hξ : IsCompatible ψ n α ξ}
  [Algebra.IsQuadraticExtension F E]

/-- **Even level types are unique up to twist** (BH 15.6 and 19.3). Let $\alpha$ be minimal of even level $n \ge 2$. Let $\Lambda$ and $\Lambda'$ be finite-dimensional irreducible representations of $J_\alpha$, both $\theta$-scalar on $H^1$ and $\xi$-scalar on $F^\times$, with $\Lambda|_{J^1}$ irreducible. Then $\Lambda' \cong \varphi \otimes \Lambda$ for a character $\varphi$ of $J_\alpha$ that is trivial on $F^\times J^1$. -/
theorem evenType_iso_twist (hα : IsMinimalElt F n α) (hn : 2 * (n / 2) = n) (hm : 1 ≤ n / 2)
    {V V' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V']
    [Module ℂ V'] [FiniteDimensional ℂ V']
    {Λ : Representation ℂ (jGroup v hv (n / 2)) V} {Λ' : Representation ℂ (jGroup v hv (n / 2)) V'}
    [Λ.IsIrreducible] [Λ'.IsIrreducible]
    (h1 : Representation.IsIrreducible
      (Λ.comp ((jOne hv (n / 2)).subgroupOf (jGroup v hv (n / 2))).subtype))
    (hθ : ∀ (g : jGroup v hv (n / 2)) (hg : (g : GL (Fin 2) F) ∈ jGroup v hv (n / 2 + 1)),
      (g : GL (Fin 2) F) ∈ unitsFilt F A 1 →
        Λ g = (typeChar hv ψ hψ n α hαA ξ hξ ⟨g, hg⟩ : ℂ) • 1)
    (hθ' : ∀ (g : jGroup v hv (n / 2)) (hg : (g : GL (Fin 2) F) ∈ jGroup v hv (n / 2 + 1)),
      (g : GL (Fin 2) F) ∈ unitsFilt F A 1 →
        Λ' g = (typeChar hv ψ hψ n α hαA ξ hξ ⟨g, hg⟩ : ℂ) • 1)
    (hz : ∀ c : Fˣ, Λ ⟨Langlands.scalarGL F 2 c, scalarGL_mem_jGroup hv _ c⟩ =
      (ξ (Units.map (algebraMap F E).toMonoidHom c) : ℂ) • 1)
    (hz' : ∀ c : Fˣ, Λ' ⟨Langlands.scalarGL F 2 c, scalarGL_mem_jGroup hv _ c⟩ =
      (ξ (Units.map (algebraMap F E).toMonoidHom c) : ℂ) • 1) :
    ∃ (φ : jGroup v hv (n / 2) →* ℂˣ) (T : V' ≃ₗ[ℂ] V),
      (∀ g ∈ (fJOne hv (n / 2)).subgroupOf (jGroup v hv (n / 2)), φ g = 1) ∧
      ∀ g w, T (Λ' g w) = (φ g : ℂ) • Λ g (T w) := by
  obtain ⟨C, χ, hBC, h, hχ⟩ := exists_isHeisenbergDatum_jOne hv ψ hψ hαA ξ hξ hα hn hm
  have hBn := normal_hOne hv hα (n / 2)
  have hBf := finiteIndex_hOne hv (n / 2)
  have hfd := h.finiteDimensional_indSpace
  have hηirr := h.isIrreducible_indRep
  let H : Subgroup (jGroup v hv (n / 2)) := (jOne hv (n / 2)).subgroupOf (jGroup v hv (n / 2))
  let e : H ≃* jOne hv (n / 2) := Subgroup.subgroupOfEquivOfLe inf_le_left
  let f : jOne hv (n / 2) →* jGroup v hv (n / 2) := H.subtype.comp e.symm.toMonoidHom
  have hf : ∀ (k : jGroup v hv (n / 2)) (hk : k ∈ H), f (e ⟨k, hk⟩) = k := fun k hk => by simp [f]
  let ρ := Λ.comp f
  let ρ' := Λ'.comp f
  have hρ : ∀ (b : jOne hv (n / 2)) (hb : b ∈ (hOne hv (n / 2)).subgroupOf (jOne hv (n / 2))),
      ρ b = (χ ⟨b, h.le hb⟩ : ℂ) • LinearMap.id := fun b hb => by
    rw [hχ b hb]
    exact hθ (f b) hb.1 hb.2
  have hρ' : ∀ (b : jOne hv (n / 2)) (hb : b ∈ (hOne hv (n / 2)).subgroupOf (jOne hv (n / 2))),
      ρ' b = (χ ⟨b, h.le hb⟩ : ℂ) • LinearMap.id := fun b hb => by
    rw [hχ b hb]
    exact hθ' (f b) hb.1 hb.2
  have hρirr : Representation.IsIrreducible ρ := by
    have hc : ρ.comp e.toMonoidHom = Λ.comp H.subtype := by
      ext k : 1
      simp [ρ, f]
    have : Representation.IsIrreducible (ρ.comp e.toMonoidHom) := by
      rw [hc]
      exact h1
    exact CyclicExt.isIrreducible_of_restrict ρ e.toMonoidHom
  have hV : Nontrivial V := by
    by_contra hc
    rw [not_nontrivial_iff_subsingleton] at hc
    exact (bot_ne_top : (⊥ : Subrepresentation Λ) ≠ ⊤)
      (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  have hV' : Nontrivial V' := by
    by_contra hc
    rw [not_nontrivial_iff_subsingleton] at hc
    exact (bot_ne_top : (⊥ : Subrepresentation Λ') ≠ ⊤)
      (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  obtain ⟨S, hS⟩ := h.exists_intertwiningMap_ne_zero ρ hρ
  obtain ⟨R, hR⟩ := h.exists_intertwiningMap_ne_zero ρ' hρ'
  have hSa : ∀ a w, S.toLinearMap (ρ a w) = indRep χ a (S.toLinearMap w) := fun a w =>
    LinearMap.congr_fun (S.isIntertwining' a) w
  have hRa : ∀ a w, R.toLinearMap (ρ' a w) = indRep χ a (R.toLinearMap w) := fun a w =>
    LinearMap.congr_fun (R.isIntertwining' a) w
  have hker : LinearMap.ker S.toLinearMap = ⊥ := by
    refine (CyclicExt.eq_bot_or_eq_top ρ _ fun a w hw => ?_).resolve_right fun h0 => hS ?_
    · rw [LinearMap.mem_ker] at hw ⊢
      rw [hSa, hw, map_zero]
    · exact LinearMap.ext fun w => LinearMap.mem_ker.1 (h0 ▸ Submodule.mem_top)
  have hran : LinearMap.range S.toLinearMap = ⊤ := by
    refine (CyclicExt.eq_bot_or_eq_top (indRep χ) _ fun a w hw => ?_).resolve_left
      fun h0 => hS ?_
    · obtain ⟨u, rfl⟩ := hw
      exact ⟨ρ a u, hSa a u⟩
    · exact LinearMap.range_eq_bot.1 h0
  let Se := LinearEquiv.ofBijective S.toLinearMap
    ⟨LinearMap.ker_eq_bot.1 hker, LinearMap.range_eq_top.1 hran⟩
  have hSe : ∀ a w, Se.symm (indRep χ a w) = ρ a (Se.symm w) := fun a w => by
    apply Se.injective
    rw [LinearEquiv.apply_symm_apply]
    change _ = S.toLinearMap _
    rw [hSa]
    change _ = indRep χ a (Se (Se.symm w))
    rw [LinearEquiv.apply_symm_apply]
  let T₀ : V' →ₗ[ℂ] V := Se.symm.toLinearMap ∘ₗ R.toLinearMap
  have hT₀ : T₀ ≠ 0 := fun h0 => hR (LinearMap.ext fun w => by
    have := LinearMap.congr_fun h0 w
    simpa [T₀] using this)
  have hT₀H : ∀ (k : jGroup v hv (n / 2)) (hk : k ∈ H) w, T₀ (Λ' k w) = Λ k (T₀ w) := fun k hk w => by
    have e1 : Λ' k = ρ' (e ⟨k, hk⟩) := by simp only [ρ', MonoidHom.comp_apply, hf]
    have e2 : Λ k = ρ (e ⟨k, hk⟩) := by simp only [ρ, MonoidHom.comp_apply, hf]
    simp only [T₀, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [e1, e2, hRa, hSe]
  have := normal_fJOne hv (n / 2)
  obtain ⟨y, d, -, -, hgen, -, -⟩ := exists_cyclic_generator hv hm
  refine CyclicExt.exists_iso_twist Λ Λ' y hgen T₀ hT₀ fun g hg => LinearMap.ext fun w => ?_
  obtain ⟨-, c, hc⟩ := hg
  let s : jGroup v hv (n / 2) := ⟨Langlands.scalarGL F 2 c, scalarGL_mem_jGroup hv _ c⟩
  have hk : s⁻¹ * g ∈ H := ⟨(jGroup v hv (n / 2)).mul_mem ((jGroup v hv (n / 2)).inv_mem s.2) g.2, hc⟩
  obtain ⟨k, hkH, rfl⟩ : ∃ k ∈ H, g = s * k := ⟨_, hk, by group⟩
  have hs : Λ s = (ξ (Units.map (algebraMap F E).toMonoidHom c) : ℂ) • 1 := hz c
  have hs' : Λ' s = (ξ (Units.map (algebraMap F E).toMonoidHom c) : ℂ) • 1 := hz' c
  simp only [LinearMap.comp_apply]
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hs, hs', LinearMap.smul_apply,
    LinearMap.smul_apply, one_apply_eq_self, one_apply_eq_self, map_smul, hT₀H _ hkH]

end Langlands.LocalGL2
