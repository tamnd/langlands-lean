/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.GL2Reduction
import Langlands.Fidelity.LocalLanglandsFull
import Langlands.Reciprocity.Exists
import Langlands.Ported.NYLL.ValuedFieldTheory.LocalField.Padic.NonarchimedeanLocalField

/-!
# Fidelity checks for the odd local Langlands correspondence for GL(2)

This file has the fidelity checks F2, F3 and F4 of spec 06.3 for the statement `Langlands.LocalLanglandsGL2Odd` of `Langlands.Local.GL2Reduction`. The statement asks, for each nonarchimedean local field $K$ with residue characteristic not $2$ and each local Artin map $\mathrm{art}_K$, for a family $(\mathrm{rec}_0, \mathrm{rec}_1, \mathrm{rec}_2)$ with the conditions of `Langlands.IsLanglandsFamily`. The theorem `Langlands.localLanglandsGL2_odd` proves it.

## Main definitions

There are no new definitions.

## Main results

* `Langlands.Fidelity.localLanglandsGL2Odd_of_localLanglandsGL`: F2, the statement `LocalLanglandsGL 2` for all residue characteristics gives `LocalLanglandsGL2Odd`. So the odd statement is not stronger than the expected one.
* `Langlands.Fidelity.isLanglandsFamily_restrict_one`: F2, a family for $n = 2$ restricts to a family for $n = 1$.
* `Langlands.Fidelity.rec_one_eq_recFamily`: F2, in a witness of `LocalLanglandsGL2Odd` the bijection $\mathrm{rec}_1$ is the correspondence of local class field theory, `Langlands.LocalGL1.recFamily`.
* `Langlands.Fidelity.residue_two_ne_zero_padic`: F4, the hypothesis $2 \neq 0$ in the residue field holds for $\mathbb{Q}_p$ with $p$ odd.
* `Langlands.Fidelity.residue_two_eq_zero_padic_two`: F3, the hypothesis $2 \neq 0$ fails for $\mathbb{Q}_2$, so the statement says nothing about residue characteristic $2$.
* `Langlands.Fidelity.exists_hypotheses_localLanglandsGL2Odd`: F4, all the hypotheses of the statement hold together for $K = \mathbb{Q}_3$.

## F2

The statement is the statement `Langlands.LocalLanglandsGL 2` with one more hypothesis, $(2 : k_K) \neq 0$. So it follows from `LocalLanglandsGL 2`, and it is the expected statement of Kutzko's theorem restricted to odd residue characteristic. The conditions of `IsLanglandsFamily` for $n = 2$ contain the conditions for $n = 1$, and these determine $\mathrm{rec}_0$ and $\mathrm{rec}_1$ (`Langlands.Fidelity.recFamily_unique`). So the dimension one part of a witness is the reciprocity map of local class field theory, as in the classical statement. The proof `Langlands.localLanglandsGL2_odd` found no hypothesis that is contradictory: it builds the family from the reciprocity map, the principal series, the special representations and the tame supercuspidal representations of Bushnell and Henniart.

## F3

The hypothesis $(2 : k_K) \neq 0$ is not empty: it fails for $\mathbb{Q}_2$ (`residue_two_eq_zero_padic_two`). So the statement is strictly weaker than `LocalLanglandsGL 2`, and the wild case $p = 2$ is still open. The conditions of `IsLanglandsFamily` do not contain the ε-factors of pairs, so they do not determine $\mathrm{rec}_2$. Spec 06.3 suggests a second family: twist $\mathrm{rec}_2$ on the supercuspidal representations by the unramified character of order two. This check is not done here.

## F4

The statement is not true for a trivial reason:

* The hypotheses hold together. For $K = \mathbb{Q}_3$ there is a local Artin map (`Langlands.exists_isLocalArtinMap`), and $2$ is a unit of $\mathbb{Z}_3$, so $(2 : k_K) \neq 0$ (`exists_hypotheses_localLanglandsGL2Odd`).
* The types are not empty. `Langlands.Fidelity.nonempty_irrSmooth_one` and `Langlands.Fidelity.nonempty_wdIso` give elements in dimension one and two.
* The bijection $\mathrm{rec}_1$ is fixed by condition 1 (`rec_one_eq_recFamily`), so it is not found by cardinality. The bijection $\mathrm{rec}_2$ is tied to $\mathrm{rec}_1$ by the conditions on central characters and twists.

## Still open

* The check F3 with the twisted second family of spec 06.3.
* The statement for residue characteristic $2$.

## References

* C. J. Bushnell, G. Henniart, The local Langlands conjecture for GL(2), Grundlehren 335, Springer, 2006.
* P. Kutzko, The Langlands conjecture for GL_2 of a local field, Annals of Math. 112 (1980).
-/

namespace Langlands.Fidelity

open ValuativeRel

universe u

section Family

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **F2: the expected statement gives the odd statement.** `LocalLanglandsGL 2` for all residue characteristics gives `LocalLanglandsGL2Odd`. -/
theorem localLanglandsGL2Odd_of_localLanglandsGL (h : LocalLanglandsGL.{u} 2) :
    LocalLanglandsGL2Odd.{u} :=
  fun K _ _ _ _ art hart _ => h K art hart

/-- **F2: restriction to dimension one.** A family with the conditions of `IsLanglandsFamily` for $n = 2$ restricts to a family with these conditions for $n = 1$. -/
theorem isLanglandsFamily_restrict_one {art : Kˣ ≃ₜ* WeilGroup.Ab K}
    {rec : ∀ m ≤ 2, IrrSmooth (GL (Fin m) K) ≃ WDIso K m} (h : IsLanglandsFamily K art 2 rec) :
    IsLanglandsFamily K art 1 (fun m hm => rec m (hm.trans one_le_two)) where
  gl1 _ := h.gl1 one_le_two
  map m _ := h.map m _

/-- **F2: the dimension one part is class field theory.** In a family with the conditions of `IsLanglandsFamily` for $n = 2$, the bijection $\mathrm{rec}_1$ is `Langlands.LocalGL1.recFamily`. -/
theorem rec_one_eq_recFamily {art : Kˣ ≃ₜ* WeilGroup.Ab K} (hart : IsLocalArtinMap K art)
    {rec : ∀ m ≤ 2, IrrSmooth (GL (Fin m) K) ≃ WDIso K m} (h : IsLanglandsFamily K art 2 rec) :
    rec 1 one_le_two = LocalGL1.recFamily K art 1 le_rfl :=
  congrFun (congrFun (recFamily_unique K art (isLanglandsFamily_restrict_one h)
    (LocalGL1.isLanglandsFamily_recFamily_of_isLocalArtinMap K art hart)) 1) le_rfl

end Family

section Padic

/-- The element $2$ of the ring of integers of $\mathbb{Q}_p$ maps to $2$ in $\mathbb{Q}_p$. -/
theorem coe_two_integer_padic (p : ℕ) [Fact p.Prime] : ((2 : 𝒪[ℚ_[p]]) : ℚ_[p]) = 2 :=
  map_ofNat (𝒪[ℚ_[p]]).subtype 2

/-- **F4: the hypothesis on the residue field holds for $p$ odd.** For an odd prime $p$, the element $2$ of the residue field of $\mathbb{Q}_p$ is not zero. -/
theorem residue_two_ne_zero_padic (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : (2 : 𝓀[ℚ_[p]]) ≠ 0 := by
  have h2 : ‖(2 : ℚ_[p])‖ = 1 := by
    have := (Padic.norm_natCast_eq_one_iff (p := p) (n := 2)).2
      ((Nat.coprime_primes Fact.out Nat.prime_two).2 hp)
    exact_mod_cast this
  have hu : IsUnit (2 : 𝒪[ℚ_[p]]) := by
    have hm : (2 : ℚ_[p])⁻¹ ∈ 𝒪[ℚ_[p]] :=
      (LocalFieldTheory.Padic.integer_mem_iff_norm_le_one p _).2 (by simp [h2])
    refine IsUnit.of_mul_eq_one (⟨(2 : ℚ_[p])⁻¹, hm⟩ : 𝒪[ℚ_[p]]) ?_
    ext
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one, coe_two_integer_padic]
    exact mul_inv_cancel₀ two_ne_zero
  intro h0
  have hmax : (2 : 𝒪[ℚ_[p]]) ∈ IsLocalRing.maximalIdeal _ := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_ofNat]
    exact h0
  exact (IsLocalRing.mem_maximalIdeal _).1 hmax hu

/-- **F3: the hypothesis on the residue field is not empty.** The element $2$ of the residue field of $\mathbb{Q}_2$ is zero, so `LocalLanglandsGL2Odd` says nothing about $\mathbb{Q}_2$. -/
theorem residue_two_eq_zero_padic_two : (2 : 𝓀[ℚ_[2]]) = 0 := by
  have h2 : ‖(2 : ℚ_[2])‖ < 1 := by
    have := (Padic.norm_natCast_lt_one_iff (p := 2) (n := 2)).2 dvd_rfl
    exact_mod_cast this
  have hmax : (2 : 𝒪[ℚ_[2]]) ∈ IsLocalRing.maximalIdeal _ := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    have hv : ‖((u⁻¹ : (𝒪[ℚ_[2]])ˣ) : ℚ_[2])‖ ≤ 1 :=
      (LocalFieldTheory.Padic.integer_mem_iff_norm_le_one 2 _).1 (u⁻¹ : (𝒪[ℚ_[2]])ˣ).1.2
    have h1 : ((u : 𝒪[ℚ_[2]]) : ℚ_[2]) * ((u⁻¹ : (𝒪[ℚ_[2]])ˣ) : ℚ_[2]) = 1 := by
      rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
    rw [hu, coe_two_integer_padic] at h1
    have := congrArg norm h1
    rw [norm_mul, norm_one] at this
    have hle : ‖(2 : ℚ_[2])‖ * ‖((u⁻¹ : (𝒪[ℚ_[2]])ˣ) : ℚ_[2])‖ ≤ ‖(2 : ℚ_[2])‖ :=
      mul_le_of_le_one_right (norm_nonneg _) hv
    linarith
  rw [← map_ofNat (IsLocalRing.residue 𝒪[ℚ_[2]]) 2]
  exact (IsLocalRing.residue_eq_zero_iff _).2 hmax

/-- **F4: the hypotheses hold together.** For $K = \mathbb{Q}_3$ there is a local Artin map, and $2$ is not zero in the residue field. -/
theorem exists_hypotheses_localLanglandsGL2Odd :
    ∃ art : (ℚ_[3])ˣ ≃ₜ* WeilGroup.Ab ℚ_[3], IsLocalArtinMap ℚ_[3] art ∧ (2 : 𝓀[ℚ_[3]]) ≠ 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨art, hart⟩ := exists_isLocalArtinMap ℚ_[3]
  exact ⟨art, hart, residue_two_ne_zero_padic 3 (by norm_num)⟩

end Padic

end Langlands.Fidelity
