/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.ExhaustionEven
import Langlands.Local.EvenDatumInjective
import Langlands.Local.LevelZeroExhaustion
import Langlands.Local.StrataSplit

/-!
# The pairs that are not covered

This file proves `Langlands.LocalGL2.UncoveredParametrization` (BH §§15 to 20). Let $2 \ne 0$ in $k_K$. The map that sends a pair of level zero to its class of level zero, and a pair with an even datum to the class of the datum, satisfies the construction rules, the injectivity and the exhaustion.

## Main results

* `Langlands.LocalGL2.TamePair.not_isLevelZero_of_evenDatum`: a pair with an even datum is not of level zero.
* `Langlands.LocalGL2.TamePair.not_covered_of_evenDatum`: a pair with an even datum is not covered.
* `Langlands.LocalGL2.exhaustion_evenParam`: the exhaustion for the map `withLevelZero (evenParam x₀)`.
* `Langlands.LocalGL2.uncoveredParametrization`: the pairs that are not covered.

## Proof notes

Twist $\pi$ by $\chi \circ \det$ so that it contains a reduced stratum. There are three cases. A vector fixed by $U^1_{\mathfrak{M}}$ gives level zero. A nonsplit stratum for the maximal order gives a tame datum at odd level, and an even datum at even level. A ramified stratum gives a tame datum. Then twist back by $\chi^{-1} \circ \det$.

A pair with an even datum is not covered, because a tame datum has a minimal part of odd level, and two minimal twists of the same character have the same level.

## Still open

* Nothing in this file.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, §§15 to 20.
-/

namespace Langlands.LocalGL2

open GL2 Langlands.WeilGroup Langlands.WeilGroup.FiniteExt ValuativeRel LocalGL1 SmoothRep ChainOrder

universe u

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The principal congruence subgroup $K_1$ lies in $U^1_{\mathfrak{M}}$. -/
theorem congruence_le_unitsFilt_maximal_one :
    congruence K 1 one_ne_zero le_rfl ≤ unitsFilt K maximal 1 := by
  intro x hx
  rw [mem_unitsFilt_iff le_rfl]
  have hb : ∀ i j, (1 : ℤ) = maximal.bd 1 i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ChainOrder.bd, ChainOrder.wt, ChainOrder.e]
  intro i j
  refine mem_ordBall_congr (hb i j) ?_
  have h := hx.1 i j
  by_cases hz : ((x : Matrix (Fin 2) (Fin 2) K) - 1) i j = 0
  · rw [hz]
    exact zero_mem_ordBall _
  · rw [mem_ordBall_of_ne_zero hz]
    have h0 := (valuation_le_one_iff hz).1 h.le
    have h1 : ord K (((x : Matrix (Fin 2) (Fin 2) K) - 1) i j) ≠ 0 := fun he =>
      h.ne ((valuation_eq_one_iff hz).2 he)
    omega

/-- A representation with a vector fixed by $U^1_{\mathfrak{M}}$ has a vector fixed by $K_1$. -/
theorem levelZeroFixed_ne_bot {π : SmoothRep (GL (Fin 2) K)}
    (h : fixedVectors π.ρ (unitsFilt K maximal 1) ≠ ⊥) : levelZeroFixed π ≠ ⊥ := by
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 h
  exact (Submodule.ne_bot_iff _).2
    ⟨w, fun g hg => hw g (congruence_le_unitsFilt_maximal_one hg), hw0⟩

namespace TamePair

/-- **A pair with an even datum is not of level zero.** The minimal part of an even datum has level at least $2$, so no twist of it is trivial on $U^1_L$. -/
theorem not_isLevelZero_of_evenDatum {P : TamePair K} (E : EvenDatum K P.L P.ξ) :
    ¬ P.IsLevelZero := by
  rintro ⟨-, χ', -, hm⟩
  refine E.minimal.not_factor_level ⟨(E.χ * χ')⁻¹, fun u hu => ?_⟩
  have hl : 1 ≤ level E.ξ₀ := by
    have := E.pos
    rw [E.level_eq]
    omega
  have hu1 : u ∈ unitFilt P.L 1 := unitFilt_anti hl hu
  have h1 : twistChar K P.L P.ξ χ' u = 1 := hm.trivial_one hu1
  rw [E.eq, twistChar_apply, twistChar_apply, mul_assoc] at h1
  rw [MonoidHom.inv_apply, MonoidHom.mul_apply, eq_inv_of_mul_eq_one_left h1]

/-- **A pair with an even datum is not covered.** A tame datum has a minimal part of odd level. A twist of a Galois conjugate of the minimal part of the even datum is the same character, and minimal twists have the same level. -/
theorem not_covered_of_evenDatum {P : TamePair K} (E : EvenDatum K P.L P.ξ) : ¬ Covered K P := by
  rintro ⟨Q, hQP, ⟨D⟩⟩
  obtain ⟨LP, ξP, admP⟩ := P
  obtain ⟨LQ, ξQ, admQ⟩ := Q
  obtain ⟨j, hj⟩ := hQP
  have hL : LQ = LP := eq_of_algEquiv j
  subst hL
  obtain ⟨j', hj'⟩ : ∃ j' : LQ ≃ₐ[K] LQ, ξQ = ξP.comp (unitsMap j') := ⟨j, hj⟩
  clear hj j
  subst hj'
  have hm := E.minimal.comp_unitsMap j'
  have hl : level (E.ξ₀.comp (unitsMap j')) = level E.ξ₀ :=
    level_comp_unitsMap E.minimal.admissible j'
  have heq : twistChar K LQ D.ξ₀ D.χ = twistChar K LQ (E.ξ₀.comp (unitsMap j')) E.χ := by
    rw [twistChar_comp_unitsMap_aut, ← D.eq]
    exact congrArg (·.comp (unitsMap j')) E.eq
  have h1 := level_le_of_twistChar_eq D.minimal.admissible hm heq
  have h2 := level_le_of_twistChar_eq hm.admissible D.minimal heq.symm
  obtain ⟨k, hk⟩ := D.odd
  have he := E.even
  have hn := E.level_eq
  omega

end TamePair

/-- A representation is isomorphic to the twist back of its twist by $\chi \circ \det$. -/
theorem iso_twist_detChar_inv {π ρ : SmoothRep (GL (Fin 2) K)} {χ : Kˣ →* ℂˣ}
    (hχ : IsSmoothChar K χ)
    (h : (π.twist (detChar K 2 χ) (isOpen_ker_detChar K 2 χ hχ)).Iso ρ) :
    π.Iso (ρ.twist (detChar K 2 χ⁻¹) (isOpen_ker_detChar K 2 χ⁻¹ (isSmoothChar_inv hχ))) := by
  have hinv : (detChar K 2 χ)⁻¹ = detChar K 2 χ⁻¹ := by
    refine MonoidHom.ext fun g => ?_
    simp [detChar]
  have ho : IsOpen (((detChar K 2 χ)⁻¹).ker : Set (GL (Fin 2) K)) := by
    rw [hinv]
    exact isOpen_ker_detChar K 2 χ⁻¹ (isSmoothChar_inv hχ)
  exact (iso_twist_inv_of_iso _ ho h).trans (twist_congr_iso _ _ _ _ hinv)

/-- **Exhaustion** (BH §15.5, §15.8 and §19). Let $2 \ne 0$ in $k_K$. Each irreducible supercuspidal representation of $GL_2(K)$ is the representation of a tame datum, or lies in the class `withLevelZero (evenParam x₀) P` of a pair $P$ that is not covered. -/
theorem exhaustion_evenParam (h2 : (2 : 𝓀[K]) ≠ 0) (x₀ : IrrSmooth (GL (Fin 2) K)) :
    Exhaustion K (withLevelZero (evenParam x₀)) := by
  intro π hsc
  obtain ⟨ψ, hψ⟩ := exists_isConductor_neg_one (K := K)
  obtain ⟨χ, hχ, h⟩ := exists_reduced_stratum_of_supercuspidal hψ π hsc
  have hθ := isOpen_ker_detChar K 2 χ hχ
  have hχ' := isSmoothChar_inv hχ
  have hirr := π.2.1.twist _ hθ
  have hadm := π.2.2.twist _ hθ
  rcases h with h0 | ⟨n, hn, α, hα, hD, hc⟩ | ⟨m, α, hα, h01, h10, hc⟩
  · right
    let π' : IrrRep (GL (Fin 2) K) := ⟨_, hirr, hadm⟩
    obtain ⟨P, hP, e⟩ := exists_isLevelZero_iso π' (hsc.twist _ hθ) (levelZeroFixed_ne_bot h0)
    refine ⟨P.twist χ⁻¹ hχ', TamePair.not_covered_of_isLevelZero (hP.twist _ hχ'), ?_⟩
    rw [withLevelZero_of_isLevelZero _ (hP.twist _ hχ')]
    refine (TamePair.levelZeroClass_twist hP χ⁻¹ hχ'
      ⟨π', π, (TamePair.mk_eq_levelZeroClass_iff hP π').2 e.symm, rfl, ?_⟩).symm
    exact iso_twist_detChar_inv hχ (SmoothRep.Iso.refl _)
  · replace hD := disc_not_sq_of_no_root h2 (mem_radPow_maximal_iff.1 hα) hD
    rcases Nat.even_or_odd n with he | ho
    · right
      obtain ⟨k, hk⟩ := he
      obtain ⟨P, D, e⟩ := exists_evenDatum_of_maximal h2 hψ hirr hadm (n := n) (by omega)
        (by omega) hα hD hc
      let D' : EvenDatum K (P.twist χ⁻¹ hχ').L (P.twist χ⁻¹ hχ').ξ := D.twist χ⁻¹ hχ'
      refine ⟨P.twist χ⁻¹ hχ', TamePair.not_covered_of_evenDatum D', ?_⟩
      rw [withLevelZero_of_not_isLevelZero _ (TamePair.not_isLevelZero_of_evenDatum D'),
        evenParam_of_nonempty x₀ ⟨D'⟩]
      refine ((TamePair.mk_eq_evenClass_iff ⟨D'⟩ D' π).2 ?_).symm
      exact (iso_twist_detChar_inv hχ e).trans (D.twist_rep_iso χ⁻¹ hχ')
    · left
      exact exists_datum_of_twist hχ (exists_datum_of_maximal_odd h2 hψ hirr hadm hn ho hα hD hc)
  · left
    exact exists_datum_of_twist hχ (exists_datum_of_iwahori h2 hψ hirr hadm hα h01 h10 hc)

variable (K) in
/-- **The pairs that are not covered** (BH §§15 to 20). Let $2 \ne 0$ in $k_K$. The map `withLevelZero (evenParam x₀)` satisfies `Langlands.LocalGL2.UncoveredConstruction`, `Langlands.LocalGL2.UncoveredInjective` and `Langlands.LocalGL2.Exhaustion`. -/
theorem uncoveredParametrization : UncoveredParametrization K := by
  intro h2
  let x₀ : IrrSmooth (GL (Fin 2) K) := IrrSmooth.mk
    ⟨SmoothRep.charRep (detChar K 2 1) (isOpen_ker_detChar K 2 1 isSmoothChar_one'),
      SmoothRep.charRep_isIrreducible _ _⟩
  exact ⟨withLevelZero (evenParam x₀), uncoveredConstruction_evenParam h2 x₀,
    uncoveredInjective_evenParam h2 x₀, exhaustion_evenParam h2 x₀⟩

end Langlands.LocalGL2
