/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.IwahoriNotUnram
import Langlands.Local.UncoveredExhaustion

/-!
# The exhaustion for the unramified dihedral classes

Let $K$ be a nonarchimedean local field, with no condition on $p$. This file shows that each unramified dihedral supercuspidal class of $GL_2(K)$ that is not of level zero is the class of an admissible pair $(L/K, \xi)$ with $L/K$ unramified: it is the representation of a cuspidal type datum at odd level, or of an even datum at even level.

## Main results

* `Langlands.LocalGL2.exists_unramDatum_of_maximal_odd`: a nonsplit stratum of odd level for the maximal order gives a datum for a pair with $L/K$ unramified.
* `Langlands.LocalGL2.exists_unramEvenDatum_of_maximal`: a nonsplit stratum of even level for the maximal order gives an even datum for a pair with $L/K$ unramified.
* `Langlands.LocalGL2.exists_unramDatum_of_twist`: untwisting keeps the field of the pair.
* `Langlands.LocalGL2.exists_unramPair_of_isUnramDihedral`: an unramified dihedral supercuspidal that is not of level zero comes from an unramified pair.
* `Langlands.LocalGL2.exists_unramPair_of_mem_posUnramDihedralClasses`: the same for a class in `Langlands.LocalGL2.posUnramDihedralClasses`.

## Proof notes

Twist $\pi$ by $\chi \circ \det$ so that it contains a reduced stratum (`Langlands.LocalGL2.exists_reduced_stratum_of_supercuspidal`). There are three cases. A vector fixed by $U^1_{\mathfrak{M}}$ makes the class of level zero, which is excluded. A nonsplit stratum for the maximal order gives a datum for a pair $(L/K, \xi)$ with $L/K$ unramified (`Langlands.LocalGL2.exists_field_of_maximal_root`), at odd and at even level. A ramified stratum for the Iwahori order cannot occur: the twist of $\pi$ is again unramified dihedral, and this contradicts `Langlands.LocalGL2.not_isUnramDihedral_of_iwahori`. Then twist back by $\chi^{-1} \circ \det$, which keeps the field $L$.
-/

universe u

namespace Langlands.LocalGL2

open LocalGL1 ValuativeRel ChainOrder SmoothRep Langlands.WeilGroup Langlands.WeilGroup.FiniteExt

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Exhaustion for a nonsplit stratum of odd level, with the field.** As `Langlands.LocalGL2.exists_datum_of_maximal_odd`, and the field of the pair is unramified over $K$. -/
theorem exists_unramDatum_of_maximal_odd {ψ : AddChar K ℂ}
    (hψ : IsConductor ψ (-1)) {π : SmoothRep (GL (Fin 2) K)} (hπ : π.IsIrreducible)
    (hadm : π.IsAdmissible) {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) {α : Matrix (Fin 2) (Fin 2) K}
    (hα : α ∈ radPow K maximal (-(n : ℤ)))
    (hD : ∀ r ∈ ordBall K (-(n : ℤ)), r ^ 2 - (α 0 0 + α 1 1) * r +
      (α 0 0 * α 1 1 - α 0 1 * α 1 0) ∉ ordBall K (1 - 2 * n))
    (hc : ContainsOn π (unitsFilt K maximal n) (psiAlphaFun K ψ α)) :
    ∃ Q : TamePair K, IsUnramifiedExt K Q.L ∧ ∃ D : TameDatum K Q.L Q.ξ, π.Iso D.rep := by
  obtain ⟨β, hβ, hαβ, w₀, hw₀, hw₀U⟩ :=
    exists_refined_stratum hadm hψ maximal (j := n / 2 + 1) (by omega) (by omega) (by omega) hα hc
  obtain ⟨L, _, _, v, γ, hu, hv, hmat, hmin⟩ :=
    exists_field_of_maximal_root hβ (charPoly_transfer hα hαβ hD)
  subst hmat
  obtain ⟨ξ, D, hD⟩ :=
    exists_tameDatum_iso_of_odd (Or.inr hu) hv ψ hψ hodd hβ hmin hπ hadm hw₀ hw₀U
  exact ⟨⟨L, ξ, D.eq ▸ D.minimal.admissible.twist D.smooth⟩, hu, D, hD.symm⟩

/-- **Exhaustion for a nonsplit stratum of even level, with the field.** As `Langlands.LocalGL2.exists_evenDatum_of_maximal`, and the field of the pair is unramified over $K$. -/
theorem exists_unramEvenDatum_of_maximal {ψ : AddChar K ℂ}
    (hψ : IsConductor ψ (-1)) {π : SmoothRep (GL (Fin 2) K)} (hπ : π.IsIrreducible)
    (hadm : π.IsAdmissible) {n : ℕ} (hn : 2 * (n / 2) = n) (hm : 1 ≤ n / 2)
    {α : Matrix (Fin 2) (Fin 2) K} (hα : α ∈ radPow K maximal (-(n : ℤ)))
    (hD : ∀ r ∈ ordBall K (-(n : ℤ)), r ^ 2 - (α 0 0 + α 1 1) * r +
      (α 0 0 * α 1 1 - α 0 1 * α 1 0) ∉ ordBall K (1 - 2 * n))
    (hc : ContainsOn π (unitsFilt K maximal n) (psiAlphaFun K ψ α)) :
    ∃ P : TamePair K, IsUnramifiedExt K P.L ∧ ∃ D : EvenDatum K P.L P.ξ, π.Iso D.rep := by
  obtain ⟨β, hβ, hαβ, w₀, hw₀, hw₀U⟩ :=
    exists_refined_stratum hadm hψ maximal (j := n / 2 + 1) (by omega) (by omega) (by omega) hα hc
  obtain ⟨L, _, _, v, γ, hu, hv, hmat, hmin⟩ :=
    exists_field_of_maximal_root hβ (charPoly_transfer hα hαβ hD)
  subst hmat
  obtain ⟨ξ, D, hD⟩ := exists_evenDatum_iso (Or.inr hu) hv ψ hψ hn hm hβ hmin hπ hadm hw₀ hw₀U
  exact ⟨⟨L, ξ, D.eq ▸ D.minimal.admissible.twist D.smooth⟩, hu, D, hD.symm⟩

/-- **Untwisting keeps the field.** If a twist of $\pi$ by $\chi \circ \det$ is the representation of a datum for a pair $(L/K, \xi)$ with $L/K$ unramified, then so is $\pi$. The pair for $\pi$ is $(L/K, \xi \otimes \chi_L^{-1})$. -/
theorem exists_unramDatum_of_twist {π : SmoothRep (GL (Fin 2) K)} {χ : Kˣ →* ℂˣ}
    (hχ : IsSmoothChar K χ)
    (h : ∃ Q : TamePair K, IsUnramifiedExt K Q.L ∧ ∃ D : TameDatum K Q.L Q.ξ,
      (π.twist (detChar K 2 χ) (isOpen_ker_detChar K 2 χ hχ)).Iso D.rep) :
    ∃ Q : TamePair K, IsUnramifiedExt K Q.L ∧ ∃ D : TameDatum K Q.L Q.ξ, π.Iso D.rep := by
  obtain ⟨Q, hu, D, hD⟩ := h
  have hχ' := isSmoothChar_inv hχ
  have hinv : (detChar K 2 χ)⁻¹ = detChar K 2 χ⁻¹ := by
    refine MonoidHom.ext fun g => ?_
    simp [detChar]
  have ho : IsOpen (((detChar K 2 χ)⁻¹).ker : Set (GL (Fin 2) K)) := by
    rw [hinv]
    exact isOpen_ker_detChar K 2 χ⁻¹ hχ'
  refine ⟨Q.twist χ⁻¹ hχ', hu, D.twist χ⁻¹ hχ', (iso_twist_inv_of_iso _ ho hD).trans ?_⟩
  refine (twist_congr_iso _ _ _ (isOpen_ker_detChar K 2 χ⁻¹ hχ') hinv).trans ?_
  exact D.iso_twist χ⁻¹ hχ'

/-- **The exhaustion for the unramified dihedral classes** (BH §§15 to 20, any $p$). Let $\pi$ be an irreducible supercuspidal representation of $GL_2(K)$ whose class is unramified dihedral and not of level zero. Then there is a pair $(L/K, \xi)$ with $L/K$ unramified such that $\pi$ is the representation of a cuspidal type datum for $(L, \xi)$, or of an even datum for $(L, \xi)$. -/
theorem exists_unramPair_of_isUnramDihedral (π : IrrRep (GL (Fin 2) K))
    (hsc : π.1.IsSupercuspidal (scalarGL K 2)) (hlz : IrrSmooth.mk π ∉ levelZeroClasses K)
    (hu : IsUnramDihedral (IrrSmooth.mk π)) :
    ∃ P : TamePair K, IsUnramifiedExt K P.L ∧
      ((∃ D : TameDatum K P.L P.ξ, π.1.Iso D.rep) ∨ ∃ D : EvenDatum K P.L P.ξ, π.1.Iso D.rep) := by
  obtain ⟨ψ, hψ⟩ := exists_isConductor_neg_one (K := K)
  obtain ⟨χ, hχ, h⟩ := exists_reduced_stratum_of_supercuspidal hψ π hsc
  have hθ := isOpen_ker_detChar K 2 χ hχ
  have hχ' := isSmoothChar_inv hχ
  have hirr := π.2.1.twist _ hθ
  have hadm := π.2.2.twist _ hθ
  let π' : IrrRep (GL (Fin 2) K) := ⟨_, hirr, hadm⟩
  rcases h with h0 | ⟨n, hn, α, hα, hD, hc⟩ | ⟨m, α, hα, h01, h10, hc⟩
  · exfalso
    obtain ⟨P, hP, e⟩ := exists_isLevelZero_iso π' (hsc.twist _ hθ) (levelZeroFixed_ne_bot h0)
    refine hlz ⟨P.twist χ⁻¹ hχ', hP.twist _ hχ', ?_⟩
    refine (TamePair.levelZeroClass_twist hP χ⁻¹ hχ'
      ⟨π', π, (TamePair.mk_eq_levelZeroClass_iff hP π').2 e.symm, rfl, ?_⟩).symm
    exact iso_twist_detChar_inv hχ (SmoothRep.Iso.refl _)
  · rcases Nat.even_or_odd n with he | ho
    · obtain ⟨k, hk⟩ := he
      obtain ⟨P, hP, D, e⟩ := exists_unramEvenDatum_of_maximal hψ hirr hadm (n := n)
        (by omega) (by omega) hα hD hc
      let D' : EvenDatum K (P.twist χ⁻¹ hχ').L (P.twist χ⁻¹ hχ').ξ := D.twist χ⁻¹ hχ'
      exact ⟨P.twist χ⁻¹ hχ', hP,
        Or.inr ⟨D', (iso_twist_detChar_inv hχ e).trans (D.twist_rep_iso χ⁻¹ hχ')⟩⟩
    · obtain ⟨Q, hQ, D, e⟩ := exists_unramDatum_of_twist hχ
        (exists_unramDatum_of_maximal_odd hψ hirr hadm hn ho hα hD hc)
      exact ⟨Q, hQ, Or.inl ⟨D, e⟩⟩
  · exfalso
    refine not_isUnramDihedral_of_iwahori hψ π' hα h01 h10 hc ?_
    exact (isUnramDihedral_iff_of_isTwist hθ ⟨π, π', rfl, rfl, SmoothRep.Iso.refl _⟩).1 hu

/-- **Each unramified dihedral class of positive level comes from an unramified pair.** For $x$ in `Langlands.LocalGL2.posUnramDihedralClasses`, each representative of $x$ is the representation of a cuspidal type datum or of an even datum for a pair $(L/K, \xi)$ with $L/K$ unramified. -/
theorem exists_unramPair_of_mem_posUnramDihedralClasses {x : IrrSmooth (GL (Fin 2) K)}
    (hx : x ∈ posUnramDihedralClasses K) (π : IrrRep (GL (Fin 2) K)) (hπ : IrrSmooth.mk π = x) :
    ∃ P : TamePair K, IsUnramifiedExt K P.L ∧
      ((∃ D : TameDatum K P.L P.ξ, π.1.Iso D.rep) ∨ ∃ D : EvenDatum K P.L P.ξ, π.1.Iso D.rep) := by
  obtain ⟨⟨⟨⟨π₀, h₀, hsc⟩, hlz⟩, -⟩, hu⟩ := hx
  subst hπ
  exact exists_unramPair_of_isUnramDihedral π
    (SmoothRep.isSupercuspidal_of_iso (mk_eq_mk_iff_iso.1 h₀) hsc) hlz hu

end Langlands.LocalGL2
