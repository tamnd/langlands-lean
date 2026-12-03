/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.EvenDatumInv
import Langlands.Local.LevelZeroUncovered

/-!
# The class of a pair of even level

A pair $(L/K, \xi)$ with $L/K$ tamely ramified that is not covered and not of level zero has an even datum. For $p = 2$ this applies to the unramified pairs. The class $\pi_\xi$ of the representation of a datum does not depend on the datum, and these classes satisfy the twist and contragredient rules (BH §19.3). With the pairs of level zero, this gives `Langlands.LocalGL2.UncoveredConstruction` when $p \ne 2$. The lemmas on the class of a datum hold for each $p$, because the field of an even datum is unramified (`Langlands.LocalGL2.EvenDatum.isUnramifiedExt`).

## Main definitions

* `Langlands.LocalGL2.TamePair.evenClass`: the class of the representation of a chosen datum.
* `Langlands.LocalGL2.evenParam`: the map $P \mapsto \pi_P$ on the pairs with an even datum.

## Main results

* `Langlands.LocalGL2.TamePair.nonempty_evenDatum`: a pair that is not covered and not of level zero has an even datum.
* `Langlands.LocalGL2.TamePair.evenClass_twist` and `Langlands.LocalGL2.TamePair.evenClass_inv`: the twist and contragredient rules.
* `Langlands.LocalGL2.uncoveredConstruction_evenParam`: `withLevelZero (evenParam x₀)` satisfies `Langlands.LocalGL2.UncoveredConstruction`.

## Proof notes

Write $\xi = \xi_0 \otimes \chi_L$ with $\xi_0$ minimal. Odd level and ramified $L/K$ are covered, and level zero over unramified $L/K$ is of level zero. So $\xi_0$ has even level $n \ge 2$, and `Langlands.LocalGL2.EvenDatum.nonempty_of_twistChar` gives a datum. The class does not depend on the datum by `Langlands.LocalGL2.EvenDatum.rep_iso`.

## Still open

* The injectivity on the pairs that are not covered (BH §20.2) and the exhaustion (BH §15.5 and §15.8).

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, §19.
-/

namespace Langlands.LocalGL2

open Langlands.WeilGroup Langlands.WeilGroup.FiniteExt ValuativeRel LocalGL1 SmoothRep

universe u

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

namespace TamePair

/-- **Even data exist** (BH §19.3). Let $L/K$ be tamely ramified. A pair $(L/K, \xi)$ that is not covered and not of level zero has an even datum. -/
theorem nonempty_evenDatum (P : TamePair K) (ht : IsTameQuadratic K P.L) (hP : ¬ Covered K P)
    (h0 : ¬ P.IsLevelZero) : Nonempty (EvenDatum K P.L P.ξ) := by
  obtain ⟨ψ, hψ⟩ := exists_isConductor_neg_one (K := K)
  obtain ⟨ξ₀, hξ, χ, hχ, heq⟩ := P.adm.exists_isMinimal_twistChar
  have heven : Even (level ξ₀) := by
    rcases Nat.even_or_odd (level ξ₀) with h | h
    · exact h
    · exact absurd (covered_of_isMinimal hψ P ht hξ h hχ heq) hP
  have hn : 1 ≤ level ξ₀ := by
    by_contra hlt
    have hl : level ξ₀ = 0 := by omega
    rcases isUnramifiedExt_or_isTotallyRamifiedExt (F := K) (E := P.L) with hu | hr
    · refine h0 ⟨hu, χ⁻¹, isSmoothChar_inv hχ, ?_⟩
      have e : χ * χ⁻¹ = 1 := MonoidHom.ext fun x => by simp
      rw [heq, twistChar_twistChar, e, twistChar_one]
      exact hξ.isLevelZeroMinimal hl
    · exact hP (covered_of_isTotallyRamifiedExt (ht.two_ne_zero_of_isTotallyRamifiedExt hr) hψ P hr)
  rw [heq]
  exact EvenDatum.nonempty_of_twistChar ht hψ hξ heven hn hχ

/-- The representation of a chosen even datum, as an irreducible admissible representation. -/
noncomputable def evenRep (P : TamePair K) (h : Nonempty (EvenDatum K P.L P.ξ)) :
    IrrRep (GL (Fin 2) K) :=
  ⟨h.some.rep, h.some.rep_props.1, h.some.rep_props.2.1⟩

/-- The class $\pi_\xi$ of the representation of a chosen even datum. -/
noncomputable def evenClass (P : TamePair K) (h : Nonempty (EvenDatum K P.L P.ξ)) :
    IrrSmooth (GL (Fin 2) K) :=
  IrrSmooth.mk (P.evenRep h)

/-- A representation lies in the class of a pair exactly when it is isomorphic to the representation of any datum for the pair. -/
theorem mk_eq_evenClass_iff {P : TamePair K}
    (h : Nonempty (EvenDatum K P.L P.ξ)) (D : EvenDatum K P.L P.ξ) (π : IrrRep (GL (Fin 2) K)) :
    IrrSmooth.mk π = P.evenClass h ↔ π.1.Iso D.rep :=
  mk_eq_mk_iff_iso.trans ⟨fun e => e.trans (h.some.rep_iso D),
    fun e => e.trans (D.rep_iso h.some)⟩

/-- The class of a pair of even level is supercuspidal. -/
theorem evenClass_mem_scClasses {P : TamePair K} (h : Nonempty (EvenDatum K P.L P.ξ)) :
    P.evenClass h ∈ scClasses K :=
  ⟨_, rfl, h.some.rep_props.2.2⟩

/-- Each representation in the class of a pair of even level has central character $\xi|_{K^\times}$. -/
theorem hasCentralChar_of_mk_eq_evenClass {P : TamePair K}
    (h : Nonempty (EvenDatum K P.L P.ξ)) (π : IrrRep (GL (Fin 2) K))
    (hπ : IrrSmooth.mk π = P.evenClass h) :
    π.1.HasCentralChar (P.ξ.comp (Units.map (algebraMap K P.L).toMonoidHom)) :=
  SmoothRep.HasCentralChar.of_iso ((mk_eq_evenClass_iff h h.some π).1 hπ)
    h.some.hasCentralChar_rep

/-- The twist of a pair with an even datum has an even datum. -/
theorem nonempty_evenDatum_twist {P : TamePair K} (h : Nonempty (EvenDatum K P.L P.ξ))
    (χ : Kˣ →* ℂˣ) (hχ : IsSmoothChar K χ) :
    Nonempty (EvenDatum K (P.twist χ hχ).L (P.twist χ hχ).ξ) :=
  ⟨h.some.twist χ hχ⟩

/-- The inverse of a pair with an even datum has an even datum. -/
theorem nonempty_evenDatum_inv {P : TamePair K} (h : Nonempty (EvenDatum K P.L P.ξ)) :
    Nonempty (EvenDatum K P.inv.L P.inv.ξ) :=
  ⟨h.some.inv⟩

/-- **The twist rule for the pairs of even level** (BH §19). This holds for each residue characteristic. -/
theorem evenClass_twist {P : TamePair K}
    (h : Nonempty (EvenDatum K P.L P.ξ)) (χ : Kˣ →* ℂˣ) (hχ : IsSmoothChar K χ)
    {y : IrrSmooth (GL (Fin 2) K)}
    (hy : IrrSmooth.IsTwist y (P.evenClass h) (detChar K 2 χ) (isOpen_ker_detChar K 2 χ hχ)) :
    y = (P.twist χ hχ).evenClass (nonempty_evenDatum_twist h χ hχ) := by
  obtain ⟨π, π', hπ, rfl, hπ'⟩ := hy
  rw [mk_eq_evenClass_iff h h.some] at hπ
  rw [mk_eq_evenClass_iff _ (h.some.twist χ hχ)]
  exact hπ'.trans ((hπ.twist _ _).trans (h.some.twist_rep_iso χ hχ))

/-- **The contragredient rule for the pairs of even level** (BH §19.3). This holds for each residue characteristic. -/
theorem evenClass_inv {P : TamePair K}
    (h : Nonempty (EvenDatum K P.L P.ξ)) {y : IrrSmooth (GL (Fin 2) K)}
    (hy : IrrSmooth.IsContragredient y (P.evenClass h)) :
    y = P.inv.evenClass (nonempty_evenDatum_inv h) := by
  obtain ⟨π, π', hπ, rfl, hπ'⟩ := hy
  rw [mk_eq_evenClass_iff h h.some] at hπ
  rw [mk_eq_evenClass_iff _ h.some.inv]
  exact (h.some.inv_rep_iso π'.2.1 (hπ'.trans (iso_contragredient_of_iso hπ))).symm

end TamePair

open Classical in
/-- The map that is $\pi_\xi$ of `Langlands.LocalGL2.TamePair.evenClass` on the pairs with an even datum and $x_0$ on the other pairs. -/
noncomputable def evenParam (x₀ : IrrSmooth (GL (Fin 2) K)) (P : TamePair K) :
    IrrSmooth (GL (Fin 2) K) :=
  if h : Nonempty (EvenDatum K P.L P.ξ) then P.evenClass h else x₀

/-- The value of `evenParam` at a pair with an even datum. -/
theorem evenParam_of_nonempty (x₀ : IrrSmooth (GL (Fin 2) K)) {P : TamePair K}
    (h : Nonempty (EvenDatum K P.L P.ξ)) : evenParam x₀ P = P.evenClass h := by
  simp [evenParam, h]

/-- **The construction for the pairs that are not covered** (BH §19.1 and §19.3). Let $2 \ne 0$ in $k_K$. The map that is $\pi_\xi$ of level zero on the pairs of level zero and $\pi_\xi$ of even level on the other pairs satisfies `Langlands.LocalGL2.UncoveredConstruction`. -/
theorem uncoveredConstruction_evenParam (h2 : (2 : 𝓀[K]) ≠ 0) (x₀ : IrrSmooth (GL (Fin 2) K)) :
    UncoveredConstruction K (withLevelZero (evenParam x₀)) := by
  refine uncoveredConstruction_withLevelZero h2 fun P hP h0 => ?_
  have h := P.nonempty_evenDatum (Or.inl h2) hP h0
  rw [evenParam_of_nonempty x₀ h]
  refine ⟨TamePair.evenClass_mem_scClasses h, TamePair.hasCentralChar_of_mk_eq_evenClass h,
    fun χ hχ y hy => ?_, fun y hy => ?_⟩
  · rw [evenParam_of_nonempty x₀ (TamePair.nonempty_evenDatum_twist h χ hχ)]
    exact TamePair.evenClass_twist h χ hχ hy
  · rw [evenParam_of_nonempty x₀ (TamePair.nonempty_evenDatum_inv h)]
    exact TamePair.evenClass_inv h hy

end Langlands.LocalGL2
