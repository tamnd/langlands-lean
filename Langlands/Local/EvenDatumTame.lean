/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.EvenDatumFixed
import Langlands.Local.StratumCompare
import Langlands.Local.CIndRepMackey

/-!
# The representations of even level are not the representations of tame data

Let $D$ be an even datum and $D'$ a tame datum, the datum of a pair of odd level. This file shows that $\pi_D$ is not isomorphic to $\pi_{D'}$. So the class of a pair of even level is not the class of a tame datum (BH §15.7 and §20.2).

## Main results

* `Langlands.LocalGL2.EvenDatum.exists_intertwinesPsi_of_iso`: an isomorphism $\pi_D \cong \pi_{D'}$ gives $y$ that intertwines $\psi_\alpha$ with $\psi_{\alpha'}$.
* `Langlands.LocalGL2.EvenDatum.not_iso_tameDatum`: $\pi_D$ is not isomorphic to $\pi_{D'}$.
* `Langlands.LocalGL2.not_iso_tameDatum_of_mk_eq_evenParam`: a representation in the class `evenParam x₀ P` of an uncovered pair of positive level is not isomorphic to the representation of a tame datum.

## Proof notes

An isomorphism $\pi_D \cong \pi_{D'}$ gives, by `Langlands.exists_intertwining_of_iso_cInd`, an element $y$ and a nonzero linear form $T$ with $\theta(x) T(\Lambda_0(x) w) = \Lambda'(y x y^{-1}) T(w)$. On $x \in U^{m+1}_{\mathfrak{A}}$ of determinant $1$, $n = 2m$, we have $\theta(x) = 1$ and $\Lambda_0(x) = \psi_\alpha(x)$. On $y x y^{-1} \in U^{[n'/2]+1}_{\mathfrak{A}'}$ of determinant $1$ we have $\Lambda'(y x y^{-1}) = \psi_{\alpha'}(y x y^{-1})$. So $y$ intertwines $\psi_\alpha$ with $\psi_{\alpha'}$, and `Langlands.LocalGL2.IntertwinesPsi.A_eq_and_level_eq` gives $n' = n$. But $n$ is even and $n'$ is odd.

## Still open

* Nothing in this file. The exhaustion is in `Langlands.Local.UncoveredExhaustion`.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, §15.7 and §20.2.
-/

namespace Langlands.LocalGL2

open Langlands.WeilGroup Langlands.WeilGroup.FiniteExt ValuativeRel LocalGL1 SmoothRep ChainOrder

universe u

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

namespace EvenDatum

variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
  {ξ : Lˣ →* ℂˣ} {L' : IntermediateField K (AlgebraicClosure K)}
  [Algebra.IsQuadraticExtension K L'] {ξ' : L'ˣ →* ℂˣ}

/-- **An isomorphism with a tame datum intertwines the strata.** If $\pi_D \cong \pi_{D'}$, then some $y$ intertwines $\psi_\alpha$ with $\psi_{\alpha'}$. -/
theorem exists_intertwinesPsi_of_iso (D : EvenDatum K L ξ) (D' : TameDatum K L' ξ')
    (e : D.rep.Iso D'.rep) :
    ∃ y, IntertwinesPsi K D.ψ D'.ψ D.A D'.A D.n (level D'.ξ₀)
      (Algebra.leftMulMatrix D.v D.α) (Algebra.leftMulMatrix D'.v D'.α) y := by
  have := nontrivial_of_isIrreducible D.Λ₀
  obtain ⟨y, T, hT, hyT⟩ := exists_intertwining_of_iso_cInd (isOpen_jGroup D.hv _)
    D.theta.isOpen_ker (detChar K 2 D.χ) (isOpen_ker_detChar K 2 D.χ D.smooth) D'.Λ e
  obtain ⟨w, hw⟩ : ∃ w, T w ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hT (LinearMap.ext hc)
  refine ⟨y, fun x hx hdet hx' => ?_⟩
  have hxJ : x ∈ D.J := unitsFilt_le_jGroup D.hv _ (unitsFilt_anti (Nat.le_succ _) hx)
  have hx'' : y * x * y⁻¹ ∈ unitsFilt K D'.A ((level D'.ξ₀ + 1) / 2) :=
    D'.level_div_two_add_one ▸ hx'
  have hyJ : y * x * y⁻¹ ∈ D'.J := unitsFilt_le_jGroup D'.hv _ hx''
  have h := hyT ⟨x, hxJ⟩ hyJ w
  rw [D'.Λ_eq_psiAlphaFun hx'' (det_conj_eq_one hdet y) hyJ] at h
  have e2 := D.theta.apply_unitsFilt ⟨x, hx⟩
  change D.Λ₀ ⟨x, hxJ⟩ = _ at e2
  rw [e2, LinearMap.smul_apply, one_apply_eq_self, map_smul, smul_eq_mul] at h
  change ((detChar K 2 D.χ x : ℂˣ) : ℂ) * _ = _ at h
  rw [detChar_eq_one_of_det_eq_one _ hdet, Units.val_one, one_mul] at h
  exact (mul_right_cancel₀ hw h).symm

/-- **The representation of an even datum is not the representation of a tame datum** (BH §15.7). -/
theorem not_iso_tameDatum (D : EvenDatum K L ξ) (D' : TameDatum K L' ξ') : ¬ D.rep.Iso D'.rep := by
  intro e
  obtain ⟨y, hy⟩ := D.exists_intertwinesPsi_of_iso D' e
  have hm := D.pos
  obtain ⟨-, hn, -⟩ := hy.A_eq_and_level_eq D.hψ D'.hψ D.hv D'.hv D.minElt D'.minElt D.hα D'.hα
    (by omega) D'.one_le_level
  obtain ⟨k, hk⟩ := D'.odd
  have := D.even
  omega

end EvenDatum

/-- **A class of even level is not the class of a tame datum** (BH §20.2). Let $P$ be a pair with a tamely ramified field that is not covered and not of level zero. A representation in the class `evenParam x₀ P` is not isomorphic to the representation of a tame datum. -/
theorem not_iso_tameDatum_of_mk_eq_evenParam (x₀ : IrrSmooth (GL (Fin 2) K)) {P : TamePair K}
    (ht : IsTameQuadratic K P.L) (hP : ¬ Covered K P)
    (h0 : ¬ P.IsLevelZero) (π : IrrRep (GL (Fin 2) K)) (hπ : IrrSmooth.mk π = evenParam x₀ P)
    (Q : TamePair K) (D : TameDatum K Q.L Q.ξ) : ¬ π.1.Iso D.rep := by
  have h := P.nonempty_evenDatum ht hP h0
  rw [evenParam_of_nonempty x₀ h, TamePair.mk_eq_evenClass_iff h h.some] at hπ
  exact fun e => h.some.not_iso_tameDatum D (hπ.symm.trans e)

end Langlands.LocalGL2
