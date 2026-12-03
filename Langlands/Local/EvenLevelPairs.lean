/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.EvenLevelTypes
import Langlands.Local.GL2TameTypes

/-!
# The supercuspidal representations of minimal pairs of even level

Let $L / K$ be quadratic, separable and tamely ramified, and let $\xi$ be a minimal character of $L^\times$ of even level $n \ge 2$. Then $L / K$ is unramified, and $\xi$ is compatible with a minimal element $\alpha \in L$ of level $n$ for the maximal chain order. The even level types of `Langlands.LocalGL2.exists_evenType_supercuspidal` give an irreducible supercuspidal representation of $GL_2(K)$ with central character $\xi|_{K^\times}$ (BH §19.3).

## Main results

* `Langlands.LocalGL2.IsMinimal.isUnramifiedExt_of_even`: a minimal character of even level lives on an unramified extension.
* `Langlands.LocalGL2.exists_evenPairRep`: the irreducible supercuspidal representation attached to $\xi$.

## Still open

* The independence of the choices, the twist and contragredient rules, and the injectivity of $\xi \mapsto \pi_\xi$ (BH §19 and §20).

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, §19.3.
-/

namespace Langlands.LocalGL2

open Langlands.WeilGroup Langlands.WeilGroup.FiniteExt ValuativeRel Matrix LocalGL1 ChainOrder
  SmoothRep

universe u

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]

/-- A minimal character of even level lives on an unramified extension: over a tamely and totally ramified extension the level of a minimal character is odd. -/
theorem IsMinimal.isUnramifiedExt_of_even [Algebra.IsSeparable K L] (ht : IsTameQuadratic K L)
    {ξ : Lˣ →* ℂˣ} (hξ : IsMinimal K L ξ) (heven : Even (level ξ)) : IsUnramifiedExt K L := by
  rcases isUnramifiedExt_or_isTotallyRamifiedExt (F := K) (E := L) with hu | hr
  · exact hu
  · exact absurd heven (Nat.not_even_iff_odd.2 (hξ.odd_level ht hr))

/-- **Minimal pairs of even level** (BH §19.3). Let $L/K$ be tamely ramified and separable, let $\psi$ be a character of $K$ of level one, and let $\xi$ be a minimal character of $L^\times$ of even level $n \ge 2$. There is an irreducible supercuspidal representation of $GL_2(K)$ with central character $\xi|_{K^\times}$: it is $c\text{-}\mathrm{Ind}_{J_\alpha}^{GL_2(K)} \Lambda$ for an even level type $\Lambda$. -/
theorem exists_evenPairRep [Algebra.IsSeparable K L] (ht : IsTameQuadratic K L) {ψ : AddChar K ℂ}
    (hψ : IsConductor ψ (-1)) {ξ : Lˣ →* ℂˣ} (hξ : IsMinimal K L ξ) (heven : Even (level ξ)) (hn : 1 ≤ level ξ) :
    ∃ π : SmoothRep (GL (Fin 2) K), π.IsIrreducible ∧ π.IsSupercuspidal (scalarGL K 2) ∧
      π.HasCentralChar (ξ.comp (Units.map (algebraMap K L).toMonoidHom)) := by
  obtain ⟨α, hα0, hord, hαξ⟩ := hξ.admissible.exists_alpha ht hψ hn
  have hcomp : IsCompatible ψ (level ξ) α ξ := fun y hy =>
    hαξ _ (mem_unitFilt.1 hy).2 y (by ring)
  have hu := hξ.isUnramifiedExt_of_even ht heven
  have hα := (isSimpleStratum_unramBasis hu hn hord
    (hξ.alpha_not_mem hu hψ hn (mem_ordBall_of_le hα0 hord.ge) hαξ)).mem
  have hmin := hξ.isMinimalElt_unram hu hψ hn hα0 hord hαξ
  have hn2 : 2 * (level ξ / 2) = level ξ := by
    obtain ⟨k, hk⟩ := heven
    omega
  have hm : 1 ≤ level ξ / 2 := by
    obtain ⟨k, hk⟩ := heven
    omega
  obtain ⟨W, _, _, Λ, hfd, hirr, -, hξF, hπ⟩ := exists_evenType_supercuspidal
    (isAdapted_unramBasis hu) ψ hψ hα ξ hcomp hmin hn2 hm
  refine ⟨cIndRep _ Λ, hπ.1, hπ.2, fun a f => ?_⟩
  exact (cIndRep.ρ_center (scalarGL_mem_center a) (scalarGL_mem_jGroup _ _ a) (hξF a) f).trans
    (Units.smul_def _ _).symm

end Langlands.LocalGL2
