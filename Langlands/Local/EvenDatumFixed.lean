/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.EvenLevelClass
import Langlands.Local.LevelZeroNotDatum

/-!
# The representations of even level are not of level zero

Let $D$ be an even datum, with representation $\pi_D$. This file shows that $\pi_D$ has no nonzero vector fixed by $U = U^1_{\mathfrak{M}} \cap SL_2(K)$. The representations of level zero have such a vector, so the class of a pair of even level is not the class of a pair of level zero (BH §15.8 and §20.2).

## Main results

* `Langlands.LocalGL2.EvenDatum.not_exists_mem_fixedVectors`: the representation of an even datum has no nonzero vector fixed by $U$.
* `Langlands.LocalGL2.TamePair.evenClass_ne_levelZeroClass`: the class of a pair of even level is not the class of a pair of level zero.

## Proof notes

Let $f \neq 0$ be fixed by $U$, and $f(g) = w \neq 0$. For $y \in J_\alpha$ with $g^{-1} y g \in U$ we get $\Lambda_0(y) w = w$. On the elements of determinant $1$ of $U^{m+1}_{\mathfrak{A}}$, $n = 2m$, the type acts by the scalar $\psi_\alpha$. So $\psi_\alpha(g x g^{-1}) = 1$ for each $x \in U^{k_0}_{\mathfrak{A}}$ of determinant $1$ with $g x g^{-1} \in U^{m+1}_{\mathfrak{A}}$, where $k_0 = 1$ for the maximal order and $k_0 = 2$ for the Iwahori order. Then `Langlands.LocalGL2.eq_and_mem_normalizer_of_forall_psiAlphaFun` forces $k_0 = n + 1$, against $n \ge 2$.

## Still open

* The injectivity on the pairs of even level and the exhaustion (BH §15.5, §15.8 and §20.2).

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, §15.8 and §20.2.
-/

namespace Langlands.LocalGL2

open Langlands.WeilGroup Langlands.WeilGroup.FiniteExt ValuativeRel LocalGL1 SmoothRep ChainOrder

universe u

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

namespace EvenDatum

variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
  {ξ : Lˣ →* ℂˣ}

/-- **The test condition.** Let $f$ be fixed by $U = U^1_{\mathfrak{M}} \cap SL_2(K)$ in $c\text{-}\mathrm{Ind}_{J_\alpha}^{GL_2(K)} \Lambda_0$. If $y \in J_\alpha$ and $g^{-1} y g \in U$, then $\Lambda_0(y)$ fixes $f(g)$. -/
theorem apply_toFun_eq_of_mem_fixedVectors (D : EvenDatum K L ξ) {f : D.indRep.V}
    (hf : f ∈ fixedVectors D.indRep.ρ (unitsFiltSL K)) (g : GL (Fin 2) K) (y : D.J)
    (hy : g⁻¹ * y * g ∈ unitsFiltSL K) :
    D.Λ₀ y (cIndRep.toFun f g) = cIndRep.toFun f g := by
  rw [← cIndRep.toFun_mul_left]
  have h := congrArg (fun v => cIndRep.toFun v g) (hf _ hy)
  simp only [cIndRep.toFun_ρ] at h
  rw [← h]
  congr 1
  group

/-- **The representation of an even datum has no nonzero vector fixed by $U$**, for $U = U^1_{\mathfrak{M}} \cap SL_2(K)$ (BH §15.8). -/
theorem not_exists_mem_fixedVectors (D : EvenDatum K L ξ) :
    ¬ ∃ f : D.rep.V, f ≠ 0 ∧ f ∈ fixedVectors D.rep.ρ (unitsFiltSL K) := by
  rintro ⟨f, hf0, hf⟩
  have hf' : f ∈ fixedVectors D.indRep.ρ (unitsFiltSL K) := by
    intro u hu
    have h := hf u hu
    change ((detChar K 2 D.χ u : ℂˣ) : ℂ) • D.indRep.ρ u f = f at h
    rwa [detChar_eq_one_of_det_eq_one _ (mem_unitsFiltSL.1 hu).2, Units.val_one,
      one_smul] at h
  obtain ⟨g, hg⟩ : ∃ g, cIndRep.toFun (show D.indRep.V from f) g ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hf0 (cIndRep.ext fun x => (hc x).trans (cIndRep.toFun_zero x).symm)
  have hn := D.even
  have hm := D.pos
  have H : ∀ {k₀ : ℕ}, unitsFilt K D.A k₀ ≤ unitsFilt K maximal 1 →
      ∀ x ∈ unitsFilt K D.A k₀, Matrix.GeneralLinearGroup.det x = 1 →
        g * x * g⁻¹ ∈ unitsFilt K D.A (D.n / 2 + 1) →
          psiAlphaFun K D.ψ (Algebra.leftMulMatrix D.v D.α) (g * x * g⁻¹) = 1 := by
    intro k₀ hk x hx hdet hx'
    have hJ : g * x * g⁻¹ ∈ D.J :=
      unitsFilt_le_jGroup D.hv _ (unitsFilt_anti (Nat.le_succ _) hx')
    have hU : g⁻¹ * (g * x * g⁻¹) * g ∈ unitsFiltSL K := by
      rw [show g⁻¹ * (g * x * g⁻¹) * g = x by group]
      exact mem_unitsFiltSL.2 ⟨hk hx, hdet⟩
    have e := D.apply_toFun_eq_of_mem_fixedVectors hf' g ⟨_, hJ⟩ hU
    have e2 := D.theta.apply_unitsFilt ⟨_, hx'⟩
    change D.Λ₀ ⟨_, hJ⟩ = _ at e2
    rw [e2, LinearMap.smul_apply, one_apply_eq_self] at e
    have e3 : ((psiAlpha K D.ψ D.hψ D.A D.n (Algebra.leftMulMatrix D.v D.α) D.hα
        ⟨_, hx'⟩ : ℂ) - 1) • cIndRep.toFun (show D.indRep.V from f) g = 0 := by
      rw [sub_smul, e, one_smul, sub_self]
    have := sub_eq_zero.1 ((smul_eq_zero.1 e3).resolve_right hg)
    exact this
  cases hA : D.A with
  | maximal =>
    obtain ⟨hk, -⟩ := eq_and_mem_normalizer_of_forall_psiAlphaFun D.ψ D.hψ D.hv D.minElt
      (m := D.n / 2 + 1) (k₀ := 1) (by omega) (by omega) le_rfl (by omega) (H (by rw [hA]))
    omega
  | iwahori =>
    obtain ⟨hk, -⟩ := eq_and_mem_normalizer_of_forall_psiAlphaFun D.ψ D.hψ D.hv D.minElt
      (m := D.n / 2 + 1) (k₀ := 2) (by omega) (by omega) (by omega) (by omega)
      (H (by rw [hA]; exact unitsFilt_iwahori_le_maximal (F := K) (k := 1) le_rfl))
    omega

/-- **The representation of a pair of level zero is not the representation of an even datum.** -/
theorem not_iso_of_isLevelZero (D : EvenDatum K L ξ) {P : TamePair K} (hP : P.IsLevelZero) :
    ¬ (P.levelZeroSCRep hP).Iso D.rep := by
  intro hiso
  obtain ⟨f, hf0, hf⟩ := exists_ne_zero_mem_fixedVectors_levelZeroTwistRep hP.1 P.ξ
    hP.2.choose_spec.1 hP.2.choose_spec.2
  exact D.not_exists_mem_fixedVectors (hiso.exists_ne_zero_mem_fixedVectors hf0 hf)

end EvenDatum

namespace TamePair

/-- **The class of a pair of even level is not of level zero** (BH §15.8 and §20.2). -/
theorem evenClass_ne_levelZeroClass (h2 : (2 : 𝓀[K]) ≠ 0) {P Q : TamePair K}
    (hP : P.IsLevelZero) (h : Nonempty (EvenDatum K Q.L Q.ξ)) :
    Q.evenClass h ≠ P.levelZeroClass hP := by
  intro e
  refine h.some.not_iso_of_isLevelZero hP ?_
  exact (Q.mk_eq_evenClass_iff h2 h h.some
    ⟨P.levelZeroSCRep hP, (P.levelZeroSCRep_props hP).1, (P.levelZeroSCRep_props hP).2.1⟩).1
    e.symm

end TamePair

end Langlands.LocalGL2
