/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.EvenLevelExtension
import Langlands.Local.IntertwiningNormalizer
import Langlands.Local.CIndRep

/-!
# Supercuspidal representations from types of even level

Let $\alpha$ be a minimal element of even level $n = 2m \ge 2$, and let $\Lambda$ be a finite-dimensional irreducible representation of $J_\alpha = E^\times U^m_{\mathfrak{A}}$ on which each $g \in H^1$ acts by the type character $\theta(g)$. This file proves that $c\text{-}\mathrm{Ind}_{J_\alpha}^{GL_2(F)} \Lambda$ is irreducible and supercuspidal (BH §15.1 and §15.6).

## Main results

* `Langlands.LocalGL2.isOpen_ker_of_typeChar`: such a $\Lambda$ has open kernel.
* `Langlands.LocalGL2.mem_jGroup_of_intertwinesRep`: each element that intertwines $\Lambda$ lies in $J_\alpha$.
* `Langlands.LocalGL2.isIrreducible_isSupercuspidal_evenType`: $c\text{-}\mathrm{Ind}_{J_\alpha}^{GL_2(F)} \Lambda$ is irreducible and supercuspidal.
* `Langlands.LocalGL2.exists_evenType_supercuspidal`: such a $\Lambda$ exists, so the even level gives irreducible supercuspidal representations with central character $\xi|_{F^\times}$.

## Proof notes

The group $U^{m+1}_{\mathfrak{A}}$ lies in $H^1$, and there $\theta$ is $\psi_\alpha$. So a nonzero operator $T$ with $T \Lambda(x) = \Lambda(g x g^{-1}) T$ gives $\psi_\alpha(x) T = \psi_\alpha(g x g^{-1}) T$ on $U^{m+1}_{\mathfrak{A}} \cap g^{-1} U^{m+1}_{\mathfrak{A}} g$. Hence $g$ intertwines $\psi_\alpha$, and $g \in J_\alpha$ by `Langlands.LocalGL2.intertwines_psiAlpha_iff_mem_jGroup`. The rest is the compact induction criterion `Langlands.LocalGL2.isIrreducible_isSupercuspidal_cIndRep`.

## Still open

* The bijection between minimal pairs of even level and these representations (BH §19 and §20).

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, §15.1, §15.6 and §19.
-/

namespace Langlands.LocalGL2

universe u v

open LocalGL1 ValuativeRel Matrix SmoothRep

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]
variable {A : ChainOrder} {v : Module.Basis (Fin 2) F E}
variable (hv : IsAdapted A v) (ψ : AddChar F ℂ) (hψ : IsConductor ψ (-1)) {n : ℕ} {α : E}
  (hαA : Algebra.leftMulMatrix v α ∈ radPow F A (-n)) (ξ : Eˣ →* ℂˣ) (hξ : IsCompatible ψ n α ξ)
variable {W : Type u} [AddCommGroup W] [Module ℂ W]

/-- The condition that $\Lambda$ acts on $H^1 = J_\alpha^{m+1} \cap U^1_{\mathfrak{A}}$ by the type character $\theta$. -/
def IsThetaScalar (Λ : Representation ℂ (jGroup v hv (n / 2)) W) : Prop :=
  ∀ (g : jGroup v hv (n / 2)) (hg : (g : GL (Fin 2) F) ∈ jGroup v hv (n / 2 + 1)),
    (g : GL (Fin 2) F) ∈ unitsFilt F A 1 → Λ g = (typeChar hv ψ hψ n α hαA ξ hξ ⟨g, hg⟩ : ℂ) • 1

variable {hv ψ hψ hαA ξ hξ}

/-- On $U^{m+1}_{\mathfrak{A}}$ a $\theta$-scalar representation acts by $\psi_\alpha$. -/
theorem IsThetaScalar.apply_unitsFilt {Λ : Representation ℂ (jGroup v hv (n / 2)) W}
    (hΛ : IsThetaScalar hv ψ hψ hαA ξ hξ Λ) (x : unitsFilt F A (n / 2 + 1)) :
    Λ ⟨x, unitsFilt_le_jGroup hv _ (unitsFilt_anti (Nat.le_succ _) x.2)⟩ =
      (psiAlpha F ψ hψ A n (Algebra.leftMulMatrix v α) hαA x : ℂ) • 1 := by
  rw [hΛ _ (unitsFilt_le_jGroup hv _ x.2) (unitsFilt_anti (by omega) x.2)]
  rw [← typeChar_apply_unitsFilt hv ψ hψ n α hαA ξ hξ x]

/-- **Open kernel.** A $\theta$-scalar representation is trivial on $U^{n+1}_{\mathfrak{A}}$, so its kernel is open. -/
theorem IsThetaScalar.isOpen_ker {Λ : Representation ℂ (jGroup v hv (n / 2)) W}
    (hΛ : IsThetaScalar hv ψ hψ hαA ξ hξ Λ) : IsOpen (Λ.ker : Set (jGroup v hv (n / 2))) := by
  refine Subgroup.isOpen_mono (H₁ := (unitsFilt F A (n + 1)).subgroupOf (jGroup v hv (n / 2)))
    ?_ ?_
  · intro g hg
    rw [Subgroup.mem_subgroupOf] at hg
    have hg' : (g : GL (Fin 2) F) ∈ unitsFilt F A (n / 2 + 1) := unitsFilt_anti (by omega) hg
    rw [MonoidHom.mem_ker]
    have h1 := hΛ.apply_unitsFilt ⟨g, hg'⟩
    rw [psiAlpha_eq_one ψ hψ A n _ hαA ⟨g, hg'⟩ hg, one_smul] at h1
    exact h1
  · rw [Subgroup.coe_subgroupOf]
    exact (isOpen_unitsFilt A (n + 1)).preimage continuous_subtype_val

variable [Algebra.IsQuadraticExtension F E]

/-- **The intertwining of an even level type** (BH §15.1 and §15.6). If $g \in GL_2(F)$ intertwines a $\theta$-scalar representation $\Lambda$ of $J_\alpha$, then $g \in J_\alpha$. -/
theorem IsThetaScalar.mem_jGroup_of_intertwinesRep {Λ : Representation ℂ (jGroup v hv (n / 2)) W}
    (hΛ : IsThetaScalar hv ψ hψ hαA ξ hξ Λ) (hα : IsMinimalElt F n α) (hn : 2 * (n / 2) = n)
    (hm : 1 ≤ n / 2) {g : GL (Fin 2) F} (hg : IntertwinesRep (jGroup v hv (n / 2)) Λ g) :
    g ∈ jGroup v hv (n / 2) := by
  obtain ⟨T, hT0, hT⟩ := hg
  have hI : Intertwines (unitsFilt F A (n / 2 + 1)) (psiAlphaUnits ψ hψ n α hαA) g := by
    intro x hx
    apply Units.ext
    rw [coe_psiAlphaUnits, coe_psiAlphaUnits]
    have hxJ : (x : GL (Fin 2) F) ∈ jGroup v hv (n / 2) :=
      unitsFilt_le_jGroup hv _ (unitsFilt_anti (Nat.le_succ _) x.2)
    have hgxJ : g * x * g⁻¹ ∈ jGroup v hv (n / 2) :=
      unitsFilt_le_jGroup hv _ (unitsFilt_anti (Nat.le_succ _) hx)
    have e := hT ⟨x, hxJ⟩ hgxJ
    rw [hΛ.apply_unitsFilt x, hΛ.apply_unitsFilt ⟨_, hx⟩] at e
    by_contra hne
    apply hT0
    have e2 : ((psiAlpha F ψ hψ A n (Algebra.leftMulMatrix v α) hαA x : ℂ) -
        psiAlpha F ψ hψ A n (Algebra.leftMulMatrix v α) hαA ⟨_, hx⟩) • T = 0 := by
      rw [sub_smul]
      refine sub_eq_zero.2 (LinearMap.ext fun w => ?_)
      have := LinearMap.congr_fun e w
      simpa using this
    exact (smul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 (Ne.symm hne))
  have h := (intertwines_psiAlpha_iff_mem_jGroup ψ hψ hαA hv hα (by omega) g).1 hI
  rwa [show (n + 1) / 2 = n / 2 by omega] at h

/-- **Even level types give supercuspidal representations** (BH §15.6 and 11.4). Let $\alpha$ be minimal of even level $n \ge 2$ and $\Lambda$ a finite-dimensional irreducible representation of $J_\alpha$ which is $\theta$-scalar on $H^1$. Then $c\text{-}\mathrm{Ind}_{J_\alpha}^{GL_2(F)} \Lambda$ is irreducible and supercuspidal. -/
theorem isIrreducible_isSupercuspidal_evenType [FiniteDimensional ℂ W]
    {Λ : Representation ℂ (jGroup v hv (n / 2)) W} [Λ.IsIrreducible]
    (hΛ : IsThetaScalar hv ψ hψ hαA ξ hξ Λ) (hα : IsMinimalElt F n α) (hn : 2 * (n / 2) = n)
    (hm : 1 ≤ n / 2) :
    (cIndRep (jGroup v hv (n / 2)) Λ).IsIrreducible ∧
      (cIndRep (jGroup v hv (n / 2)) Λ).IsSupercuspidal (scalarGL F 2) :=
  isIrreducible_isSupercuspidal_cIndRep (isOpen_jGroup hv _) hΛ.isOpen_ker
    (isCompactModCenter_jGroup hv _) fun _ hg => hΛ.mem_jGroup_of_intertwinesRep hα hn hm hg

variable (hv ψ hψ hαA ξ hξ)

/-- **Supercuspidal representations of even level** (BH §15.6 and §19.3). Let $\alpha$ be minimal of even level $n \ge 2$ and $\xi$ compatible with $\alpha$. There is a finite-dimensional irreducible representation $\Lambda$ of $J_\alpha$, $\theta$-scalar on $H^1$ and $\xi$-scalar on $F^\times$, such that $c\text{-}\mathrm{Ind}_{J_\alpha}^{GL_2(F)} \Lambda$ is irreducible and supercuspidal. -/
theorem exists_evenType_supercuspidal (hα : IsMinimalElt F n α) (hn : 2 * (n / 2) = n)
    (hm : 1 ≤ n / 2) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module ℂ W)
      (Λ : Representation ℂ (jGroup v hv (n / 2)) W),
      FiniteDimensional ℂ W ∧ Λ.IsIrreducible ∧ IsThetaScalar hv ψ hψ hαA ξ hξ Λ ∧
      (∀ c : Fˣ, Λ ⟨Langlands.scalarGL F 2 c, scalarGL_mem_jGroup hv _ c⟩ =
        (ξ (Units.map (algebraMap F E).toMonoidHom c) : ℂ) • 1) ∧
      (cIndRep (jGroup v hv (n / 2)) Λ).IsIrreducible ∧
      (cIndRep (jGroup v hv (n / 2)) Λ).IsSupercuspidal (scalarGL F 2) := by
  obtain ⟨W, _, _, Λ, hfd, hirr, -, hθ, hξF, -⟩ := exists_evenType hv ψ hψ hαA ξ hξ hα hn hm
  exact ⟨W, _, _, Λ, hfd, hirr, hθ, hξF, isIrreducible_isSupercuspidal_evenType hθ hα hn hm⟩

end Langlands.LocalGL2
