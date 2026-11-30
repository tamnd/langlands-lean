/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.LevelZeroInjective
import Langlands.Local.LevelZeroUncovered

/-!
# Distinct pairs of level zero give distinct representations

Let $L/K$ be unramified quadratic. This file shows that the representations $\pi_\xi$ of the pairs of level zero separate the isomorphism classes of pairs (Bushnell and Henniart, The local Langlands conjecture for GL(2), 20.2 at level zero).

The proof has three steps.

1. A twist $\pi_\xi \otimes \varphi \circ \det \cong \pi_{\xi'}$ forces $\varphi$ to be trivial on $U^1_K$. The element $\mathrm{diag}(u, 1)$ with $u \in U^1_K$ acts trivially on both types, and an intertwining element lies in $J_0 = K^\times GL_2(\mathcal{O}_K)$.
2. An isomorphism $\pi_\xi \cong \pi_{\xi'}$ restricts to an isomorphism of the cuspidal representations of $GL_2(k_K)$. So the residual characters are equal or Frobenius conjugate.
3. A character of $L^\times$ trivial on $U^1_L$ is determined by its residual character and its restriction to $K^\times$.

## Main results

* `Langlands.LocalGL2.trivial_one_of_levelZeroSC_twist_iso`: step 1.
* `Langlands.LocalGL2.eq_of_residueChar_eq`: step 3.
* `Langlands.LocalGL2.exists_algEquiv_of_levelZeroSC_iso`: an isomorphism $\pi_\xi \cong \pi_{\xi'}$ gives $\xi' = \xi \circ \tau$ for a $K$-automorphism $\tau$ of $L$.
* `Langlands.LocalGL2.TamePair.iso_of_levelZeroClass_eq`: pairs of level zero with the same class are isomorphic.
-/

namespace Langlands.LocalGL2

open GL2 LocalGL1 ValuativeRel WeilGroup FiniteExt SmoothRep

universe u

section Diag

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- A unit of $\mathcal{O}_K$ has valuation $1$. -/
theorem valuation_eq_one_of_mem_unitFilt_zero {u : Kˣ} (hu : u ∈ unitFilt K 0) :
    valuation K (u : K) = 1 := by
  have h1 : valuation K (u : K) ≤ 1 := mem_integer_of_mem_unitFilt_zero hu
  have h2 : valuation K ((u⁻¹ : Kˣ) : K) ≤ 1 := inv_mem_integer_of_mem_unitFilt_zero hu
  rw [Units.val_inv_eq_inv_val, map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ ((Valuation.pos_iff _).2 u.ne_zero)).1 h2)

/-- For a unit $u$ of $\mathcal{O}_K$, the matrix $\mathrm{diag}(u, 1)$ lies in $GL_2(\mathcal{O}_K)$. -/
theorem diag_mem_maxCompact {u : Kˣ} (hu : u ∈ unitFilt K 0) :
    ((diagTorusHom (u, 1) : torus K) : GL (Fin 2) K) ∈ maxCompact K :=
  diagTorusHom_mem_maxCompact (valuation_eq_one_of_mem_unitFilt_zero hu) (by simp)

/-- For $u \in U^1_K$, the reduction of $\mathrm{diag}(u, 1)$ is the identity. -/
theorem redGL_diag_eq_one {u : Kˣ} (hu : u ∈ unitFilt K 1) :
    redGL K ⟨_, diag_mem_maxCompact (unitFilt_anti (Nat.zero_le 1) hu)⟩ = 1 := by
  have h0 : u ∈ unitFilt K 0 := unitFilt_anti (Nat.zero_le 1) hu
  have hr : IsLocalRing.residue 𝒪[K] ⟨(u : K), mem_integer_of_mem_unitFilt_zero h0⟩ = 1 := by
    rw [← val_residueUnits ⟨u, h0⟩, (residueUnits_eq_one_iff ⟨u, h0⟩).2 hu, Units.val_one]
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [redGL_apply]
  fin_cases i <;> fin_cases j
  · exact hr
  · change IsLocalRing.residue 𝒪[K] (0 : 𝒪[K]) = 0
    exact map_zero _
  · change IsLocalRing.residue 𝒪[K] (0 : 𝒪[K]) = 0
    exact map_zero _
  · change IsLocalRing.residue 𝒪[K] (1 : 𝒪[K]) = 1
    exact map_one _

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The character $\varphi \circ \det$ takes the value $\varphi(u)$ at $\mathrm{diag}(u, 1)$. -/
theorem detChar_diag (φ : Kˣ →* ℂˣ) (u : Kˣ) :
    detChar K 2 φ ((diagTorusHom (u, 1) : torus K) : GL (Fin 2) K) = φ u := by
  refine congrArg φ (Units.ext ?_)
  change Matrix.det !![(u : K), 0; 0, ((1 : Kˣ) : K)] = u
  simp [Matrix.det_fin_two]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The character $\varphi \circ \det$ is trivial on $n(b)$. -/
theorem detChar_unip (φ : Kˣ →* ℂˣ) (b : K) : detChar K 2 φ (unip b) = 1 := by
  refine (congrArg φ (Units.ext ?_)).trans (map_one φ)
  change Matrix.det !![(1 : K), b; 0, 1] = 1
  simp [Matrix.det_fin_two]

end Diag

section Inflation

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {W : Type u} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (GL (Fin 2) 𝓀[K]) W}
  {ω : Kˣ →* ℂˣ} {hω : ∀ (z : Kˣ) (hz : scalarGL K 2 z ∈ maxCompact K),
    σ (redGL K ⟨scalarGL K 2 z, hz⟩) = (ω z : ℂ) • 1}

/-- The inflation is trivial on the $n(b)$ with $v(b) < 1$. -/
theorem levelZeroRep_unip_of_lt (b : K) (hb : valuation K b < 1) :
    levelZeroRep σ ω hω
      ⟨unip b, le_sup_right (a := (scalarGL K 2).range) (unip_mem_maxCompact hb.le)⟩ = 1 := by
  rw [levelZeroRep_of_mem ⟨unip b, unip_mem_maxCompact hb.le⟩, redGL_unip_of_lt hb, map_one]

/-- The inflation of a cuspidal representation has no nonzero vector fixed by all $n(b)$ with $v(b) \le 1$. -/
theorem levelZeroRep_cusp (hcusp : ∀ w : W, (∀ c : 𝓀[K], σ (unip c) w = w) → w = 0) (w : W)
    (hw : ∀ (b : K) (hb : valuation K b ≤ 1),
      levelZeroRep σ ω hω ⟨unip b, le_sup_right (a := (scalarGL K 2).range)
        (unip_mem_maxCompact hb)⟩ w = w) : w = 0 := by
  refine hcusp w fun c => ?_
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective c
  have := hw x.1 x.2
  rwa [levelZeroRep_of_mem ⟨unip x.1, unip_mem_maxCompact x.2⟩, redGL_unip x.2] at this

/-- The inflation is trivial on $\mathrm{diag}(u, 1)$ for $u \in U^1_K$. -/
theorem levelZeroRep_diag {u : Kˣ} (hu : u ∈ unitFilt K 1) :
    levelZeroRep σ ω hω ⟨_, le_sup_right (a := (scalarGL K 2).range)
      (diag_mem_maxCompact (unitFilt_anti (Nat.zero_le 1) hu))⟩ = 1 := by
  rw [levelZeroRep_of_mem ⟨_, diag_mem_maxCompact (unitFilt_anti (Nat.zero_le 1) hu)⟩,
    redGL_diag_eq_one hu, map_one]

end Inflation

section Twist

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {W W' : Type u} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- **Twists between level zero types.** Let $\Lambda$ and $\Lambda'$ be representations of $J_0 = K^\times GL_2(\mathcal{O}_K)$ as in `Langlands.LocalGL2.exists_equiv_of_cIndRep_iso_levelZero`. Let $\theta$ be a smooth character of $GL_2(K)$ trivial on each $n(b)$, and let $k \in J_0$ act trivially in $\Lambda$ and in $\Lambda'$. If $(c\text{-}\mathrm{Ind}\, \Lambda) \otimes \theta \cong c\text{-}\mathrm{Ind}\, \Lambda'$, then $\theta(k) = 1$. -/
theorem eq_one_of_cIndRep_twist_iso [Nontrivial W] {Λ : Representation ℂ (levelZeroJ K) W}
    {Λ' : Representation ℂ (levelZeroJ K) W'} (hΛ : IsOpen (Λ.ker : Set (levelZeroJ K)))
    (h1 : ∀ (b : K) (hb : valuation K b < 1),
      Λ ⟨unip b, le_sup_right (a := (scalarGL K 2).range) (unip_mem_maxCompact hb.le)⟩ = 1)
    (hcusp : ∀ w : W', (∀ (b : K) (hb : valuation K b ≤ 1),
      Λ' ⟨unip b, le_sup_right (a := (scalarGL K 2).range) (unip_mem_maxCompact hb)⟩ w = w) →
        w = 0)
    {θ : GL (Fin 2) K →* ℂˣ} (hθ : IsOpen (θ.ker : Set (GL (Fin 2) K)))
    (hθ1 : ∀ b : K, θ (unip b) = 1) {k : GL (Fin 2) K} (hk : k ∈ levelZeroJ K)
    (hΛk : Λ ⟨k, hk⟩ = 1) (hΛ'k : Λ' ⟨k, hk⟩ = 1)
    (h : ((cIndRep (levelZeroJ K) Λ).twist θ hθ).Iso (cIndRep (levelZeroJ K) Λ')) : θ k = 1 := by
  set Λt := twistRepr Λ (θ.comp (levelZeroJ K).subtype) with hΛt
  have hθJ : IsOpen ((θ.comp (levelZeroJ K).subtype).ker : Set (levelZeroJ K)) :=
    hθ.preimage continuous_subtype_val
  have h1t : ∀ (b : K) (hb : valuation K b < 1),
      Λt ⟨unip b, le_sup_right (a := (scalarGL K 2).range) (unip_mem_maxCompact hb.le)⟩ = 1 := by
    intro b hb
    refine LinearMap.ext fun w => ?_
    rw [hΛt, twistRepr_apply, h1 b hb, MonoidHom.comp_apply, Subgroup.coe_subtype, hθ1,
      Units.val_one, one_smul]
  obtain ⟨g, T, hT0, hT⟩ := exists_intertwinesRep₂_of_iso isOpen_levelZeroJ
    (isOpen_ker_twistRepr hΛ hθJ) ((cIndRep_twistRepr_iso θ hθ).trans h)
  have hg := mem_of_intertwinesRep₂_levelZero le_sup_right le_sup_left h1t hcusp g ⟨T, hT0, hT⟩
  have hc : g * k * g⁻¹ ∈ levelZeroJ K :=
    (levelZeroJ K).mul_mem ((levelZeroJ K).mul_mem hg hk) ((levelZeroJ K).inv_mem hg)
  have hΛ'c : Λ' ⟨g * k * g⁻¹, hc⟩ = 1 := by
    rw [show (⟨g * k * g⁻¹, hc⟩ : levelZeroJ K) = ⟨g, hg⟩ * ⟨k, hk⟩ * ⟨g, hg⟩⁻¹ from rfl,
      map_mul, map_mul, hΛ'k, mul_one, ← map_mul, mul_inv_cancel, map_one]
  by_contra hne
  have hne' : (θ k : ℂ) - 1 ≠ 0 := sub_ne_zero.2 fun he => hne (Units.ext he)
  refine hT0 (LinearMap.ext fun w => ?_)
  have e := LinearMap.congr_fun (hT ⟨k, hk⟩ hc) w
  rw [hΛ'c, LinearMap.comp_apply, LinearMap.comp_apply, twistRepr_apply, hΛk,
    MonoidHom.comp_apply, Subgroup.coe_subtype, one_apply_eq_self, one_apply_eq_self,
    map_smul] at e
  have e' : ((θ k : ℂ) - 1) • T w = 0 := by
    rw [sub_smul, one_smul]
    exact sub_eq_zero.2 e
  exact (smul_eq_zero.1 e').resolve_left hne'

end Twist

section Pair

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
  [Algebra.IsSeparable K L]

omit [Algebra.IsSeparable K L] in
/-- **A character trivial on $U^1_L$ is determined by its residual character and its restriction to $K^\times$**, for $L/K$ unramified. Each $x \in L^\times$ is $u \varpi^n$ with $u \in U^0_L$ and $\varpi$ a uniformizer of $K$. -/
theorem eq_of_residueChar_eq (hu : IsUnramifiedExt K L) {ξ ξ' : Lˣ →* ℂˣ}
    (h1 : unitFilt L 1 ≤ ξ.ker) (h1' : unitFilt L 1 ≤ ξ'.ker)
    (hK : ξ.comp (Units.map (algebraMap K L).toMonoidHom) =
      ξ'.comp (Units.map (algebraMap K L).toMonoidHom))
    (hr : residueChar ξ h1 = residueChar ξ' h1') : ξ = ξ' := by
  set ϖ : Lˣ := Units.map (algebraMap K L).toMonoidHom (unif K) with hϖdef
  have hϖ : ord L (ϖ : L) = 1 := by
    change ord L (algebraMap K L (unif K : K)) = 1
    rw [hu, ord_unif]
  have hϖ' : ξ ϖ = ξ' ϖ := DFunLike.congr_fun hK (unif K)
  refine MonoidHom.ext fun x => ?_
  set n := ord L (x : L)
  have hx0 : x * ϖ ^ (-n) ∈ unitFilt L 0 := by
    rw [mem_unitFilt_zero_iff, Units.val_mul, Units.val_zpow_eq_zpow_val,
      ord_mul x.ne_zero (zpow_ne_zero _ ϖ.ne_zero), ord_zpow, hϖ]
    ring
  have e : ξ (x * ϖ ^ (-n)) = ξ' (x * ϖ ^ (-n)) := by
    have e1 := residueChar_residueUnits (ξ := ξ) h1 ⟨_, hx0⟩
    have e2 := residueChar_residueUnits (ξ := ξ') h1' ⟨_, hx0⟩
    rw [hr] at e1
    exact e1.symm.trans e2
  have hx : x = x * ϖ ^ (-n) * ϖ ^ n := by group
  rw [hx, map_mul ξ, map_mul ξ', e, map_zpow ξ, map_zpow ξ', hϖ']

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] in
/-- Twisting by a character of $K^\times$ is injective. -/
theorem twistChar_injective {ξ ξ' : Lˣ →* ℂˣ} {χ : Kˣ →* ℂˣ}
    (h : twistChar K L ξ χ = twistChar K L ξ' χ) : ξ = ξ' :=
  MonoidHom.ext fun x => mul_right_cancel (DFunLike.congr_fun h x)

section Finite

variable [Fintype 𝓀[K]] [DecidableEq 𝓀[K]] [Fintype 𝓀[L]] [DecidableEq 𝓀[L]]
  [Fact (Module.finrank 𝓀[K] 𝓀[L] = 2)]

/-- **Twists of level zero representations are tame.** If $\pi_\xi \otimes \varphi \circ \det \cong \pi_{\xi'}$, then $\varphi$ is trivial on $U^1_K$. -/
theorem trivial_one_of_levelZeroPairRep_twist_iso (hu : IsUnramifiedExt K L) {ξ ξ' : Lˣ →* ℂˣ}
    (h : IsLevelZeroMinimal ξ) (h' : IsLevelZeroMinimal ξ') {φ : Kˣ →* ℂˣ}
    (hφo : IsOpen ((detChar K 2 φ).ker : Set (GL (Fin 2) K)))
    (hiso : ((levelZeroPairRep hu h).twist (detChar K 2 φ) hφo).Iso (levelZeroPairRep hu h')) :
    unitFilt K 1 ≤ φ.ker := by
  intro u hu1
  have hk := le_sup_right (a := (scalarGL K 2).range)
    (diag_mem_maxCompact (unitFilt_anti (Nat.zero_le 1) hu1))
  have := eq_one_of_cIndRep_twist_iso isOpen_ker_levelZeroRep levelZeroRep_unip_of_lt
    (levelZeroRep_cusp fun w hw => FiniteGL2.cuspidalRep_cuspidal _ w hw) hφo (detChar_unip φ)
    hk (levelZeroRep_diag hu1) (levelZeroRep_diag hu1) hiso
  rwa [detChar_diag] at this

/-- An isomorphism $\pi_\xi \cong \pi_{\xi'}$ gives equal or Frobenius conjugate residual characters. -/
theorem residueChar_eq_or_of_levelZeroPairRep_iso (hu : IsUnramifiedExt K L) {ξ ξ' : Lˣ →* ℂˣ}
    (h : IsLevelZeroMinimal ξ) (h' : IsLevelZeroMinimal ξ')
    (hiso : (levelZeroPairRep hu h).Iso (levelZeroPairRep hu h')) :
    residueChar ξ' h'.trivial_one = residueChar ξ h.trivial_one ∨
      residueChar ξ' h'.trivial_one =
        (residueChar ξ h.trivial_one).comp (FiniteGL2.frobUnits 𝓀[K] 𝓀[L]) := by
  have : (levelZeroRep (levelZeroCusp hu h) _ (levelZeroCusp_scalar hu h)).IsIrreducible :=
    isIrreducible_levelZeroRep
  have : (levelZeroRep (levelZeroCusp hu h') _ (levelZeroCusp_scalar hu h')).IsIrreducible :=
    isIrreducible_levelZeroRep
  obtain ⟨e, he⟩ := exists_equiv_of_cIndRep_iso_levelZero
    (Λ := levelZeroRep (levelZeroCusp hu h) _ (levelZeroCusp_scalar hu h))
    (Λ' := levelZeroRep (levelZeroCusp hu h') _ (levelZeroCusp_scalar hu h')) isOpen_ker_levelZeroRep
    levelZeroRep_unip_of_lt (levelZeroRep_cusp fun w hw => FiniteGL2.cuspidalRep_cuspidal _ w hw)
    hiso
  refine (FiniteGL2.cuspidalRep_equiv_iff (h.isRegular hu) (h'.isRegular hu)).1
    ⟨Representation.Equiv.mk e fun k => LinearMap.ext fun w => ?_⟩
  obtain ⟨k', rfl⟩ := redGL_surjective k
  have := he ⟨k', le_sup_right (a := (scalarGL K 2).range) k'.2⟩ w
  rw [levelZeroRep_of_mem, levelZeroRep_of_mem] at this
  exact this

end Finite

/-- **Twists of level zero representations are tame.** If $\pi_\xi \otimes \varphi \circ \det \cong \pi_{\xi'}$, then $\varphi$ is trivial on $U^1_K$. -/
theorem trivial_one_of_levelZeroSC_twist_iso (hu : IsUnramifiedExt K L) {ξ ξ' : Lˣ →* ℂˣ}
    (h : IsLevelZeroMinimal ξ) (h' : IsLevelZeroMinimal ξ') {φ : Kˣ →* ℂˣ}
    (hφo : IsOpen ((detChar K 2 φ).ker : Set (GL (Fin 2) K)))
    (hiso : ((levelZeroSC hu h).twist (detChar K 2 φ) hφo).Iso (levelZeroSC hu h')) :
    unitFilt K 1 ≤ φ.ker := by
  let := Fintype.ofFinite 𝓀[K]
  let := Fintype.ofFinite 𝓀[L]
  let := Classical.decEq 𝓀[K]
  let := Classical.decEq 𝓀[L]
  let : Fact (Module.finrank 𝓀[K] 𝓀[L] = 2) := ⟨finrank_residueField_eq_two L hu⟩
  exact trivial_one_of_levelZeroPairRep_twist_iso hu h h' hφo hiso

/-- **Isomorphic level zero representations** (BH 20.2, at level zero). If $\pi_\xi \cong \pi_{\xi'}$, then $\xi' = \xi \circ \tau$ for a $K$-automorphism $\tau$ of $L$. -/
theorem exists_algEquiv_of_levelZeroSC_iso (hu : IsUnramifiedExt K L) {ξ ξ' : Lˣ →* ℂˣ}
    (h : IsLevelZeroMinimal ξ) (h' : IsLevelZeroMinimal ξ')
    (hiso : (levelZeroSC hu h).Iso (levelZeroSC hu h')) :
    ∃ τ : L ≃ₐ[K] L, ξ' = ξ.comp (unitsMap τ) := by
  have := (levelZeroSC_props hu h).1.1
  have hK : ξ.comp (Units.map (algebraMap K L).toMonoidHom) =
      ξ'.comp (Units.map (algebraMap K L).toMonoidHom) :=
    eq_of_hasCentralChar (hasCentralChar_levelZeroSC hu h)
      ((hasCentralChar_levelZeroSC hu h').of_iso hiso)
  let := Fintype.ofFinite 𝓀[K]
  let := Fintype.ofFinite 𝓀[L]
  let := Classical.decEq 𝓀[K]
  let := Classical.decEq 𝓀[L]
  let : Fact (Module.finrank 𝓀[K] 𝓀[L] = 2) := ⟨finrank_residueField_eq_two L hu⟩
  rcases residueChar_eq_or_of_levelZeroPairRep_iso hu h h' hiso with hr | hr
  · exact ⟨AlgEquiv.refl, (eq_of_residueChar_eq hu h.trivial_one h'.trivial_one hK hr.symm).symm⟩
  · set τ := galConj K L
    have hτ := residueChar_comp_unitsMap τ h.trivial_one (h.comp_unitsMap τ).trivial_one
    rw [residueAlgEquiv_galConj Fact.out] at hτ
    have hKτ : (ξ.comp (unitsMap τ)).comp (Units.map (algebraMap K L).toMonoidHom) =
        ξ'.comp (Units.map (algebraMap K L).toMonoidHom) := by
      refine (MonoidHom.ext fun (z : Kˣ) => ?_).trans hK
      exact congrArg ξ (Units.ext (τ.commutes (z : K)))
    exact ⟨τ, (eq_of_residueChar_eq hu (h.comp_unitsMap τ).trivial_one h'.trivial_one hKτ
      (hτ.trans hr.symm)).symm⟩

end Pair

section Pairs

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
  [Algebra.IsSeparable K L]

/-- **Isomorphic twisted level zero representations.** If the representation of $(\xi, \chi)$ is isomorphic to the representation of $(\xi', \chi')$, then $\xi' = \xi \circ \tau$ for a $K$-automorphism $\tau$ of $L$. The character $\varphi = \chi' \chi^{-1}$ is trivial on $U^1_K$, so $\pi_{\xi \otimes \chi'_L} \cong \pi_{\xi' \otimes \chi'_L}$. -/
theorem exists_algEquiv_of_levelZeroTwistRep_iso (hu : IsUnramifiedExt K L) {ξ ξ' : Lˣ →* ℂˣ}
    {χ χ' : Kˣ →* ℂˣ} (hχ : IsSmoothChar K χ) (hχ' : IsSmoothChar K χ')
    (hm : IsLevelZeroMinimal (twistChar K L ξ χ)) (hm' : IsLevelZeroMinimal (twistChar K L ξ' χ'))
    (hiso : (levelZeroTwistRep hu ξ hχ hm).Iso (levelZeroTwistRep hu ξ' hχ' hm')) :
    ∃ τ : L ≃ₐ[K] L, ξ' = ξ.comp (unitsMap τ) := by
  have ho := isOpen_ker_detChar K 2 χ' hχ'
  have hφo := isOpen_ker_detChar K 2 _ (isSmoothChar_mul_inv hχ' hχ)
  have ho1 := isOpen_ker_detChar K 2 _ (isSmoothChar_inv hχ)
  have ho2 := isOpen_ker_detChar K 2 _ (isSmoothChar_inv hχ')
  have heq1 : detChar K 2 χ⁻¹ * detChar K 2 χ' = detChar K 2 (χ' * χ⁻¹) := by
    refine MonoidHom.ext fun g => ?_
    simp only [detChar, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.inv_apply]
    exact mul_comm _ _
  have heq2 : detChar K 2 χ'⁻¹ * detChar K 2 χ' = 1 := by
    refine MonoidHom.ext fun g => ?_
    simp only [detChar, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.inv_apply,
      MonoidHom.one_apply]
    exact inv_mul_cancel _
  have h1o : IsOpen ((1 : GL (Fin 2) K →* ℂˣ).ker : Set (GL (Fin 2) K)) := by
    rw [← heq2]
    exact isOpen_ker_mul ho2 ho
  have iso2 : ((levelZeroSC hu hm).twist (detChar K 2 (χ' * χ⁻¹)) hφo).Iso
      (levelZeroSC hu hm') := by
    refine ((levelZeroSC hu hm).twist_congr_iso _ (isOpen_ker_mul ho1 ho) hφo heq1).symm.trans ?_
    refine ((levelZeroSC hu hm).twist_twist_iso _ ho1 _ ho (isOpen_ker_mul ho1 ho)).symm.trans ?_
    refine (hiso.twist _ ho).trans ?_
    refine ((levelZeroSC hu hm').twist_twist_iso _ ho2 _ ho (isOpen_ker_mul ho2 ho)).trans ?_
    refine ((levelZeroSC hu hm').twist_congr_iso _ _ h1o heq2).trans ?_
    exact (levelZeroSC hu hm').twist_one_iso h1o
  have hφ := trivial_one_of_levelZeroSC_twist_iso hu hm hm' hφo iso2
  obtain ⟨τ, hτ⟩ := exists_algEquiv_of_levelZeroSC_iso hu (hm.twistChar hu hφ) hm'
    ((levelZeroSC_twistChar_iso hu hm hφ hφo).trans iso2)
  refine ⟨τ, twistChar_injective (χ := χ') ?_⟩
  rw [hτ, twistChar_twistChar_mul_inv, twistChar_comp_unitsMap_aut]

namespace TamePair

/-- **Pairs of level zero with the same class are isomorphic** (BH 20.2, at level zero). The fields agree, as $K$ has one unramified quadratic extension in $\bar K$. -/
theorem iso_of_levelZeroClass_eq {P Q : TamePair K} (hP : P.IsLevelZero) (hQ : Q.IsLevelZero)
    (he : P.levelZeroClass hP = Q.levelZeroClass hQ) : P.Iso Q := by
  obtain ⟨LP, ξP, admP⟩ := P
  obtain ⟨LQ, ξQ, admQ⟩ := Q
  have hL : LQ = LP := uniqueUnramifiedQuad_holds LQ LP hQ.1 hP.1
  subst hL
  have hiso : (levelZeroSCRep _ hP).Iso (levelZeroSCRep _ hQ) := mk_eq_mk_iff_iso.1 he
  obtain ⟨τ, hτ⟩ := exists_algEquiv_of_levelZeroTwistRep_iso hP.1 hP.2.choose_spec.1
    hQ.2.choose_spec.1 hP.2.choose_spec.2 hQ.2.choose_spec.2 hiso
  exact Iso.symm ⟨τ, hτ⟩

/-- **The class of a pair of level zero determines the pair.** Let $2 \ne 0$ in $k_K$. Two pairs of level zero have the same class exactly when they are isomorphic. -/
theorem levelZeroClass_eq_iff (h2 : (2 : 𝓀[K]) ≠ 0) {P Q : TamePair K} (hP : P.IsLevelZero)
    (hQ : Q.IsLevelZero) : P.levelZeroClass hP = Q.levelZeroClass hQ ↔ P.Iso Q :=
  ⟨iso_of_levelZeroClass_eq hP hQ, levelZeroClass_eq_of_iso h2 hP hQ⟩

end TamePair

end Pairs

end Langlands.LocalGL2
