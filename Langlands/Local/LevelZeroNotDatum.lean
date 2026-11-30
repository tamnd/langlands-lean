/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.LevelZeroDistinct
import Langlands.Local.TypeIntertwining
import Langlands.Local.CIndAdmissible

/-!
# The representations of level zero are not the representations of data

Let $P$ be a pair of level zero, with representation $\pi_P$, and let $D$ be a cuspidal type datum, with representation $\pi_D = c\text{-}\mathrm{Ind}_{J_\alpha}^{GL_2(K)} \Lambda$. This file shows that $\pi_P \not\cong \pi_D$ (Bushnell and Henniart, The local Langlands conjecture for GL(2), 15.8 and 20.2).

The proof compares the vectors fixed by $U = U^1_{\mathfrak{M}} \cap SL_2(K)$.

1. The type of $\pi_P$ is trivial on $U^1_{\mathfrak{M}}$, so $\pi_P$ has a nonzero vector fixed by $U$. The twist by $\chi \circ \det$ does not change this.
2. If $f \neq 0$ in $\pi_D$ is fixed by $U$ and $f(g) \neq 0$, then $\Lambda$ is trivial on $J_\alpha \cap g U g^{-1}$.
3. On the elements of determinant $1$ of $U^{(n+1)/2}_{\mathfrak{A}}$ the character $\Lambda$ is $\psi_\alpha$. For the maximal order, $U^1_{\mathfrak{M}}$ is the group $U^{k_0}_{\mathfrak{A}}$ with $k_0 = 1 < n + 1$. For the Iwahori order, $U^2_{\mathfrak{J}} \subseteq U^1_{\mathfrak{M}}$, so $k_0 = 2$, and $k_0 = n + 1$ forces $n = 1$ and $g \in \mathfrak{K}_{\mathfrak{J}}$. Then the elements $\begin{pmatrix} 1 & 0 \\ c & 1 \end{pmatrix}$ with $c \in \mathfrak{p}_K$ bound the entry $(0, 1)$ of $g^{-1} \alpha g$, against the minimality of $\alpha$.

## Main definitions

* `Langlands.LocalGL2.unitsFiltSL`: the group $U^1_{\mathfrak{M}} \cap SL_2(K)$.

## Main results

* `Langlands.LocalGL2.TameDatum.not_trivialOnConj`: the character $\Lambda$ of a datum is nontrivial on each $J_\alpha \cap g U g^{-1}$.
* `Langlands.LocalGL2.TameDatum.not_exists_mem_fixedVectors`: the representation of a datum has no nonzero vector fixed by $U$.
* `Langlands.LocalGL2.TamePair.not_iso_rep_of_isLevelZero`: the representation of a pair of level zero is not isomorphic to the representation of a datum.
* `Langlands.LocalGL2.uncoveredInjective_withLevelZero`: `Langlands.LocalGL2.UncoveredInjective` reduces to the pairs that are not covered and not of level zero.
-/

namespace Langlands.LocalGL2

open GL2 LocalGL1 ValuativeRel WeilGroup FiniteExt SmoothRep ChainOrder

universe u

section Congruence

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- An element of $\mathfrak{p}_K$ has valuation less than $1$. -/
theorem valuation_lt_one_of_mem_ordBall_one {z : K} (hz : z ∈ ordBall K 1) :
    valuation K z < 1 := by
  by_cases hz0 : z = 0
  · simp [hz0]
  · have h := (mem_ordBall_of_ne_zero hz0).1 hz
    refine lt_of_le_of_ne ((valuation_le_one_iff hz0).2 (by omega)) fun he => ?_
    have := (valuation_eq_one_iff hz0).1 he
    omega

/-- The group $U^1_{\mathfrak{M}}$ lies in the principal congruence subgroup. -/
theorem unitsFilt_maximal_one_le_congruence :
    unitsFilt K maximal 1 ≤ congruence K 1 one_ne_zero le_rfl := by
  intro x hx
  have hx' := (unitsFilt K maximal 1).inv_mem hx
  rw [mem_unitsFilt_iff le_rfl] at hx hx'
  have hb : ∀ i j, maximal.bd 1 i j = 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ChainOrder.bd, ChainOrder.wt, ChainOrder.e]
  exact ⟨fun i j => valuation_lt_one_of_mem_ordBall_one (mem_ordBall_congr (hb i j) (hx i j)),
    fun i j => valuation_lt_one_of_mem_ordBall_one (mem_ordBall_congr (hb i j) (hx' i j))⟩

/-- The group $U^1_{\mathfrak{M}}$ lies in $GL_2(\mathcal{O}_K)$. -/
theorem unitsFilt_maximal_one_le_maxCompact : unitsFilt K maximal 1 ≤ maxCompact K :=
  fun _ hx => congruence_one_le_maxCompact (unitsFilt_maximal_one_le_congruence hx)

/-- The reduction of an element of $U^1_{\mathfrak{M}}$ is the identity. -/
theorem redGL_eq_one_of_mem_unitsFilt {x : GL (Fin 2) K} (hx : x ∈ unitsFilt K maximal 1) :
    redGL K ⟨x, unitsFilt_maximal_one_le_maxCompact hx⟩ = 1 :=
  redGL_eq_one_of_mem_congruence (unitsFilt_maximal_one_le_congruence hx)

variable (K) in
/-- The group $U^1_{\mathfrak{M}} \cap SL_2(K)$ of the elements of $U^1_{\mathfrak{M}}$ of determinant $1$. -/
def unitsFiltSL : Subgroup (GL (Fin 2) K) :=
  unitsFilt K maximal 1 ⊓ (Matrix.GeneralLinearGroup.det).ker

/-- Membership in `unitsFiltSL`. -/
theorem mem_unitsFiltSL {x : GL (Fin 2) K} :
    x ∈ unitsFiltSL K ↔ x ∈ unitsFilt K maximal 1 ∧ Matrix.GeneralLinearGroup.det x = 1 := by
  rw [unitsFiltSL, Subgroup.mem_inf, MonoidHom.mem_ker]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- A character $\varphi \circ \det$ is trivial on the elements of determinant $1$. -/
theorem detChar_eq_one_of_det_eq_one (φ : Kˣ →* ℂˣ) {x : GL (Fin 2) K}
    (hx : Matrix.GeneralLinearGroup.det x = 1) : detChar K 2 φ x = 1 := by
  rw [detChar, MonoidHom.comp_apply, hx, map_one]

end Congruence

section Fixed

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Let $U \le J$ act trivially in $\Lambda$. Then the vectors `cIndRepBasic` are fixed by $U$. -/
theorem cIndRepBasic_mem_fixedVectors {J : Subgroup G} {W : Type u} [AddCommGroup W] [Module ℂ W]
    {Λ : Representation ℂ J W} (hJ : IsOpen (J : Set G)) (hΛ : IsOpen (Λ.ker : Set J))
    {U : Subgroup G} (hUJ : U ≤ J) (hU : ∀ (u : G) (hu : u ∈ U), Λ ⟨u, hUJ hu⟩ = 1) (w : W) :
    cIndRepBasic J Λ hJ hΛ w ∈ fixedVectors (cIndRep J Λ).ρ U := by
  intro u hu
  have h := ρ_cIndRepBasic_of_mem hJ hΛ ⟨u, hUJ hu⟩ w
  rw [hU u hu, one_apply_eq_self] at h
  exact h

/-- The vectors `cIndRepBasic` of nonzero vectors are nonzero. -/
theorem cIndRepBasic_ne_zero {J : Subgroup G} {W : Type u} [AddCommGroup W] [Module ℂ W]
    {Λ : Representation ℂ J W} (hJ : IsOpen (J : Set G)) (hΛ : IsOpen (Λ.ker : Set J)) {w : W}
    (hw : w ≠ 0) : cIndRepBasic J Λ hJ hΛ w ≠ 0 := fun h0 => hw (by
  have h1 := congrArg (fun f => cIndRep.toFun f 1) h0
  simp only [cIndRep.toFun_cIndRepBasic, cIndRepBasicFun_of_mem J Λ w J.one_mem,
    cIndRep.toFun_zero] at h1
  exact (LinearMap.congr_fun (map_one Λ) w).symm.trans h1)

/-- If $\theta$ is trivial on $U$, then each vector fixed by $U$ is fixed by $U$ in the twist by $\theta$. -/
theorem mem_fixedVectors_twist {π : SmoothRep G} {θ : G →* ℂˣ} (hθ : IsOpen (θ.ker : Set G))
    {U : Subgroup G} (hU : ∀ u ∈ U, θ u = 1) {v : π.V} (hv : v ∈ fixedVectors π.ρ U) :
    v ∈ fixedVectors (π.twist θ hθ).ρ U := by
  intro u hu
  change (θ u : ℂ) • π.ρ u v = v
  rw [hU u hu, hv u hu, Units.val_one, one_smul]

omit [IsTopologicalGroup G] in
/-- An isomorphism carries a nonzero vector fixed by $U$ to a nonzero vector fixed by $U$. -/
theorem _root_.Langlands.SmoothRep.Iso.exists_ne_zero_mem_fixedVectors {π π' : SmoothRep G} (h : π.Iso π')
    {U : Subgroup G} {v : π.V} (hv0 : v ≠ 0) (hv : v ∈ fixedVectors π.ρ U) :
    ∃ v' : π'.V, v' ≠ 0 ∧ v' ∈ fixedVectors π'.ρ U := by
  obtain ⟨e, he⟩ := h
  refine ⟨e v, (map_ne_zero_iff e e.injective).2 hv0, fun u hu => ?_⟩
  rw [← he, hv u hu]

end Fixed

section Datum

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

namespace TameDatum

variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
  {ξ : Lˣ →* ℂˣ}

/-- **The test condition.** Let $\Lambda$ be trivial on $J_\alpha \cap g U g^{-1}$, for $U = U^1_{\mathfrak{M}} \cap SL_2(K)$. Then $\psi_\alpha(g x g^{-1}) = 1$ for each $x \in U$ with $g x g^{-1} \in U^{(n+1)/2}_{\mathfrak{A}}$. -/
theorem psiAlphaFun_conj_eq_one_of_trivialOnConj (D : TameDatum K L ξ) {g : GL (Fin 2) K}
    (hg : TrivialOnConj D.J D.Λ (unitsFiltSL K) g) {x : GL (Fin 2) K}
    (hx : x ∈ unitsFilt K maximal 1) (hdet : Matrix.GeneralLinearGroup.det x = 1)
    (hx' : g * x * g⁻¹ ∈ unitsFilt K D.A ((level D.ξ₀ + 1) / 2)) :
    psiAlphaFun K D.ψ (Algebra.leftMulMatrix D.v D.α) (g * x * g⁻¹) = 1 := by
  have hJ : g * x * g⁻¹ ∈ D.J := unitsFilt_le_jGroup D.hv _ hx'
  have hdet' : Matrix.GeneralLinearGroup.det (g * x * g⁻¹) = 1 := by
    rw [map_mul, map_mul, hdet, mul_one, map_inv, mul_inv_cancel]
  have hU : g⁻¹ * (g * x * g⁻¹) * g ∈ unitsFiltSL K := by
    rw [show g⁻¹ * (g * x * g⁻¹) * g = x by group]
    exact mem_unitsFiltSL.2 ⟨hx, hdet⟩
  have e := hg ⟨_, hJ⟩ hU
  rw [← D.Λ_eq_psiAlphaFun hx' hdet' hJ, e, Units.val_one]

/-- **The type of a datum is nontrivial on each conjugate of $U$** (Bushnell and Henniart, 15.8). For each $g$, the character $\Lambda$ of a datum is nontrivial on $J_\alpha \cap g U g^{-1}$, for $U = U^1_{\mathfrak{M}} \cap SL_2(K)$. -/
theorem not_trivialOnConj (D : TameDatum K L ξ) (g : GL (Fin 2) K) :
    ¬ TrivialOnConj D.J D.Λ (unitsFiltSL K) g := by
  intro hg
  have h1 := D.one_le_level
  have H : ∀ {k₀ : ℕ}, unitsFilt K D.A k₀ ≤ unitsFilt K maximal 1 →
      ∀ x ∈ unitsFilt K D.A k₀, Matrix.GeneralLinearGroup.det x = 1 →
        g * x * g⁻¹ ∈ unitsFilt K D.A ((level D.ξ₀ + 1) / 2) →
          psiAlphaFun K D.ψ (Algebra.leftMulMatrix D.v D.α) (g * x * g⁻¹) = 1 :=
    fun hk x hx hdet hx' => D.psiAlphaFun_conj_eq_one_of_trivialOnConj hg (hk hx) hdet hx'
  cases hA : D.A with
  | maximal =>
    obtain ⟨hk, -⟩ := eq_and_mem_normalizer_of_forall_psiAlphaFun D.ψ D.hψ D.hv D.minElt
      (m := (level D.ξ₀ + 1) / 2) (k₀ := 1) (by omega) (by omega) le_rfl (by omega)
      (H (by rw [hA]))
    omega
  | iwahori =>
    obtain ⟨hk, hgN⟩ := eq_and_mem_normalizer_of_forall_psiAlphaFun D.ψ D.hψ D.hv D.minElt
      (m := (level D.ξ₀ + 1) / 2) (k₀ := 2) (by omega) (by omega) (by omega) (by omega)
      (H (by rw [hA]; exact unitsFilt_iwahori_le_maximal (F := K) (k := 1) le_rfl))
    have hn : level D.ξ₀ = 1 := by omega
    have hgN' : g ∈ normalizer K iwahori := hA ▸ hgN
    have key : (((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
        Algebra.leftMulMatrix D.v D.α * (g : Matrix (Fin 2) (Fin 2) K)) 0 1 ∈ ordBall K 0 := by
      refine mem_ordBall_of_forall_psi_mul_eq D.hψ D.hψ (zero_mem_ordBall 0) fun c hc => ?_
      have hc1 : c ∈ ordBall K 1 := mem_ordBall_congr (by norm_num) hc
      have hx : lowerGL K c ∈ unitsFilt K maximal 1 :=
        lowerGL_mem_unitsFilt_of_one_le le_rfl
          (mem_ordBall_congr (by simp [ChainOrder.bd, ChainOrder.wt, ChainOrder.e]) hc1)
      have hx' : g * lowerGL K c * g⁻¹ ∈ unitsFilt K D.A ((level D.ξ₀ + 1) / 2) := by
        rw [hA, hn]
        exact conj_mem_unitsFilt_of_mem_normalizer hgN' le_rfl
          (lowerGL_mem_unitsFilt_of_one_le le_rfl
            (mem_ordBall_congr (by simp [ChainOrder.bd, ChainOrder.wt, ChainOrder.e]) hc1))
      have e := D.psiAlphaFun_conj_eq_one_of_trivialOnConj hg hx (det_lowerGL c) hx'
      rw [psiAlphaFun_conj_eq_conj, psiAlphaFun_lowerGL] at e
      rw [e, mul_zero, AddChar.map_zero_eq_one]
    refine conj_apply_not_mem_ordBall D.hv D.minElt hgN (by decide : (0 : Fin 2) ≠ 1) ?_
    rw [hA, hn]
    refine mem_ordBall_congr ?_ key
    simp [ChainOrder.bd, ChainOrder.wt, ChainOrder.e]

/-- **The representation of a datum has no nonzero vector fixed by $U$**, for $U = U^1_{\mathfrak{M}} \cap SL_2(K)$. If $f(g) \neq 0$, then $\Lambda$ is trivial on $J_\alpha \cap g U g^{-1}$, against `Langlands.LocalGL2.TameDatum.not_trivialOnConj`. -/
theorem not_exists_mem_fixedVectors (D : TameDatum K L ξ) :
    ¬ ∃ f : D.rep.V, f ≠ 0 ∧ f ∈ fixedVectors D.rep.ρ (unitsFiltSL K) := by
  rintro ⟨f, hf0, hf⟩
  obtain ⟨x, hx⟩ : ∃ x, cInd.toFun f x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hf0 (cInd.ext fun x => (hc x).trans rfl)
  exact D.not_trivialOnConj x (trivialOnConj_of_mem_fixedVectors hf hx)

end TameDatum

end Datum

section LevelZero

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The level zero representations have vectors fixed by $U^1_{\mathfrak{M}}$.** Let $\sigma$ be a representation of $GL_2(k_K)$ on $W \neq 0$. Then $c\text{-}\mathrm{Ind}_{J_0}^{GL_2(K)}$ of its inflation has a nonzero vector fixed by $U^1_{\mathfrak{M}}$. -/
theorem exists_ne_zero_mem_fixedVectors_levelZero {W : Type u} [AddCommGroup W] [Module ℂ W]
    [Nontrivial W] {σ : Representation ℂ (GL (Fin 2) 𝓀[K]) W} {ω : Kˣ →* ℂˣ}
    {hω : ∀ (z : Kˣ) (hz : scalarGL K 2 z ∈ maxCompact K),
      σ (redGL K ⟨scalarGL K 2 z, hz⟩) = (ω z : ℂ) • 1} :
    ∃ f : (cIndRep (levelZeroJ K) (levelZeroRep σ ω hω)).V, f ≠ 0 ∧
      f ∈ fixedVectors (cIndRep (levelZeroJ K) (levelZeroRep σ ω hω)).ρ (unitsFilt K maximal 1) := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hUJ : unitsFilt K maximal 1 ≤ levelZeroJ K := fun x hx =>
    le_sup_right (a := (scalarGL K 2).range) (unitsFilt_maximal_one_le_maxCompact hx)
  refine ⟨_, cIndRepBasic_ne_zero (isOpen_levelZeroJ) isOpen_ker_levelZeroRep hw,
    cIndRepBasic_mem_fixedVectors (isOpen_levelZeroJ) isOpen_ker_levelZeroRep hUJ
      (fun u hu => ?_) w⟩
  rw [levelZeroRep_of_mem ⟨u, unitsFilt_maximal_one_le_maxCompact hu⟩,
    redGL_eq_one_of_mem_unitsFilt hu, map_one]

variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
  [Algebra.IsSeparable K L]

/-- The representation `levelZeroTwistRep` has a nonzero vector fixed by $U = U^1_{\mathfrak{M}} \cap SL_2(K)$. -/
theorem exists_ne_zero_mem_fixedVectors_levelZeroTwistRep (hu : IsUnramifiedExt K L)
    (ξ : Lˣ →* ℂˣ) {χ : Kˣ →* ℂˣ} (hχ : IsSmoothChar K χ)
    (h : IsLevelZeroMinimal (twistChar K L ξ χ)) :
    ∃ f : (levelZeroTwistRep hu ξ hχ h).V, f ≠ 0 ∧
      f ∈ fixedVectors (levelZeroTwistRep hu ξ hχ h).ρ (unitsFiltSL K) := by
  obtain ⟨f, hf0, hf⟩ : ∃ f : (levelZeroSC hu h).V, f ≠ 0 ∧
      f ∈ fixedVectors (levelZeroSC hu h).ρ (unitsFilt K maximal 1) :=
    exists_ne_zero_mem_fixedVectors_levelZero
  refine ⟨f, hf0, mem_fixedVectors_twist _ (fun u hu => ?_) fun u hu => hf u (mem_unitsFiltSL.1 hu).1⟩
  exact detChar_eq_one_of_det_eq_one _ (mem_unitsFiltSL.1 hu).2

namespace TamePair

/-- **The representation of a pair of level zero is not the representation of a datum** (Bushnell and Henniart, 15.8 and 20.2). It has a nonzero vector fixed by $U^1_{\mathfrak{M}} \cap SL_2(K)$, and the representation of a datum has none. -/
theorem not_iso_rep_of_isLevelZero {P : TamePair K} (hP : P.IsLevelZero)
    {L' : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L']
    {ξ' : L'ˣ →* ℂˣ} (D : TameDatum K L' ξ') : ¬ (P.levelZeroSCRep hP).Iso D.rep := by
  intro hiso
  obtain ⟨f, hf0, hf⟩ := exists_ne_zero_mem_fixedVectors_levelZeroTwistRep hP.1 P.ξ
    hP.2.choose_spec.1 hP.2.choose_spec.2
  exact D.not_exists_mem_fixedVectors (hiso.exists_ne_zero_mem_fixedVectors hf0 hf)

/-- **No representation in the class of a pair of level zero is the representation of a datum.** -/
theorem not_iso_rep_of_mk_eq_levelZeroClass {P : TamePair K} (hP : P.IsLevelZero)
    (π : IrrRep (GL (Fin 2) K)) (hπ : IrrSmooth.mk π = P.levelZeroClass hP) (Q : TamePair K)
    (D : TameDatum K Q.L Q.ξ) : ¬ π.1.Iso D.rep := fun h =>
  not_iso_rep_of_isLevelZero hP D (((mk_eq_levelZeroClass_iff hP π).1 hπ).symm.trans h)

end TamePair

/-- **Injectivity at level zero** (Bushnell and Henniart, The local Langlands conjecture for GL(2), 15.8 and 20.2, at level zero). Let $2 \ne 0$ in $k_K$. Assume that $\sigma$ separates the isomorphism classes of the pairs that are not covered and not of level zero, that its values there are not the classes $\pi_\xi$ of the pairs of level zero, and that they contain no representation of a datum. Then `withLevelZero σ` satisfies `Langlands.LocalGL2.UncoveredInjective`. -/
theorem uncoveredInjective_withLevelZero (h2 : (2 : 𝓀[K]) ≠ 0)
    {σ : TamePair K → IrrSmooth (GL (Fin 2) K)}
    (hσ : ∀ P Q : TamePair K, ¬ Covered K P → ¬ Covered K Q → ¬ P.IsLevelZero →
      ¬ Q.IsLevelZero → (σ P = σ Q ↔ P.Iso Q))
    (hσ' : ∀ P Q : TamePair K, ¬ Covered K Q → ∀ hP : P.IsLevelZero, ¬ Q.IsLevelZero →
      σ Q ≠ P.levelZeroClass hP)
    (hσD : ∀ P : TamePair K, ¬ Covered K P → ¬ P.IsLevelZero → ∀ π : IrrRep (GL (Fin 2) K),
      IrrSmooth.mk π = σ P → ∀ (Q : TamePair K) (D : TameDatum K Q.L Q.ξ), ¬ π.1.Iso D.rep) :
    UncoveredInjective K (withLevelZero σ) := by
  refine ⟨fun P Q hP hQ => ?_, fun P hP π hπ Q D => ?_⟩
  · by_cases hP0 : P.IsLevelZero <;> by_cases hQ0 : Q.IsLevelZero
    · rw [withLevelZero_of_isLevelZero σ hP0, withLevelZero_of_isLevelZero σ hQ0]
      exact TamePair.levelZeroClass_eq_iff h2 hP0 hQ0
    · rw [withLevelZero_of_isLevelZero σ hP0, withLevelZero_of_not_isLevelZero σ hQ0]
      exact iff_of_false (fun h => hσ' P Q hQ hP0 hQ0 h.symm) fun h => hQ0 (hP0.of_iso h)
    · rw [withLevelZero_of_not_isLevelZero σ hP0, withLevelZero_of_isLevelZero σ hQ0]
      exact iff_of_false (hσ' Q P hP hQ0 hP0) fun h => hP0 (hQ0.of_iso h.symm)
    · rw [withLevelZero_of_not_isLevelZero σ hP0, withLevelZero_of_not_isLevelZero σ hQ0]
      exact hσ P Q hP hQ hP0 hQ0
  · by_cases hP0 : P.IsLevelZero
    · rw [withLevelZero_of_isLevelZero σ hP0] at hπ
      exact TamePair.not_iso_rep_of_mk_eq_levelZeroClass hP0 π hπ Q D
    · rw [withLevelZero_of_not_isLevelZero σ hP0] at hπ
      exact hσD P hP hP0 π hπ Q D

end LevelZero

end Langlands.LocalGL2
