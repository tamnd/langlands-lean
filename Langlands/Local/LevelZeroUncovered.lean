/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.LevelZeroTwist
import Langlands.Local.AdaptedUnramified
import Langlands.Local.RectifierProof
import Langlands.Local.SupercuspidalLFactor
import Langlands.Smooth.Classification

/-!
# The level zero pairs

A pair $(L/K, \xi)$ has level zero when $L/K$ is unramified and $\xi \otimes \chi_L$ is minimal of level zero for a smooth character $\chi$ of $K^\times$. Its representation is $\pi_{\xi \otimes \chi_L} \otimes \chi^{-1} \circ \det$, where $\pi_{\xi \otimes \chi_L}$ is the level zero representation of `Langlands.LocalGL2.levelZeroPairRep`. The class of this representation does not depend on $\chi$, for each residue characteristic $p$ (Bushnell and Henniart, The local Langlands conjecture for GL(2), 19.1 and 19.3, at level zero).

## Main definitions

* `Langlands.LocalGL2.TamePair.IsLevelZero`: the pairs of level zero.
* `Langlands.LocalGL2.TamePair.levelZeroClass`: the class $\pi_\xi$ of a pair of level zero.
* `Langlands.LocalGL2.withLevelZero`: a map on pairs, changed to $\pi_\xi$ on the pairs of level zero.

## Main results

* `Langlands.LocalGL2.trivial_unitFilt_one_of_comp_normUnits`: for $L/K$ unramified and $\varphi$ smooth, if $\varphi \circ N_{L/K}$ is trivial on $U^1_L$, then $\varphi$ is trivial on $U^1_K$. This holds for each $p$.
* `Langlands.LocalGL2.levelZeroTwistRep_iso`: the representation does not depend on the witness $\chi$.
* `Langlands.LocalGL2.TamePair.levelZeroClass_eq_of_iso`: isomorphic pairs have the same class.
* `Langlands.LocalGL2.TamePair.levelZeroClass_twist` and `Langlands.LocalGL2.TamePair.levelZeroClass_inv`: the twist and contragredient rules.
* `Langlands.LocalGL2.uncoveredConstruction_withLevelZero`: the rules of `Langlands.LocalGL2.UncoveredConstruction` reduce to the pairs that are not of level zero.
-/

namespace Langlands.LocalGL2

open GL2 LocalGL1 ValuativeRel WeilGroup FiniteExt SmoothRep

universe u

section Norm

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]

/-- For $L/K$ unramified, the inclusion maps $U^m_K$ into $U^m_L$. -/
theorem inclUnits_mem_unitFilt_of_unramified (hu : IsUnramifiedExt K L) {m : ℕ} {a : Kˣ}
    (ha : a ∈ unitFilt K m) : inclUnits K L a ∈ unitFilt L m := by
  refine ⟨?_, ?_⟩
  · rw [val_inclUnits, hu, ha.1]
  · rw [val_inclUnits, ← map_one (algebraMap K L), ← map_sub, algebraMap_mem_ordBall_iff hu]
    exact ha.2

variable [Algebra.IsSeparable K L]

/-- For $L/K$ unramified, the reduction of the Galois conjugation is not the identity of $k_L$. -/
theorem residueAlgEquiv_galConj_ne_one (hu : IsUnramifiedExt K L) :
    residueAlgEquiv (galConj K L) ≠ 1 := by
  classical
  let := Fintype.ofFinite 𝓀[K]
  intro h
  have h2 := FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic 𝓀[K] 𝓀[L]
  rw [← residueAlgEquiv_galConj (finrank_residueField_eq_two L hu), h, orderOf_one,
    finrank_residueField_eq_two L hu] at h2
  exact absurd h2 (by norm_num)

/-- For $L/K$ unramified, there is an integer $\beta$ of $L$ with $\beta + \sigma(\beta) = 1$. Take $a$ with $\bar a + \bar\sigma(\bar a) \ne 0$ in $k_L$ and $\beta = a / (a + \sigma(a))$. -/
theorem exists_integral_add_galConj_eq_one (hu : IsUnramifiedExt K L) :
    ∃ β : L, β ∈ ordBall L 0 ∧ β + galConj K L β = 1 := by
  obtain ⟨y, hy⟩ : ∃ y : 𝓀[L], y + residueAlgEquiv (galConj K L) y ≠ 0 := by
    by_contra hc
    push Not at hc
    apply residueAlgEquiv_galConj_ne_one hu
    have h1 := hc 1
    rw [map_one] at h1
    refine AlgEquiv.ext fun z => ?_
    have := hc z
    rw [AlgEquiv.one_apply]
    linear_combination this - z * h1
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  set s : 𝒪[L] := a + ⟨galConj K L a, map_mem_integer _ a.2⟩ with hs
  have hsm : s ∉ IsLocalRing.maximalIdeal 𝒪[L] := by
    intro hm
    apply hy
    rw [residueAlgEquiv_residue, ← (IsLocalRing.residue 𝒪[L]).map_add,
      IsLocalRing.residue_eq_zero_iff]
    exact hm
  have hd0 : (a : L) + galConj K L a ≠ 0 := by
    intro h0
    apply hsm
    have : s = 0 := Subtype.ext h0
    rw [this]
    exact zero_mem _
  have hdord : ord L ((a : L) + galConj K L a) = 0 := ord_eq_zero_of_not_mem hsm
  have ha : (a : L) ∈ ordBall L 0 := by
    rw [ordBall_zero_eq_integer]
    exact a.2
  have hdi : ((a : L) + galConj K L a)⁻¹ ∈ ordBall L 0 :=
    mem_ordBall_of_le (inv_ne_zero hd0) (by rw [ord_inv hd0, hdord, neg_zero])
  refine ⟨(a : L) / ((a : L) + galConj K L a), ?_, ?_⟩
  · have := mul_mem_ordBall_add ha hdi
    rwa [add_zero, ← div_eq_mul_inv] at this
  · have hadd : galConj K L ((a : L) + galConj K L a) = galConj K L a + galConj K L (galConj K L a) :=
      (galConj K L).toRingEquiv.map_add _ _
    rw [map_div₀, hadd, galConj_galConj, add_comm (galConj K L (a : L)) (a : L), ← add_div,
      div_self hd0]

/-- **One step of the descent.** Let $L/K$ be unramified, $m \ge 1$ and $u \in U^m_K$. There is $b \in U^m_L$ with $u N_{L/K}(b)^{-1} \in U^{m+1}_K$. For $u = 1 + x$ take $b = 1 + x \beta$ with $\beta$ integral and $\beta + \sigma(\beta) = 1$; then $N(b) = u + x^2 N(\beta)$. -/
theorem exists_mul_inv_normUnits_mem_unitFilt (hu : IsUnramifiedExt K L) {m : ℕ} (hm : 1 ≤ m)
    {u : Kˣ} (hum : u ∈ unitFilt K m) :
    ∃ b : Lˣ, b ∈ unitFilt L m ∧ u * (normUnits K L b)⁻¹ ∈ unitFilt K (m + 1) := by
  obtain ⟨β, hβ0, hβ⟩ := exists_integral_add_galConj_eq_one hu
  obtain ⟨x, hx⟩ : ∃ x : K, (u : K) = 1 + x := ⟨(u : K) - 1, by ring⟩
  have hxm : x ∈ ordBall K m := by
    have := hum.2
    rwa [hx, add_sub_cancel_left] at this
  have hyL : algebraMap K L x * β ∈ ordBall L m := by
    have := mul_mem_ordBall_add ((algebraMap_mem_ordBall_iff hu x m).2 hxm) hβ0
    rwa [add_zero] at this
  obtain ⟨b, hbm, hb⟩ := exists_unitFilt_one_add hm hyL
  set c : K := Algebra.norm K β with hcdef
  have hc : algebraMap K L c = β * galConj K L β := algebraMap_norm_eq_mul β
  have hc0 : c ∈ ordBall K 0 := by
    have hβi : β ∈ 𝒪[L] := by
      rw [ordBall_zero_eq_integer] at hβ0
      exact hβ0
    have hσ : galConj K L β ∈ ordBall L 0 := by
      rw [ordBall_zero_eq_integer]
      exact map_mem_integer _ hβi
    have := mul_mem_ordBall_add hβ0 hσ
    rw [add_zero, ← hc, algebraMap_mem_ordBall_iff hu] at this
    exact this
  have hσb : galConj K L (b : L) = 1 + algebraMap K L x * galConj K L β := by
    have hadd : galConj K L (1 + algebraMap K L x * β) =
        galConj K L 1 + galConj K L (algebraMap K L x) * galConj K L β := by
      refine ((galConj K L).toRingEquiv.map_add _ _).trans ?_
      exact congrArg _ ((galConj K L).toRingEquiv.map_mul _ _)
    rw [hb, hadd, (galConj K L).commutes x]
    exact congrArg (· + algebraMap K L x * galConj K L β) ((galConj K L).toRingEquiv.map_one)
  have hN : ((normUnits K L b : Kˣ) : K) = (u : K) + x ^ 2 * c := by
    apply (algebraMap K L).injective
    rw [val_normUnits, algebraMap_norm_eq_mul, hσb, hb, map_add, map_mul, map_pow, hc, hx,
      map_add, map_one]
    linear_combination (algebraMap K L x) * hβ
  have hn0 : ((normUnits K L b : Kˣ) : K) ≠ 0 := Units.ne_zero _
  have hnord : ord K ((normUnits K L b : Kˣ) : K) = 0 := by
    rw [rect_ord_normUnits hu, hbm.1, mul_zero]
  have hninv : ((normUnits K L b : Kˣ) : K)⁻¹ ∈ ordBall K 0 :=
    mem_ordBall_of_le (inv_ne_zero hn0) (by rw [ord_inv hn0, hnord, neg_zero])
  have hx2c : x ^ 2 * c ∈ ordBall K (m + m + 0) :=
    mul_mem_ordBall_add (by rw [sq]; exact mul_mem_ordBall_add hxm hxm) hc0
  have hmem := mul_mem_ordBall_add (neg_mem_ordBall hx2c) hninv
  refine ⟨b, hbm, ?_, ?_⟩
  · rw [Units.val_mul, Units.val_inv_eq_inv_val, ord_mul u.ne_zero (inv_ne_zero hn0),
      ord_inv hn0, hnord, hum.1, neg_zero, add_zero]
  · have hkey : ((u * (normUnits K L b)⁻¹ : Kˣ) : K) - 1 =
        -(x ^ 2 * c) * ((normUnits K L b : Kˣ) : K)⁻¹ := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val]
      linear_combination (-((normUnits K L b : Kˣ) : K)⁻¹) * hN + mul_inv_cancel₀ hn0
    rw [hkey]
    exact ordBall_anti (by push_cast; omega) hmem

/-- **Characters trivial on the norms of $U^1_L$, for all $p$.** Let $L/K$ be unramified and $\varphi$ a smooth character of $K^\times$. If $\varphi \circ N_{L/K}$ is trivial on $U^1_L$, then $\varphi$ is trivial on $U^1_K$. -/
theorem trivial_unitFilt_one_of_comp_normUnits (hu : IsUnramifiedExt K L) {φ : Kˣ →* ℂˣ}
    (hφ : IsSmoothChar K φ) (h : ∀ x ∈ unitFilt L 1, φ (normUnits K L x) = 1) :
    unitFilt K 1 ≤ φ.ker := by
  obtain ⟨M, hM⟩ := (isSmoothChar_iff_exists_unitFilt_le φ).1 hφ
  have key : ∀ d m : ℕ, 1 ≤ m → M ≤ m + d → unitFilt K m ≤ φ.ker := by
    intro d
    induction d with
    | zero =>
      intro m _ hmM
      exact (unitFilt_anti (by omega)).trans hM
    | succ d ih =>
      intro m hm hmM v hv
      obtain ⟨b, hb, hvb⟩ := exists_mul_inv_normUnits_mem_unitFilt hu hm hv
      have h1 := ih (m + 1) (by omega) (by omega) hvb
      have h2 := h b (unitFilt_anti hm hb)
      rw [MonoidHom.mem_ker, map_mul, map_inv, h2, inv_one, mul_one] at h1
      exact h1
  exact key M 1 le_rfl (by omega)

end Norm

section Rep

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
  [Algebra.IsSeparable K L]

/-- The representation `Langlands.LocalGL2.levelZeroPairRep` of a minimal character of level zero, with chosen finiteness and decidability instances on the residue fields. -/
noncomputable def levelZeroSC (hu : IsUnramifiedExt K L) {ξ : Lˣ →* ℂˣ}
    (h : IsLevelZeroMinimal ξ) : SmoothRep (GL (Fin 2) K) :=
  letI := Fintype.ofFinite 𝓀[K]
  letI := Fintype.ofFinite 𝓀[L]
  letI := Classical.decEq 𝓀[K]
  letI := Classical.decEq 𝓀[L]
  letI : Fact (Module.finrank 𝓀[K] 𝓀[L] = 2) := ⟨finrank_residueField_eq_two L hu⟩
  levelZeroPairRep hu h

variable (hu : IsUnramifiedExt K L) {ξ : Lˣ →* ℂˣ}

/-- The representation `levelZeroSC` is irreducible, admissible and supercuspidal. -/
theorem levelZeroSC_props (h : IsLevelZeroMinimal ξ) :
    (levelZeroSC hu h).IsIrreducible ∧ (levelZeroSC hu h).IsAdmissible ∧
      (levelZeroSC hu h).IsSupercuspidal (scalarGL K 2) := by
  let := Fintype.ofFinite 𝓀[K]
  let := Fintype.ofFinite 𝓀[L]
  let := Classical.decEq 𝓀[K]
  let := Classical.decEq 𝓀[L]
  let : Fact (Module.finrank 𝓀[K] 𝓀[L] = 2) := ⟨finrank_residueField_eq_two L hu⟩
  exact ⟨(isIrreducible_isSupercuspidal_levelZeroPairRep hu h).1,
    isAdmissible_levelZeroPairRep hu h, (isIrreducible_isSupercuspidal_levelZeroPairRep hu h).2⟩

/-- The central character of `levelZeroSC` is $\xi|_{K^\times}$. -/
theorem hasCentralChar_levelZeroSC (h : IsLevelZeroMinimal ξ) :
    (levelZeroSC hu h).HasCentralChar (ξ.comp (Units.map (algebraMap K L).toMonoidHom)) := by
  let := Fintype.ofFinite 𝓀[K]
  let := Fintype.ofFinite 𝓀[L]
  let := Classical.decEq 𝓀[K]
  let := Classical.decEq 𝓀[L]
  let : Fact (Module.finrank 𝓀[K] 𝓀[L] = 2) := ⟨finrank_residueField_eq_two L hu⟩
  exact hasCentralChar_levelZeroPairRep hu h

/-- Equal characters give equal representations. -/
theorem levelZeroSC_congr {ξ' : Lˣ →* ℂˣ} (he : ξ = ξ') (h : IsLevelZeroMinimal ξ)
    (h' : IsLevelZeroMinimal ξ') : levelZeroSC hu h = levelZeroSC hu h' := by
  subst he
  rfl

/-- For $\varphi$ trivial on $U^1_K$, the representation of $\xi \otimes \varphi_L$ is the twist by $\varphi \circ \det$ of the representation of $\xi$. -/
theorem levelZeroSC_twistChar_iso (h : IsLevelZeroMinimal ξ) {φ : Kˣ →* ℂˣ}
    (hφ : unitFilt K 1 ≤ φ.ker) (hφo : IsOpen ((detChar K 2 φ).ker : Set (GL (Fin 2) K))) :
    (levelZeroSC hu (h.twistChar hu hφ)).Iso ((levelZeroSC hu h).twist (detChar K 2 φ) hφo) := by
  let := Fintype.ofFinite 𝓀[K]
  let := Fintype.ofFinite 𝓀[L]
  let := Classical.decEq 𝓀[K]
  let := Classical.decEq 𝓀[L]
  let : Fact (Module.finrank 𝓀[K] 𝓀[L] = 2) := ⟨finrank_residueField_eq_two L hu⟩
  exact levelZeroPairRep_twistChar_iso hu h hφ hφo

/-- The contragredient of a twist of `levelZeroSC`. -/
theorem levelZeroSC_inv_twist_iso (h : IsLevelZeroMinimal ξ) (θ : GL (Fin 2) K →* ℂˣ)
    (hθ : IsOpen (θ.ker : Set (GL (Fin 2) K))) (hθ' : IsOpen ((θ⁻¹).ker : Set (GL (Fin 2) K)))
    {π' : SmoothRep (GL (Fin 2) K)} (hπ' : π'.IsIrreducible)
    (hiso : π'.Iso ((levelZeroSC hu h).twist θ hθ).contragredient) :
    ((levelZeroSC hu h.inv).twist θ⁻¹ hθ').Iso π' := by
  let := Fintype.ofFinite 𝓀[K]
  let := Fintype.ofFinite 𝓀[L]
  let := Classical.decEq 𝓀[K]
  let := Classical.decEq 𝓀[L]
  let : Fact (Module.finrank 𝓀[K] 𝓀[L] = 2) := ⟨finrank_residueField_eq_two L hu⟩
  exact levelZeroPairRep_inv_twist_iso hu h θ hθ hθ' hπ' hiso

/-- For each $K$-automorphism $\tau$ of $L$, the representation of $\xi \circ \tau$ is the representation of $\xi$. -/
theorem levelZeroSC_comp_unitsMap (τ : L ≃ₐ[K] L) (h : IsLevelZeroMinimal ξ) :
    levelZeroSC hu (h.comp_unitsMap τ) = levelZeroSC hu h := by
  let := Fintype.ofFinite 𝓀[K]
  let := Fintype.ofFinite 𝓀[L]
  let := Classical.decEq 𝓀[K]
  let := Classical.decEq 𝓀[L]
  let : Fact (Module.finrank 𝓀[K] 𝓀[L] = 2) := ⟨finrank_residueField_eq_two L hu⟩
  exact levelZeroPairRep_comp_unitsMap τ hu h

end Rep

section Witness

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The quotient $\chi \psi^{-1}$ of two smooth characters is smooth. -/
theorem isSmoothChar_mul_inv {χ ψ : Kˣ →* ℂˣ} (hχ : IsSmoothChar K χ) (hψ : IsSmoothChar K ψ) :
    IsSmoothChar K (χ * ψ⁻¹) := by
  refine Subgroup.isOpen_mono (H₁ := χ.ker ⊓ ψ.ker) (fun x hx => ?_) (hχ.inter hψ)
  rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker] at hx
  rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.inv_apply, hx.1, hx.2, inv_one, mul_one]

/-- Twisting by $\chi \circ \det$ multiplies the central character by $\chi^2$. -/
theorem _root_.Langlands.SmoothRep.HasCentralChar.twist_detChar {π : SmoothRep (GL (Fin 2) K)}
    {ω : Kˣ →* ℂˣ} (h : π.HasCentralChar ω) (χ : Kˣ →* ℂˣ)
    (hχ : IsOpen ((detChar K 2 χ).ker : Set (GL (Fin 2) K))) :
    (π.twist (detChar K 2 χ) hχ).HasCentralChar (ω * χ ^ 2) := by
  intro a (v : π.V)
  change (detChar K 2 χ (scalarGL K 2 a) : ℂ) • π.ρ (scalarGL K 2 a) v = _
  rw [h, smul_smul]
  congr 1
  simp [detChar, det_scalarGL_two, mul_comm]

variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
  [Algebra.IsSeparable K L]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] in
/-- $(\xi \otimes \psi_L) \otimes (\chi \psi^{-1})_L = \xi \otimes \chi_L$. -/
theorem twistChar_twistChar_mul_inv (ξ : Lˣ →* ℂˣ) (χ ψ : Kˣ →* ℂˣ) :
    twistChar K L (twistChar K L ξ ψ) (χ * ψ⁻¹) = twistChar K L ξ χ := by
  rw [twistChar_twistChar]
  congr 1
  ext x
  simp

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] in
/-- $\xi^{-1} \otimes \chi^{-1}_L = (\xi \otimes \chi_L)^{-1}$. -/
theorem twistChar_inv_inv (ξ : Lˣ →* ℂˣ) (χ : Kˣ →* ℂˣ) :
    twistChar K L ξ⁻¹ χ⁻¹ = (twistChar K L ξ χ)⁻¹ := by
  refine MonoidHom.ext fun x => ?_
  simp [mul_comm]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] in
/-- For a $K$-automorphism $\tau$ of $L$, $(\xi \circ \tau) \otimes \chi_L = (\xi \otimes \chi_L) \circ \tau$. -/
theorem twistChar_comp_unitsMap_aut (τ : L ≃ₐ[K] L) (ξ : Lˣ →* ℂˣ) (χ : Kˣ →* ℂˣ) :
    twistChar K L (ξ.comp (unitsMap τ)) χ = (twistChar K L ξ χ).comp (unitsMap τ) := by
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.comp_apply, twistChar_apply, twistChar_apply, MonoidHom.comp_apply]
  congr 2
  exact (DFunLike.congr_fun (normUnits_comp_unitsMap τ) x).symm

/-- The representation $\pi_{\xi \otimes \chi_L} \otimes \chi^{-1} \circ \det$, for a smooth character $\chi$ of $K^\times$ with $\xi \otimes \chi_L$ minimal of level zero. -/
noncomputable def levelZeroTwistRep (hu : IsUnramifiedExt K L) (ξ : Lˣ →* ℂˣ) {χ : Kˣ →* ℂˣ}
    (hχ : IsSmoothChar K χ) (h : IsLevelZeroMinimal (twistChar K L ξ χ)) :
    SmoothRep (GL (Fin 2) K) :=
  (levelZeroSC hu h).twist (detChar K 2 χ⁻¹) (isOpen_ker_detChar K 2 χ⁻¹ (isSmoothChar_inv hχ))

variable (hu : IsUnramifiedExt K L) (ξ : Lˣ →* ℂˣ)

/-- The representation `levelZeroTwistRep` is irreducible, admissible and supercuspidal. -/
theorem levelZeroTwistRep_props {χ : Kˣ →* ℂˣ} (hχ : IsSmoothChar K χ)
    (h : IsLevelZeroMinimal (twistChar K L ξ χ)) :
    (levelZeroTwistRep hu ξ hχ h).IsIrreducible ∧ (levelZeroTwistRep hu ξ hχ h).IsAdmissible ∧
      (levelZeroTwistRep hu ξ hχ h).IsSupercuspidal (scalarGL K 2) := by
  obtain ⟨h1, h2, h3⟩ := levelZeroSC_props hu h
  exact ⟨h1.twist _ _, h2.twist _ _, h3.twist _ _⟩

/-- The central character of `levelZeroTwistRep` is $\xi|_{K^\times}$. -/
theorem hasCentralChar_levelZeroTwistRep {χ : Kˣ →* ℂˣ} (hχ : IsSmoothChar K χ)
    (h : IsLevelZeroMinimal (twistChar K L ξ χ)) :
    (levelZeroTwistRep hu ξ hχ h).HasCentralChar
      (ξ.comp (Units.map (algebraMap K L).toMonoidHom)) := by
  have := (hasCentralChar_levelZeroSC hu h).twist_detChar χ⁻¹
    (isOpen_ker_detChar K 2 χ⁻¹ (isSmoothChar_inv hχ))
  have he : ξ.comp (Units.map (algebraMap K L).toMonoidHom) =
      (twistChar K L ξ χ).comp (Units.map (algebraMap K L).toMonoidHom) * χ⁻¹ ^ 2 := by
    refine MonoidHom.ext fun z => ?_
    rw [MonoidHom.mul_apply, twistChar_comp_algebraMap]
    simp
  rw [he]
  exact this

/-- **The representation does not depend on the witness.** For two smooth characters $\chi$, $\chi'$ with $\xi \otimes \chi_L$ and $\xi \otimes \chi'_L$ minimal of level zero, the two representations are isomorphic. The character $\varphi = \chi' \chi^{-1}$ has $\varphi \circ N_{L/K}$ trivial on $U^1_L$, so $\varphi$ is trivial on $U^1_K$ by `Langlands.LocalGL2.trivial_unitFilt_one_of_comp_normUnits`. -/
theorem levelZeroTwistRep_iso {χ χ' : Kˣ →* ℂˣ} (hχ : IsSmoothChar K χ)
    (hχ' : IsSmoothChar K χ') (h : IsLevelZeroMinimal (twistChar K L ξ χ))
    (h' : IsLevelZeroMinimal (twistChar K L ξ χ')) :
    (levelZeroTwistRep hu ξ hχ' h').Iso (levelZeroTwistRep hu ξ hχ h) := by
  have hφs : IsSmoothChar K (χ' * χ⁻¹) := isSmoothChar_mul_inv hχ' hχ
  have he : twistChar K L ξ χ' = twistChar K L (twistChar K L ξ χ) (χ' * χ⁻¹) := by
    rw [twistChar_twistChar]
    congr 1
    ext x
    simp
  have hφ : unitFilt K 1 ≤ (χ' * χ⁻¹).ker := by
    refine trivial_unitFilt_one_of_comp_normUnits hu hφs fun x hx => ?_
    have h1 := h.trivial_one hx
    have h1' := h'.trivial_one hx
    rw [he, MonoidHom.mem_ker, twistChar_apply, MonoidHom.mem_ker.mp h1, one_mul] at h1'
    exact h1'
  have hφo := isOpen_ker_detChar K 2 _ hφs
  have ho := isOpen_ker_detChar K 2 _ (isSmoothChar_inv hχ')
  have heq : detChar K 2 (χ' * χ⁻¹) * detChar K 2 χ'⁻¹ = detChar K 2 χ⁻¹ := by
    refine MonoidHom.ext fun g => ?_
    simp only [detChar, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.inv_apply]
    rw [mul_right_comm, mul_inv_cancel, one_mul]
  unfold levelZeroTwistRep
  rw [levelZeroSC_congr hu he h' (h.twistChar hu hφ)]
  refine ((levelZeroSC_twistChar_iso hu h hφ hφo).twist _ ho).trans ?_
  refine ((levelZeroSC hu h).twist_twist_iso _ hφo _ ho (isOpen_ker_mul hφo ho)).trans ?_
  exact (levelZeroSC hu h).twist_congr_iso _ _ _ heq

/-- **The twist rule.** The twist of the representation of $(\xi, \chi)$ by $\psi \circ \det$ is the representation of $(\xi \otimes \psi_L, \chi \psi^{-1})$. -/
theorem levelZeroTwistRep_twist_iso {χ : Kˣ →* ℂˣ} (hχ : IsSmoothChar K χ)
    (h : IsLevelZeroMinimal (twistChar K L ξ χ)) {ψ : Kˣ →* ℂˣ} (hψ : IsSmoothChar K ψ)
    (h' : IsLevelZeroMinimal (twistChar K L (twistChar K L ξ ψ) (χ * ψ⁻¹))) :
    ((levelZeroTwistRep hu ξ hχ h).twist (detChar K 2 ψ) (isOpen_ker_detChar K 2 ψ hψ)).Iso
      (levelZeroTwistRep hu (twistChar K L ξ ψ) (isSmoothChar_mul_inv hχ hψ) h') := by
  have ho := isOpen_ker_detChar K 2 _ (isSmoothChar_inv hχ)
  have hψo := isOpen_ker_detChar K 2 ψ hψ
  have heq : detChar K 2 χ⁻¹ * detChar K 2 ψ = detChar K 2 (χ * ψ⁻¹)⁻¹ := by
    refine MonoidHom.ext fun g => ?_
    simp only [detChar, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.inv_apply]
    rw [mul_inv, inv_inv]
  unfold levelZeroTwistRep
  rw [levelZeroSC_congr hu (twistChar_twistChar_mul_inv ξ χ ψ) h' h]
  refine ((levelZeroSC hu h).twist_twist_iso _ ho _ hψo (isOpen_ker_mul ho hψo)).trans ?_
  exact (levelZeroSC hu h).twist_congr_iso _ _ _ heq

/-- **The contragredient rule.** An irreducible representation isomorphic to the contragredient of the representation of $(\xi, \chi)$ is isomorphic to the representation of $(\xi^{-1}, \chi^{-1})$. -/
theorem levelZeroTwistRep_inv_iso {χ : Kˣ →* ℂˣ} (hχ : IsSmoothChar K χ)
    (h : IsLevelZeroMinimal (twistChar K L ξ χ)) (h' : IsLevelZeroMinimal (twistChar K L ξ⁻¹ χ⁻¹))
    {π' : SmoothRep (GL (Fin 2) K)} (hπ' : π'.IsIrreducible)
    (hiso : π'.Iso (levelZeroTwistRep hu ξ hχ h).contragredient) :
    π'.Iso (levelZeroTwistRep hu ξ⁻¹ (isSmoothChar_inv hχ) h') := by
  have heq : detChar K 2 χ⁻¹⁻¹ = (detChar K 2 χ⁻¹)⁻¹ := by
    refine MonoidHom.ext fun g => ?_
    simp [detChar]
  have hθ' : IsOpen (((detChar K 2 χ⁻¹)⁻¹).ker : Set (GL (Fin 2) K)) :=
    heq ▸ isOpen_ker_detChar K 2 χ⁻¹⁻¹ (isSmoothChar_inv (isSmoothChar_inv hχ))
  unfold levelZeroTwistRep
  rw [levelZeroSC_congr hu (twistChar_inv_inv ξ χ) h' h.inv]
  exact (((levelZeroSC hu h.inv).twist_congr_iso _ _ hθ' heq).trans
    (levelZeroSC_inv_twist_iso hu h _ _ hθ' hπ' hiso)).symm

/-- The representation of $(\xi \circ \tau, \chi)$ is the representation of $(\xi, \chi)$, for each $K$-automorphism $\tau$ of $L$. -/
theorem levelZeroTwistRep_comp_unitsMap (τ : L ≃ₐ[K] L) {χ : Kˣ →* ℂˣ} (hχ : IsSmoothChar K χ)
    (h : IsLevelZeroMinimal (twistChar K L ξ χ))
    (h' : IsLevelZeroMinimal (twistChar K L (ξ.comp (unitsMap τ)) χ)) :
    levelZeroTwistRep hu (ξ.comp (unitsMap τ)) hχ h' = levelZeroTwistRep hu ξ hχ h := by
  unfold levelZeroTwistRep
  rw [levelZeroSC_congr hu (twistChar_comp_unitsMap_aut τ ξ χ) h' (h.comp_unitsMap τ),
    levelZeroSC_comp_unitsMap hu τ h]

end Witness

section Pairs

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

namespace TamePair

/-- A pair $(L/K, \xi)$ has level zero when $L/K$ is unramified and $\xi \otimes \chi_L$ is minimal of level zero for a smooth character $\chi$ of $K^\times$. -/
def IsLevelZero (P : TamePair K) : Prop :=
  IsUnramifiedExt K P.L ∧
    ∃ χ : Kˣ →* ℂˣ, IsSmoothChar K χ ∧ IsLevelZeroMinimal (twistChar K P.L P.ξ χ)

/-- A twist of a pair of level zero has level zero. -/
theorem IsLevelZero.twist {P : TamePair K} (h : P.IsLevelZero) (ψ : Kˣ →* ℂˣ)
    (hψ : IsSmoothChar K ψ) : (P.twist ψ hψ).IsLevelZero := by
  obtain ⟨hu, χ, hχ, hm⟩ := h
  refine ⟨hu, χ * ψ⁻¹, isSmoothChar_mul_inv hχ hψ, ?_⟩
  change IsLevelZeroMinimal (twistChar K P.L (twistChar K P.L P.ξ ψ) (χ * ψ⁻¹))
  rwa [twistChar_twistChar_mul_inv]

/-- The inverse of a pair of level zero has level zero. -/
theorem IsLevelZero.inv {P : TamePair K} (h : P.IsLevelZero) : P.inv.IsLevelZero := by
  obtain ⟨hu, χ, hχ, hm⟩ := h
  refine ⟨hu, χ⁻¹, isSmoothChar_inv hχ, ?_⟩
  change IsLevelZeroMinimal (twistChar K P.L P.ξ⁻¹ χ⁻¹)
  rw [twistChar_inv_inv]
  exact hm.inv

/-- A pair isomorphic to a pair of level zero has level zero. -/
theorem IsLevelZero.of_iso {P Q : TamePair K} (h : P.IsLevelZero) (hPQ : P.Iso Q) :
    Q.IsLevelZero := by
  obtain ⟨LP, ξP, admP⟩ := P
  obtain ⟨LQ, ξQ, admQ⟩ := Q
  obtain ⟨j, hj⟩ := hPQ.symm
  have hL : LQ = LP := eq_of_algEquiv j
  subst hL
  obtain ⟨j', hj'⟩ : ∃ j' : LQ ≃ₐ[K] LQ, ξQ = ξP.comp (unitsMap j') := ⟨j, hj⟩
  clear hj j hPQ
  subst hj'
  obtain ⟨hu, χ, hχ, hm⟩ := h
  refine ⟨hu, χ, hχ, ?_⟩
  change IsLevelZeroMinimal (twistChar K LQ (ξP.comp (unitsMap j')) χ)
  rw [twistChar_comp_unitsMap_aut]
  exact hm.comp_unitsMap j'

/-- A pair that is not of level zero has no twist of level zero. -/
theorem not_isLevelZero_twist {P : TamePair K} (h : ¬ P.IsLevelZero) (ψ : Kˣ →* ℂˣ)
    (hψ : IsSmoothChar K ψ) : ¬ (P.twist ψ hψ).IsLevelZero := fun h' =>
  h ((h'.twist ψ⁻¹ (isSmoothChar_inv hψ)).of_iso (P.twist_twist_inv ψ hψ (isSmoothChar_inv hψ)))

/-- A pair that is not of level zero has an inverse not of level zero. -/
theorem not_isLevelZero_inv {P : TamePair K} (h : ¬ P.IsLevelZero) : ¬ P.inv.IsLevelZero :=
  fun h' => h (h'.inv.of_iso P.inv_inv)

/-- The representation of a pair of level zero, for a chosen witness $\chi$. -/
noncomputable def levelZeroSCRep (P : TamePair K) (h : P.IsLevelZero) : SmoothRep (GL (Fin 2) K) :=
  levelZeroTwistRep h.1 P.ξ h.2.choose_spec.1 h.2.choose_spec.2

/-- The representation of a pair of level zero is irreducible, admissible and supercuspidal. -/
theorem levelZeroSCRep_props (P : TamePair K) (h : P.IsLevelZero) :
    (P.levelZeroSCRep h).IsIrreducible ∧ (P.levelZeroSCRep h).IsAdmissible ∧
      (P.levelZeroSCRep h).IsSupercuspidal (scalarGL K 2) :=
  levelZeroTwistRep_props h.1 P.ξ _ _

/-- The representation of a pair of level zero is the representation of any witness. -/
theorem levelZeroSCRep_iso {P : TamePair K} (h : P.IsLevelZero)
    {χ : Kˣ →* ℂˣ} (hχ : IsSmoothChar K χ) (hm : IsLevelZeroMinimal (twistChar K P.L P.ξ χ)) :
    (P.levelZeroSCRep h).Iso (levelZeroTwistRep h.1 P.ξ hχ hm) :=
  levelZeroTwistRep_iso h.1 P.ξ hχ h.2.choose_spec.1 hm h.2.choose_spec.2

/-- The class $\pi_\xi$ of a pair of level zero. -/
noncomputable def levelZeroClass (P : TamePair K) (h : P.IsLevelZero) :
    IrrSmooth (GL (Fin 2) K) :=
  IrrSmooth.mk ⟨P.levelZeroSCRep h, (P.levelZeroSCRep_props h).1, (P.levelZeroSCRep_props h).2.1⟩

/-- A representation lies in the class of a pair of level zero exactly when it is isomorphic to its representation. -/
theorem mk_eq_levelZeroClass_iff {P : TamePair K} (h : P.IsLevelZero) (π : IrrRep (GL (Fin 2) K)) :
    IrrSmooth.mk π = P.levelZeroClass h ↔ π.1.Iso (P.levelZeroSCRep h) :=
  mk_eq_mk_iff_iso

/-- The class of a pair of level zero is supercuspidal. -/
theorem levelZeroClass_mem_scClasses {P : TamePair K} (h : P.IsLevelZero) :
    P.levelZeroClass h ∈ scClasses K :=
  ⟨_, rfl, (P.levelZeroSCRep_props h).2.2⟩

/-- Each representation in the class of a pair of level zero has central character $\xi|_{K^\times}$. -/
theorem hasCentralChar_of_mk_eq_levelZeroClass {P : TamePair K} (h : P.IsLevelZero)
    (π : IrrRep (GL (Fin 2) K)) (hπ : IrrSmooth.mk π = P.levelZeroClass h) :
    π.1.HasCentralChar (P.ξ.comp (Units.map (algebraMap K P.L).toMonoidHom)) :=
  SmoothRep.HasCentralChar.of_iso ((mk_eq_levelZeroClass_iff h π).1 hπ)
    (hasCentralChar_levelZeroTwistRep h.1 P.ξ _ _)

/-- **Isomorphic pairs have the same class.** -/
theorem levelZeroClass_eq_of_iso {P Q : TamePair K} (hP : P.IsLevelZero)
    (hQ : Q.IsLevelZero) (hPQ : P.Iso Q) : P.levelZeroClass hP = Q.levelZeroClass hQ := by
  obtain ⟨LP, ξP, admP⟩ := P
  obtain ⟨LQ, ξQ, admQ⟩ := Q
  obtain ⟨j, hj⟩ := hPQ.symm
  have hL : LQ = LP := eq_of_algEquiv j
  subst hL
  obtain ⟨j', hj'⟩ : ∃ j' : LQ ≃ₐ[K] LQ, ξQ = ξP.comp (unitsMap j') := ⟨j, hj⟩
  clear hj j hPQ
  subst hj'
  refine mk_eq_mk_iff_iso.2 (SmoothRep.Iso.symm ?_)
  have hm : IsLevelZeroMinimal (twistChar K LQ (ξP.comp (unitsMap j')) hP.2.choose) := by
    rw [twistChar_comp_unitsMap_aut]
    exact hP.2.choose_spec.2.comp_unitsMap j'
  refine (levelZeroSCRep_iso hQ hP.2.choose_spec.1 hm).trans ?_
  rw [levelZeroTwistRep_comp_unitsMap hQ.1 ξP j' hP.2.choose_spec.1 hP.2.choose_spec.2 hm]
  exact SmoothRep.Iso.refl _

/-- **The twist rule for the pairs of level zero.** -/
theorem levelZeroClass_twist {P : TamePair K} (h : P.IsLevelZero)
    (ψ : Kˣ →* ℂˣ) (hψ : IsSmoothChar K ψ) {y : IrrSmooth (GL (Fin 2) K)}
    (hy : IrrSmooth.IsTwist y (P.levelZeroClass h) (detChar K 2 ψ) (isOpen_ker_detChar K 2 ψ hψ)) :
    y = (P.twist ψ hψ).levelZeroClass (h.twist ψ hψ) := by
  obtain ⟨π, π', hπ, rfl, hπ'⟩ := hy
  rw [mk_eq_levelZeroClass_iff] at hπ
  rw [mk_eq_levelZeroClass_iff]
  have hm : IsLevelZeroMinimal (twistChar K P.L (twistChar K P.L P.ξ ψ) (h.2.choose * ψ⁻¹)) := by
    rw [twistChar_twistChar_mul_inv]
    exact h.2.choose_spec.2
  refine hπ'.trans ((hπ.twist _ _).trans ?_)
  refine (levelZeroTwistRep_twist_iso h.1 P.ξ h.2.choose_spec.1 h.2.choose_spec.2 hψ hm).trans ?_
  exact (levelZeroSCRep_iso (h.twist ψ hψ) (isSmoothChar_mul_inv h.2.choose_spec.1 hψ) hm).symm

/-- **The contragredient rule for the pairs of level zero.** -/
theorem levelZeroClass_inv {P : TamePair K} (h : P.IsLevelZero)
    {y : IrrSmooth (GL (Fin 2) K)} (hy : IrrSmooth.IsContragredient y (P.levelZeroClass h)) :
    y = P.inv.levelZeroClass h.inv := by
  obtain ⟨π, π', hπ, rfl, hπ'⟩ := hy
  rw [mk_eq_levelZeroClass_iff] at hπ
  rw [mk_eq_levelZeroClass_iff]
  have hm : IsLevelZeroMinimal (twistChar K P.L P.ξ⁻¹ h.2.choose⁻¹) := by
    rw [twistChar_inv_inv]
    exact h.2.choose_spec.2.inv
  refine (levelZeroTwistRep_inv_iso h.1 P.ξ h.2.choose_spec.1 h.2.choose_spec.2 hm π'.2.1
    (hπ'.trans (iso_contragredient_of_iso hπ))).trans ?_
  exact (levelZeroSCRep_iso h.inv (isSmoothChar_inv h.2.choose_spec.1) hm).symm

end TamePair

open Classical in
/-- The map that is $\pi_\xi$ of `Langlands.LocalGL2.TamePair.levelZeroClass` on the pairs of level zero and $\sigma$ on the other pairs. -/
noncomputable def withLevelZero (σ : TamePair K → IrrSmooth (GL (Fin 2) K)) (P : TamePair K) :
    IrrSmooth (GL (Fin 2) K) :=
  if h : P.IsLevelZero then P.levelZeroClass h else σ P

/-- The value of `withLevelZero` at a pair of level zero. -/
theorem withLevelZero_of_isLevelZero (σ : TamePair K → IrrSmooth (GL (Fin 2) K)) {P : TamePair K}
    (h : P.IsLevelZero) : withLevelZero σ P = P.levelZeroClass h := by
  simp [withLevelZero, h]

/-- The value of `withLevelZero` at a pair not of level zero. -/
theorem withLevelZero_of_not_isLevelZero (σ : TamePair K → IrrSmooth (GL (Fin 2) K))
    {P : TamePair K} (h : ¬ P.IsLevelZero) : withLevelZero σ P = σ P := by
  simp [withLevelZero, h]

/-- **The construction at level zero** (Bushnell and Henniart, The local Langlands conjecture for GL(2), 19.1 and 19.3, at level zero). If $\sigma$ satisfies the rules of `Langlands.LocalGL2.UncoveredConstruction` on the pairs that are not covered and not of level zero, then `withLevelZero σ` satisfies `Langlands.LocalGL2.UncoveredConstruction`. -/
theorem uncoveredConstruction_withLevelZero {σ : TamePair K → IrrSmooth (GL (Fin 2) K)}
    (hσ : ∀ P : TamePair K, ¬ Covered K P → ¬ P.IsLevelZero →
      σ P ∈ scClasses K ∧
      (∀ π : IrrRep (GL (Fin 2) K), IrrSmooth.mk π = σ P →
        π.1.HasCentralChar (P.ξ.comp (Units.map (algebraMap K P.L).toMonoidHom))) ∧
      (∀ (χ : Kˣ →* ℂˣ) (hχ : IsSmoothChar K χ) y,
        IrrSmooth.IsTwist y (σ P) (detChar K 2 χ) (isOpen_ker_detChar K 2 χ hχ) →
          y = σ (P.twist χ hχ)) ∧
      ∀ y, IrrSmooth.IsContragredient y (σ P) → y = σ P.inv) :
    UncoveredConstruction K (withLevelZero σ) := by
  intro P hP
  by_cases h : P.IsLevelZero
  · rw [withLevelZero_of_isLevelZero σ h]
    refine ⟨TamePair.levelZeroClass_mem_scClasses h,
      TamePair.hasCentralChar_of_mk_eq_levelZeroClass h, fun χ hχ y hy => ?_, fun y hy => ?_⟩
    · rw [withLevelZero_of_isLevelZero σ (h.twist χ hχ)]
      exact TamePair.levelZeroClass_twist h χ hχ hy
    · rw [withLevelZero_of_isLevelZero σ h.inv]
      exact TamePair.levelZeroClass_inv h hy
  · obtain ⟨h1, h2', h3, h4⟩ := hσ P hP h
    rw [withLevelZero_of_not_isLevelZero σ h]
    refine ⟨h1, h2', fun χ hχ y hy => ?_, fun y hy => ?_⟩
    · rw [withLevelZero_of_not_isLevelZero σ (TamePair.not_isLevelZero_twist h χ hχ)]
      exact h3 χ hχ y hy
    · rw [withLevelZero_of_not_isLevelZero σ (TamePair.not_isLevelZero_inv h)]
      exact h4 y hy

end Pairs

end Langlands.LocalGL2
