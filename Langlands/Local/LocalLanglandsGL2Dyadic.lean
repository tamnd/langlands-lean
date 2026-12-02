/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.LocalLanglandsGL2Explicit
import Langlands.Local.LevelZeroDistinct
import Langlands.Local.RectifierProof
import Langlands.Local.ExhaustionTame

/-!
# The local Langlands correspondence for $GL_2$ at $p = 2$: reduction to positive level

This file shrinks the hypothesis `Langlands.LocalLanglandsGL2Dyadic`. For every $p$, including $p = 2$, it builds the correspondence on the classes that are not supercuspidal and on the supercuspidal classes of level zero. What is left at $p = 2$ is a bijection between the supercuspidal classes that are not of level zero and the irreducible classes that are not of level zero.

## Main definitions

* `Langlands.LocalGL2.levelZeroClasses`: the classes $\pi_\xi$ of the pairs $(L/K, \xi)$ of level zero. These are the twists of the supercuspidal representations of depth zero.
* `Langlands.LocalGL2.levelZeroParams`: the classes of the tame parameters $\sigma(L, \xi)$ of the pairs of level zero.
* `Langlands.LocalGL2.IsSupercuspidalEquiv`: the properties of a bijection from the supercuspidal classes to the irreducible classes.
* `Langlands.LocalGL2.IsPositiveLevelEquiv`: the same properties for a bijection between the classes that are not of level zero.
* `Langlands.LocalLanglandsGL2DyadicSupercuspidal`: at $p = 2$ there is a bijection with `Langlands.LocalGL2.IsSupercuspidalEquiv`.
* `Langlands.LocalLanglandsGL2DyadicPositiveLevel`: at $p = 2$ there is a bijection with `Langlands.LocalGL2.IsPositiveLevelEquiv`.

## Main results

* `Langlands.LocalGL2.trivial_unitFilt_one_of_comp_normUnits`: for $L/K$ unramified and $\varphi$ smooth, if $\varphi \circ N_{L/K}$ is trivial on $U^1_L$, then $\varphi$ is trivial on $U^1_K$. This holds for all $p$.
* `Langlands.LocalGL2.TamePair.levelZeroClass_twist'`, `Langlands.LocalGL2.TamePair.levelZeroClass_inv'`: the twist and contragredient rules for the classes of level zero, for all $p$.
* `Langlands.LocalGL2.exists_isSupercuspidalEquiv_of_isPositiveLevelEquiv`: a bijection off level zero extends to all supercuspidal classes. On level zero it is $\pi_{\xi \mu_L} \mapsto \sigma(L, \xi)$, with $\mu$ the unramified character $x \mapsto i^{\mathrm{ord}(x)}$.
* `Langlands.LocalGL2.exists_isLanglandsMap_of_isSupercuspidalEquiv`: a bijection on the supercuspidal classes glues with `Langlands.LocalGL2.nsEquiv` to a Langlands map.
* `Langlands.localLanglandsGL2_of_isSupercuspidalEquiv`: the body of `Langlands.LocalLanglandsGL2` for $K$ from such a bijection, for all $p$.
* `Langlands.localLanglandsGL2_of_dyadicSupercuspidal`, `Langlands.localLanglandsGL2_of_dyadicPositiveLevel`: `Langlands.LocalLanglandsGL2` from the smaller hypotheses.

## Proof notes

The proof for $p$ odd uses $2 \ne 0$ only in two places on the supercuspidal side: the tame parametrization of all supercuspidals, and the fact that a character $\varphi$ with $\varphi \circ N_{L/K}$ trivial on $U^1_L$ is trivial on $U^1_K$. The second fact holds for all $p$ when $\varphi$ is smooth. Choose $\beta \in \mathcal{O}_L$ with $\beta + \sigma(\beta) = 1$. It exists because the residue extension is separable. For $u = 1 + x \in U^m_K$ with $m \ge 1$, the norm of $b = 1 + x \beta$ is $1 + x + x^2 N(\beta)$, so $u N(b)^{-1} \in U^{m+1}_K$. A downward induction from the conductor of $\varphi$ gives the claim. With this, the results of `Langlands.Local.LevelZeroUncovered` hold without $2 \ne 0$.

On the Galois side, the unramified character $\mu(x) = i^{\mathrm{ord}(x)}$ of $K^\times$ satisfies $\mu^2 = \kappa_{L/K}$ for $L/K$ unramified, and $(\mu \circ N_{L/K})^2 = 1$. So the central character of $\pi_{\xi \mu_L}$ is $\kappa_{L/K} \xi|_{K^\times}$, which is the determinant of $\sigma(L, \xi)$. Twists and contragredients commute with $\xi \mapsto \xi \mu_L$. The pairs of level zero up to isomorphism are a common index set for the two level zero sets, and `Langlands.LocalGL2.exists_equiv_glue` glues the two bijections.

## Still open

* `Langlands.LocalLanglandsGL2DyadicPositiveLevel`. It asks for the correspondence on the supercuspidals at $p = 2$ that are not twists of depth zero: the unramified pairs of positive level, the ramified (wild) pairs and the primitive representations. It also asks that this set is stable under contragredients. That is true, but the proof needs $\check{\check\pi} \cong \pi$, which is not in the library. `Langlands.Local.LocalLanglandsGL2DyadicSplit` splits it into a dihedral part and a primitive part.
* The true correspondence satisfies `Langlands.LocalLanglandsGL2DyadicPositiveLevel`, since it sends the depth zero supercuspidals to the unramified tame parameters (Bushnell and Henniart, 34.4). This implication is not proved here.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Grundlehren 335, Springer, 2006.
* P. C. Kutzko, *The Langlands conjecture for GL_2 of a local field*, Ann. of Math. 112 (1980).
-/

universe u

namespace Langlands

open Langlands.WeilGroup Langlands.WeilGroup.FiniteExt ValuativeRel

namespace LocalGL2

open GL2 LocalGL1 SmoothRep

section Norm

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
  [Algebra.IsSeparable K L]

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

/-- **Characters trivial on the norms of $U^1_L$, for all $p$.** Let $L/K$ be unramified and $\varphi$ a smooth character of $K^\times$. If $\varphi \circ N_{L/K}$ is trivial on $U^1_L$, then $\varphi$ is trivial on $U^1_K$. This replaces `Langlands.LocalGL2.trivial_one_of_comp_normUnits`, which needs $2 \ne 0$ in $k_K$. -/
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

/-- For $L/K$ unramified, the quadratic character $\kappa_{L/K}$ is $\mu^2$, with $\mu(x) = i^{\mathrm{ord}(x)}$. Both are $(-1)^{\mathrm{ord}(x)}$. -/
theorem quadChar_eq_rectUnr_sq (hu : IsUnramifiedExt K L) {art : Kˣ ≃ₜ* WeilGroup.Ab K}
    (hart : IsLocalArtinMap K art) (a : Kˣ) : quadChar L art a = rectUnr K a ^ 2 := by
  have hI : Units.mk0 Complex.I Complex.I_ne_zero ^ 2 = -1 := Units.ext (by simp [sq])
  have hκ := rect_kappa_eq_one_iff (quadChar L art) hu (rect_quadChar_sign L art)
    (fun a => (quadChar_eq_one_iff hart a).trans MonoidHom.mem_range) a
  rw [rectUnr_apply, sq, ← mul_zpow, ← sq, hI]
  rcases Int.even_or_odd (ord K (a : K)) with h | h
  · rw [h.neg_one_zpow]
    exact hκ.2 h
  · rw [h.neg_one_zpow]
    exact (rect_quadChar_sign L art a).resolve_left fun h1 => (Int.not_even_iff_odd.2 h) (hκ.1 h1)

/-- For $L/K$ unramified, the restriction of $\xi \mu_L$ to $K^\times$ is $\kappa_{L/K} \xi|_{K^\times}$. -/
theorem twistChar_rectUnr_comp_algebraMap (hu : IsUnramifiedExt K L)
    {art : Kˣ ≃ₜ* WeilGroup.Ab K} (hart : IsLocalArtinMap K art) (ξ : Lˣ →* ℂˣ) :
    (twistChar K L ξ (rectUnr K)).comp (Units.map (algebraMap K L).toMonoidHom) =
      quadChar L art * ξ.comp (Units.map (algebraMap K L).toMonoidHom) := by
  refine MonoidHom.ext fun a => ?_
  rw [MonoidHom.comp_apply, twistChar_apply, rect_normUnits_algebraMap, map_pow,
    MonoidHom.mul_apply, MonoidHom.comp_apply, quadChar_eq_rectUnr_sq hu hart a, mul_comm]

end Norm

section Witness

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
  [Algebra.IsSeparable K L]
variable (hu : IsUnramifiedExt K L) (ξ : Lˣ →* ℂˣ)

/-- **The representation does not depend on the witness, for all $p$.** This is `Langlands.LocalGL2.levelZeroTwistRep_iso` without $2 \ne 0$, through `Langlands.LocalGL2.trivial_unitFilt_one_of_comp_normUnits`. -/
theorem levelZeroTwistRep_iso' {χ χ' : Kˣ →* ℂˣ} (hχ : IsSmoothChar K χ)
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
  refine ((levelZeroSC hu h).twist_twist_iso _ hφo _ ho (Langlands.isOpen_ker_mul hφo ho)).trans ?_
  exact (levelZeroSC hu h).twist_congr_iso _ _ _ heq

end Witness

section Pairs

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

attribute [local instance] TamePair.quad TamePair.sep

namespace TamePair

/-- The representation of a pair of level zero is the representation of any witness, for all $p$. -/
theorem levelZeroSCRep_iso' {P : TamePair K} (h : P.IsLevelZero) {χ : Kˣ →* ℂˣ}
    (hχ : IsSmoothChar K χ) (hm : IsLevelZeroMinimal (twistChar K P.L P.ξ χ)) :
    (P.levelZeroSCRep h).Iso (levelZeroTwistRep h.1 P.ξ hχ hm) :=
  levelZeroTwistRep_iso' h.1 P.ξ hχ h.2.choose_spec.1 hm h.2.choose_spec.2

/-- **Isomorphic pairs of level zero have the same class**, for all $p$. -/
theorem levelZeroClass_eq_of_iso' {P Q : TamePair K} (hP : P.IsLevelZero) (hQ : Q.IsLevelZero)
    (hPQ : P.Iso Q) : P.levelZeroClass hP = Q.levelZeroClass hQ := by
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
  refine (levelZeroSCRep_iso' hQ hP.2.choose_spec.1 hm).trans ?_
  rw [levelZeroTwistRep_comp_unitsMap hQ.1 ξP j' hP.2.choose_spec.1 hP.2.choose_spec.2 hm]
  exact SmoothRep.Iso.refl _

/-- **The twist rule for the pairs of level zero**, for all $p$. -/
theorem levelZeroClass_twist' {P : TamePair K} (h : P.IsLevelZero) (ψ : Kˣ →* ℂˣ)
    (hψ : IsSmoothChar K ψ) {y : IrrSmooth (GL (Fin 2) K)}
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
  exact (levelZeroSCRep_iso' (h.twist ψ hψ) (isSmoothChar_mul_inv h.2.choose_spec.1 hψ) hm).symm

/-- **The contragredient rule for the pairs of level zero**, for all $p$. -/
theorem levelZeroClass_inv' {P : TamePair K} (h : P.IsLevelZero)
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
  exact (levelZeroSCRep_iso' h.inv (isSmoothChar_inv h.2.choose_spec.1) hm).symm

/-- Twists of a pair commute up to isomorphism. -/
theorem twist_comm_iso (P : TamePair K) (χ : Kˣ →* ℂˣ) (hχ : IsSmoothChar K χ)
    (ψ : Kˣ →* ℂˣ) (hψ : IsSmoothChar K ψ) :
    ((P.twist χ hχ).twist ψ hψ).Iso ((P.twist ψ hψ).twist χ hχ) := by
  refine ⟨AlgEquiv.refl, MonoidHom.ext fun (x : P.Lˣ) => ?_⟩
  change twistChar K P.L (twistChar K P.L P.ξ χ) ψ x =
    twistChar K P.L (twistChar K P.L P.ξ ψ) χ (unitsMap (AlgEquiv.refl : P.L ≃ₐ[K] P.L) x)
  rw [twistChar_twistChar, twistChar_twistChar, mul_comm χ ψ]
  exact congrArg (twistChar K P.L P.ξ (ψ * χ)) (Units.ext rfl)

/-- For $L/K$ unramified, twisting twice by $\mu(x) = i^{\mathrm{ord}(x)}$ gives back the pair, since $(\mu \circ N_{L/K})^2 = 1$. -/
theorem twist_rectUnr_twist_rectUnr_iso {P : TamePair K} (hu : IsUnramifiedExt K P.L) :
    ((P.twist (rectUnr K) isSmoothChar_rectUnr).twist (rectUnr K) isSmoothChar_rectUnr).Iso P := by
  refine ⟨AlgEquiv.refl, MonoidHom.ext fun (x : P.Lˣ) => ?_⟩
  change twistChar K P.L (twistChar K P.L P.ξ (rectUnr K)) (rectUnr K) x =
    P.ξ (unitsMap (AlgEquiv.refl : P.L ≃ₐ[K] P.L) x)
  have h := congrArg (fun f => f x) (rectUnr_normUnits_inv (F := K) (E := P.L) hu)
  simp only [MonoidHom.inv_apply, MonoidHom.comp_apply] at h
  have h1 := mul_inv_cancel (rectUnr K (normUnits K P.L x))
  rw [h] at h1
  rw [twistChar_apply, twistChar_apply, mul_assoc, h1, mul_one]
  exact congrArg P.ξ (Units.ext rfl)

/-- For $L/K$ unramified, the inverse of the twist by $\mu$ is the twist by $\mu$ of the inverse. -/
theorem inv_twist_rectUnr_iso {P : TamePair K} (hu : IsUnramifiedExt K P.L) :
    (P.twist (rectUnr K) isSmoothChar_rectUnr).inv.Iso (P.inv.twist (rectUnr K) isSmoothChar_rectUnr) := by
  refine ⟨AlgEquiv.refl, MonoidHom.ext fun (x : P.Lˣ) => ?_⟩
  change (twistChar K P.L P.ξ (rectUnr K))⁻¹ x =
    twistChar K P.L P.ξ⁻¹ (rectUnr K) (unitsMap (AlgEquiv.refl : P.L ≃ₐ[K] P.L) x)
  have h := congrArg (fun f => f x) (rectUnr_normUnits_inv (F := K) (E := P.L) hu)
  simp only [MonoidHom.inv_apply, MonoidHom.comp_apply] at h
  rw [MonoidHom.inv_apply, twistChar_apply, twistChar_apply, mul_inv, h, MonoidHom.inv_apply]
  exact congrArg (fun z => (P.ξ z)⁻¹ * rectUnr K (normUnits K P.L z)) (Units.ext rfl)

/-- For pairs of level zero, the tame parameters are isomorphic exactly when the pairs are. Both fields are the unramified quadratic extension. -/
theorem mk_param_eq_iff_of_isLevelZero {P Q : TamePair K} (hP : P.IsLevelZero)
    (hQ : Q.IsLevelZero) : WDIso.mk P.param = WDIso.mk Q.param ↔ P.Iso Q := by
  obtain ⟨L, ξ, hξ⟩ := P
  obtain ⟨L', ξ', hξ'⟩ := Q
  have hL : L = L' := uniqueUnramifiedQuad_holds L L' hP.1 hQ.1
  subst hL
  constructor
  · intro h
    exact exists_algEquiv_of_tameParam_iso (artinCompat_holds K L).1 (isLocalArtinMap_artOf L)
      hξ.smooth hξ'.smooth (Quotient.exact h)
  · rintro ⟨j, hj⟩
    exact Quotient.sound (tameParam_iso (artinCompat_holds K L).1 (isLocalArtinMap_artOf L)
      hξ.smooth hξ'.smooth j hj)

end TamePair

variable (K) in
/-- The classes of the supercuspidal representations of level zero: the classes $\pi_\xi$ of the pairs $(L/K, \xi)$ of level zero. These are the twists of the supercuspidal representations of depth zero. -/
def levelZeroClasses : Set (IrrSmooth (GL (Fin 2) K)) :=
  {x | ∃ (P : TamePair K) (h : P.IsLevelZero), P.levelZeroClass h = x}

variable (K) in
/-- The classes of the tame parameters $\sigma(L, \xi)$ of the pairs $(L/K, \xi)$ of level zero. -/
def levelZeroParams : Set (WDIso K 2) :=
  {y | ∃ P : TamePair K, P.IsLevelZero ∧ WDIso.mk P.param = y}

variable (K) in
/-- The isomorphism of pairs, on the pairs of level zero. -/
def levelZeroSetoid : Setoid {P : TamePair K // P.IsLevelZero} where
  r P Q := P.1.Iso Q.1
  iseqv := ⟨fun P => (TamePair.setoid (K := K)).iseqv.refl P.1, fun h => h.symm,
    fun h h' => h.trans h'⟩

/-- If a twist of $x$ is of level zero, then $x$ is of level zero. -/
theorem mem_levelZeroClasses_of_isTwist {x y : IrrSmooth (GL (Fin 2) K)} {χ : Kˣ →* ℂˣ}
    (hχ : IsSmoothChar K χ)
    (hxy : IrrSmooth.IsTwist y x (detChar K 2 χ) (isOpen_ker_detChar K 2 χ hχ))
    (hy : y ∈ levelZeroClasses K) : x ∈ levelZeroClasses K := by
  obtain ⟨π, π', rfl, rfl, hiso⟩ := hxy
  obtain ⟨P, hP, hPy⟩ := hy
  have heq : (detChar K 2 χ)⁻¹ = detChar K 2 χ⁻¹ := by
    refine MonoidHom.ext fun g => ?_
    simp [detChar]
  have hθ' : IsOpen (((detChar K 2 χ)⁻¹).ker : Set (GL (Fin 2) K)) := by
    rw [heq]
    exact isOpen_ker_detChar K 2 χ⁻¹ (isSmoothChar_inv hχ)
  have h1 := iso_twist_inv_of_iso _ hθ' hiso.symm
  have h2 : π.1.Iso (π'.1.twist (detChar K 2 χ⁻¹)
      (isOpen_ker_detChar K 2 χ⁻¹ (isSmoothChar_inv hχ))) :=
    h1.trans (π'.1.twist_congr_iso _ _ _ heq)
  exact ⟨P.twist χ⁻¹ (isSmoothChar_inv hχ), hP.twist _ _,
    (TamePair.levelZeroClass_twist' hP χ⁻¹ (isSmoothChar_inv hχ) ⟨π', π, hPy.symm, rfl, h2⟩).symm⟩

variable (K) in
/-- The properties of a bijection $e$ from the supercuspidal classes to the irreducible classes: central characters, twists and contragredients, and the stability of the supercuspidal classes under contragredients. -/
def IsSupercuspidalEquiv (art : Kˣ ≃ₜ* WeilGroup.Ab K)
    (es : {x // x ∈ scClasses K} ≃ {y // y ∈ irrClasses K}) : Prop :=
  (∀ (π : IrrRep (GL (Fin 2) K)) (hπ : IrrSmooth.mk π ∈ scClasses K) (ω : Kˣ →* ℂˣ),
      π.1.HasCentralChar ω → ∀ ρ : WeilDeligneRep K 2, WDIso.mk ρ = (es ⟨_, hπ⟩).1 →
        CharCorrespond K art ω ρ.det) ∧
    (∀ x (hx : x ∈ scClasses K) y (hy : y ∈ scClasses K) (χ : Kˣ →* ℂˣ)
      (hχ : IsSmoothChar K χ),
      IrrSmooth.IsTwist y x (detChar K 2 χ) (isOpen_ker_detChar K 2 χ hχ) →
        ∀ φ : WeilGroup K →* ℂˣ, CharCorrespond K art χ φ →
          WDIso.IsTwist (es ⟨y, hy⟩).1 (es ⟨x, hx⟩).1 φ) ∧
    (∀ x (hx : x ∈ scClasses K) y (hy : y ∈ scClasses K), IrrSmooth.IsContragredient y x →
      WDIso.IsDual (es ⟨y, hy⟩).1 (es ⟨x, hx⟩).1) ∧
    ∀ x y, x ∈ scClasses K → IrrSmooth.IsContragredient y x → y ∈ scClasses K

variable (K) in
/-- The properties of a bijection $e$ from the supercuspidal classes not of level zero to the irreducible classes not of level zero: central characters, twists and contragredients, and the stability of its domain under contragredients. -/
def IsPositiveLevelEquiv (art : Kˣ ≃ₜ* WeilGroup.Ab K)
    (ep : {x // x ∈ scClasses K ∧ x ∉ levelZeroClasses K} ≃
      {y // y ∈ irrClasses K ∧ y ∉ levelZeroParams K}) : Prop :=
  (∀ (π : IrrRep (GL (Fin 2) K)) (hπ : IrrSmooth.mk π ∈ scClasses K ∧
      IrrSmooth.mk π ∉ levelZeroClasses K) (ω : Kˣ →* ℂˣ),
      π.1.HasCentralChar ω → ∀ ρ : WeilDeligneRep K 2, WDIso.mk ρ = (ep ⟨_, hπ⟩).1 →
        CharCorrespond K art ω ρ.det) ∧
    (∀ x (hx : x ∈ scClasses K ∧ x ∉ levelZeroClasses K) y
      (hy : y ∈ scClasses K ∧ y ∉ levelZeroClasses K) (χ : Kˣ →* ℂˣ) (hχ : IsSmoothChar K χ),
      IrrSmooth.IsTwist y x (detChar K 2 χ) (isOpen_ker_detChar K 2 χ hχ) →
        ∀ φ : WeilGroup K →* ℂˣ, CharCorrespond K art χ φ →
          WDIso.IsTwist (ep ⟨y, hy⟩).1 (ep ⟨x, hx⟩).1 φ) ∧
    (∀ x (hx : x ∈ scClasses K ∧ x ∉ levelZeroClasses K) y
      (hy : y ∈ scClasses K ∧ y ∉ levelZeroClasses K), IrrSmooth.IsContragredient y x →
        WDIso.IsDual (ep ⟨y, hy⟩).1 (ep ⟨x, hx⟩).1) ∧
    ∀ x y, x ∈ scClasses K ∧ x ∉ levelZeroClasses K → IrrSmooth.IsContragredient y x →
      y ∈ scClasses K ∧ y ∉ levelZeroClasses K

/-- **Level zero for all $p$.** A bijection between the classes that are not of level zero with `Langlands.LocalGL2.IsPositiveLevelEquiv` extends to a bijection on all supercuspidal classes with `Langlands.LocalGL2.IsSupercuspidalEquiv`. On level zero it sends $\pi_{\xi \mu_L}$ to $\sigma(L, \xi)$, where $\mu(x) = i^{\mathrm{ord}(x)}$. -/
theorem exists_isSupercuspidalEquiv_of_isPositiveLevelEquiv (art : Kˣ ≃ₜ* WeilGroup.Ab K)
    (hart : IsLocalArtinMap K art)
    (ep : {x // x ∈ scClasses K ∧ x ∉ levelZeroClasses K} ≃
      {y // y ∈ irrClasses K ∧ y ∉ levelZeroParams K})
    (hep : IsPositiveLevelEquiv K art ep) :
    ∃ es : {x // x ∈ scClasses K} ≃ {y // y ∈ irrClasses K}, IsSupercuspidalEquiv K art es := by
  obtain ⟨pc, pt, pd, pcl⟩ := hep
  have hartin := artinCompat_holds K
  let μ : Kˣ →* ℂˣ := rectUnr K
  have hμ : IsSmoothChar K μ := isSmoothChar_rectUnr
  let g : Quotient (levelZeroSetoid K) → {x // x ∈ scClasses K} :=
    Quotient.lift (fun P => ⟨(P.1.twist μ hμ).levelZeroClass (P.2.twist μ hμ),
      TamePair.levelZeroClass_mem_scClasses _⟩)
      (fun P Q hPQ => Subtype.ext (TamePair.levelZeroClass_eq_of_iso' _ _
        (TamePair.Iso.twist (show P.1.Iso Q.1 from hPQ) μ hμ)))
  let f : Quotient (levelZeroSetoid K) → {y // y ∈ irrClasses K} :=
    Quotient.lift (fun P => ⟨WDIso.mk P.1.param, P.1.param, rfl,
      isIrreducible_tameParam (hartin P.1.L).1 (isLocalArtinMap_artOf P.1.L) P.1.adm⟩)
      (fun P Q hPQ => Subtype.ext ((TamePair.mk_param_eq_iff_of_isLevelZero P.2 Q.2).2 hPQ))
  have hg : Function.Injective g := by
    intro a b
    refine Quotient.inductionOn₂ a b fun P Q hab => ?_
    apply Quotient.sound
    have h := TamePair.iso_of_levelZeroClass_eq (P.2.twist μ hμ) (Q.2.twist μ hμ)
      (congrArg Subtype.val hab)
    exact ((TamePair.twist_rectUnr_twist_rectUnr_iso P.2.1).symm.trans (h.twist μ hμ)).trans
      (TamePair.twist_rectUnr_twist_rectUnr_iso Q.2.1)
  have hf : Function.Injective f := by
    intro a b
    refine Quotient.inductionOn₂ a b fun P Q hab => ?_
    exact Quotient.sound
      ((TamePair.mk_param_eq_iff_of_isLevelZero P.2 Q.2).1 (congrArg Subtype.val hab))
  let S : Set {x // x ∈ scClasses K} := {x | x.1 ∈ levelZeroClasses K}
  let I : Set {y // y ∈ irrClasses K} := {y | y.1 ∈ levelZeroParams K}
  have hgS : ∀ x, x ∈ S ↔ ∃ t, g t = x := by
    intro x
    constructor
    · rintro ⟨P, hP, hx⟩
      refine ⟨Quotient.mk _ ⟨P.twist μ hμ, hP.twist μ hμ⟩, Subtype.ext ?_⟩
      exact (TamePair.levelZeroClass_eq_of_iso' _ _
        (TamePair.twist_rectUnr_twist_rectUnr_iso hP.1)).trans hx
    · rintro ⟨t, rfl⟩
      induction t using Quotient.ind
      exact ⟨_, _, rfl⟩
  have hfI : ∀ y, y ∈ I ↔ ∃ t, f t = y := by
    intro y
    constructor
    · rintro ⟨P, hP, hy⟩
      exact ⟨Quotient.mk _ ⟨P, hP⟩, Subtype.ext hy⟩
    · rintro ⟨t, rfl⟩
      induction t using Quotient.ind
      rename_i P
      exact ⟨P.1, P.2, rfl⟩
  let e : {x // x ∉ S} ≃ {y // y ∉ I} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => x ∈ scClasses K)
      (fun x => x ∉ levelZeroClasses K)).trans
      (ep.trans (Equiv.subtypeSubtypeEquivSubtypeInter (fun y => y ∈ irrClasses K)
        (fun y => y ∉ levelZeroParams K)).symm)
  obtain ⟨rec, hrg, hre⟩ := exists_equiv_glue S I g f hg hf hgS hfI e
  have hP : ∀ x (hx : x ∈ scClasses K) (hx' : x ∉ levelZeroClasses K),
      (rec ⟨x, hx⟩).1 = (ep ⟨x, hx, hx'⟩).1 := fun x hx hx' => by
    rw [hre ⟨x, hx⟩ hx']
    rfl
  have hrg' : ∀ (Q : TamePair K) (hQ : Q.IsLevelZero)
      (hx : (Q.twist μ hμ).levelZeroClass (hQ.twist μ hμ) ∈ scClasses K),
      (rec ⟨(Q.twist μ hμ).levelZeroClass (hQ.twist μ hμ), hx⟩).1 = WDIso.mk Q.param :=
    fun Q hQ _ => congrArg Subtype.val (hrg (Quotient.mk _ ⟨Q, hQ⟩))
  have hS : ∀ x (hx : x ∈ scClasses K), x ∈ levelZeroClasses K → ∃ (Q : TamePair K)
      (hQ : Q.IsLevelZero), x = (Q.twist μ hμ).levelZeroClass (hQ.twist μ hμ) := by
    intro x hx hx'
    obtain ⟨t, ht⟩ := (hgS ⟨x, hx⟩).1 hx'
    induction t using Quotient.ind
    rename_i Q
    exact ⟨Q.1, Q.2, (congrArg Subtype.val ht).symm⟩
  refine ⟨rec, ?_, ?_, ?_, ?_⟩
  · intro π hπ ω hω ρ hρ
    by_cases hx' : IrrSmooth.mk π ∈ levelZeroClasses K
    · obtain ⟨Q, hQ, hxQ⟩ := hS _ hπ hx'
      have hρ' : WDIso.mk ρ = WDIso.mk Q.param := by
        rw [hρ]
        convert hrg' Q hQ (hxQ ▸ hπ) using 3
        exact Subtype.ext hxQ
      have hiso : ρ.Iso Q.param := Quotient.exact hρ'
      have := π.2.1.1
      have hω' := eq_of_hasCentralChar hω
        (TamePair.hasCentralChar_of_mk_eq_levelZeroClass (hQ.twist μ hμ) π hxQ)
      rw [← WeilDeligneRep.det_eq_of_iso hiso, hω']
      change CharCorrespond K art
        ((twistChar K Q.L Q.ξ (rectUnr K)).comp (Units.map (algebraMap K Q.L).toMonoidHom)) _
      rw [twistChar_rectUnr_comp_algebraMap hQ.1 hart]
      exact det_tameParam (hartin Q.L).2.2 hart (isLocalArtinMap_artOf Q.L) Q.ξ Q.adm.smooth
    · rw [hP _ hπ hx'] at hρ
      exact pc π ⟨hπ, hx'⟩ ω hω ρ hρ
  · intro x hx y hy χ hχ hxy φ hφ
    by_cases hx' : x ∈ levelZeroClasses K
    · obtain ⟨Q, hQ, rfl⟩ := hS x hx hx'
      have hy' : y = ((Q.twist χ hχ).twist μ hμ).levelZeroClass ((hQ.twist χ hχ).twist μ hμ) :=
        (TamePair.levelZeroClass_twist' (hQ.twist μ hμ) χ hχ hxy).trans
          (TamePair.levelZeroClass_eq_of_iso' _ _ (TamePair.twist_comm_iso Q μ hμ χ hχ))
      subst hy'
      rw [hrg' Q hQ hx, hrg' (Q.twist χ hχ) (hQ.twist χ hχ) hy]
      exact tameParam_isTwist (hartin Q.L).2.1 hart (isLocalArtinMap_artOf Q.L) Q.adm.smooth hχ hφ
    · have hy' : y ∉ levelZeroClasses K := fun h => hx' (mem_levelZeroClasses_of_isTwist hχ hxy h)
      rw [hP _ hx hx', hP _ hy hy']
      exact pt x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ χ hχ hxy φ hφ
  · intro x hx y hy hxy
    by_cases hx' : x ∈ levelZeroClasses K
    · obtain ⟨Q, hQ, rfl⟩ := hS x hx hx'
      have hy' : y = (Q.inv.twist μ hμ).levelZeroClass (hQ.inv.twist μ hμ) :=
        (TamePair.levelZeroClass_inv' (hQ.twist μ hμ) hxy).trans
          (TamePair.levelZeroClass_eq_of_iso' _ _ (TamePair.inv_twist_rectUnr_iso hQ.1))
      subst hy'
      rw [hrg' Q hQ hx, hrg' Q.inv hQ.inv hy]
      exact tameParam_isDual (artOf Q.L) Q.adm.smooth Q.inv.adm.smooth
    · obtain ⟨-, hy'⟩ := pcl x y ⟨hx, hx'⟩ hxy
      rw [hP _ hx hx', hP _ hy hy']
      exact pd x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ hxy
  · intro x y hx hxy
    by_cases hx' : x ∈ levelZeroClasses K
    · obtain ⟨Q, hQ, rfl⟩ := hS x hx hx'
      rw [TamePair.levelZeroClass_inv' (hQ.twist μ hμ) hxy]
      exact TamePair.levelZeroClass_mem_scClasses _
    · exact (pcl x y ⟨hx, hx'⟩ hxy).1

/-- **Gluing with the explicit bijection off the supercuspidal classes, for all $p$.** A bijection on the supercuspidal classes with `Langlands.LocalGL2.IsSupercuspidalEquiv` glues with `Langlands.LocalGL2.nsEquiv` to a bijection $\mathrm{rec}$ with the conditions of `Langlands.IsLanglandsMap`. It is `Langlands.LocalGL2.nsEquiv` off the supercuspidal classes and sends the supercuspidal classes to irreducible classes. -/
theorem exists_isLanglandsMap_of_isSupercuspidalEquiv (art : Kˣ ≃ₜ* WeilGroup.Ab K)
    (hart : IsLocalArtinMap K art) (es : {x // x ∈ scClasses K} ≃ {y // y ∈ irrClasses K})
    (hes : IsSupercuspidalEquiv K art es) :
    ∃ rec : IrrSmooth (GL (Fin 2) K) ≃ WDIso K 2, IsLanglandsMap K art 2 rec ∧
      (∀ x (hx : x ∉ scClasses K),
        rec x = (nsEquiv art hart nonSupercuspidalInputs_holds ⟨x, hx⟩).1) ∧
      ∀ x ∈ scClasses K, rec x ∈ irrClasses K := by
  have hns : NonSupercuspidalInputs K := nonSupercuspidalInputs_holds
  obtain ⟨ec, et, ed, el, ecl1, ecl2⟩ := isNSEquiv_nsEquiv art hart hns
  obtain ⟨sc, st, sd, scl⟩ := hes
  let g : {x // x ∈ scClasses K} → IrrSmooth (GL (Fin 2) K) := Subtype.val
  let f : {x // x ∈ scClasses K} → WDIso K 2 := fun t => (es t).1
  have hg : Function.Injective g := Subtype.val_injective
  have hf : Function.Injective f := fun a b h => es.injective (Subtype.ext h)
  have hgS : ∀ x, x ∈ scClasses K ↔ ∃ t, g t = x := fun x =>
    ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨t, rfl⟩; exact t.2⟩
  have hfI : ∀ y, y ∈ irrClasses K ↔ ∃ t, f t = y := fun y =>
    ⟨fun hy => ⟨es.symm ⟨y, hy⟩, by simp [f]⟩, by rintro ⟨t, rfl⟩; exact (es t).2⟩
  obtain ⟨rec, hrg, hre⟩ := exists_equiv_glue _ _ g f hg hf hgS hfI (nsEquiv art hart hns)
  have hrs : ∀ x (hx : x ∈ scClasses K), rec x = (es ⟨x, hx⟩).1 := fun x hx => hrg ⟨x, hx⟩
  have hscl : ∀ x y (χ : Kˣ →* ℂˣ) (hχ : IsSmoothChar K χ), x ∈ scClasses K →
      IrrSmooth.IsTwist y x (detChar K 2 χ) (isOpen_ker_detChar K 2 χ hχ) → y ∈ scClasses K := by
    rintro x y χ hχ ⟨π, rfl, hsc⟩ ⟨π₁, π', hπ₁, rfl, hiso⟩
    have h1 := isSupercuspidal_of_iso (mk_eq_mk_iff_iso.1 hπ₁.symm) hsc
    exact ⟨π', rfl, isSupercuspidal_of_iso hiso.symm (h1.twist _ _)⟩
  refine ⟨rec, ⟨?_, ?_, ?_, ?_⟩, hre, fun x hx => ?_⟩
  · intro π ω hω ρ hρ
    by_cases hx : IrrSmooth.mk π ∈ scClasses K
    · rw [hrs _ hx] at hρ
      exact sc π hx ω hω ρ hρ
    · rw [hre _ hx] at hρ
      exact ec π hx ω hω ρ hρ
  · intro x y χ hχ hxy φ hφ
    by_cases hx : x ∈ scClasses K
    · have hy := hscl x y χ hχ hx hxy
      rw [hrs _ hx, hrs _ hy]
      exact st x hx y hy χ hχ hxy φ hφ
    · have hy := ecl1 x y χ hχ hx hxy
      rw [hre _ hx, hre _ hy]
      exact et x hx y hy χ hχ hxy φ hφ
  · intro x y hxy
    by_cases hx : x ∈ scClasses K
    · have hy := scl x y hx hxy
      rw [hrs _ hx, hrs _ hy]
      exact sd x hx y hy hxy
    · have hy := ecl2 x y hx hxy
      rw [hre _ hx, hre _ hy]
      exact ed x hx y hy hxy
  · intro π ρ hρ
    by_cases hx : IrrSmooth.mk π ∈ scClasses K
    · rw [hrs _ hx] at hρ
      obtain ⟨ρ', hρ', hirr'⟩ := (es ⟨_, hx⟩).2
      have hirr := isIrreducible_of_iso (Quotient.exact (hρ'.trans hρ.symm)) hirr'
      rw [lFactor_eq_one_of_isIrreducible hirr]
      exact supercuspidalLFactor_holds K π hx
    · rw [hre _ hx] at hρ
      exact el π hx ρ hρ
  · rw [hrs _ hx]
    exact (es ⟨x, hx⟩).2

end Pairs

end LocalGL2

open LocalGL1 LocalGL2 in
open scoped Classical in
/-- **The local Langlands correspondence for $GL_2$ from the supercuspidal part, for all $p$.** Let $\mathrm{art}_K$ be a local Artin map and let $e$ be a bijection from the supercuspidal classes to the irreducible classes with `Langlands.LocalGL2.IsSupercuspidalEquiv`. Then the body of `Langlands.LocalLanglandsGL2` holds for $K$: there is a Langlands map $\mathrm{rec}$ with the explicit form on the principal series, and $\pi$ is supercuspidal exactly when $\mathrm{rec}(\pi)$ is irreducible. -/
theorem localLanglandsGL2_of_isSupercuspidalEquiv (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (art : Kˣ ≃ₜ* WeilGroup.Ab K) (hart : IsLocalArtinMap K art)
    (es : {x // x ∈ scClasses K} ≃ {y // y ∈ irrClasses K})
    (hes : IsSupercuspidalEquiv K art es) :
    ∃ rec : IrrSmooth (GL (Fin 2) K) ≃ WDIso K 2, IsLanglandsMap K art 2 rec ∧
      (∀ (π : IrrRep (GL (Fin 2) K)) (χ₁ χ₂ : Kˣ →* ℂˣ), IsSmoothChar K χ₁ → IsSmoothChar K χ₂ →
        π.1.HasHom (principalSeries K χ₁ χ₂) →
          ∀ φ₁ φ₂ : WeilGroup K →* ℂˣ, CharCorrespond K art χ₁ φ₁ → CharCorrespond K art χ₂ φ₂ →
            ∃ ρ : WeilDeligneRep K 2, WDIso.mk ρ = rec (IrrSmooth.mk π) ∧
              (∀ w, (ρ.r w : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![(φ₁ w : ℂ), φ₂ w]) ∧
              ρ.N = if ∀ x : Kˣ, (χ₁ x : ℂ) = χ₂ x * (normAbs K x : ℂ) then
                Matrix.single 0 1 1 else 0) ∧
      ∀ π : IrrRep (GL (Fin 2) K), π.1.IsSupercuspidal (scalarGL K 2) ↔
        ∀ ρ : WeilDeligneRep K 2, WDIso.mk ρ = rec (IrrSmooth.mk π) → ρ.IsIrreducible := by
  have hns : NonSupercuspidalInputs K := nonSupercuspidalInputs_holds
  obtain ⟨rec, hrec, hre, hsc⟩ := exists_isLanglandsMap_of_isSupercuspidalEquiv art hart es hes
  have hps : ∀ (π : IrrRep (GL (Fin 2) K)) (χ₁ χ₂ : Kˣ →* ℂˣ) (h₁ : IsSmoothChar K χ₁)
      (h₂ : IsSmoothChar K χ₂), π.1.HasHom (principalSeries K χ₁ χ₂) →
        rec (IrrSmooth.mk π) = psParam art χ₁ χ₂ h₁ h₂ := by
    intro π χ₁ χ₂ h₁ h₂ hh
    have hx := notMem_scClasses_of_hasHom hns π h₁ h₂ hh
    rw [hre _ hx, nsEquiv_apply, nsMap_eq art hart hns _ π rfl h₁ h₂ hh]
  refine ⟨rec, hrec, ?_, ?_⟩
  · intro π χ₁ χ₂ h₁ h₂ hh φ₁ φ₂ hφ₁ hφ₂
    obtain rfl := eq_weilChar_of_charCorrespond art hφ₁
    obtain rfl := eq_weilChar_of_charCorrespond art hφ₂
    refine ⟨wdModel K (weilChar K art χ₁) (weilChar K art χ₂) (isOpen_ker_weilChar art h₁)
      (isOpen_ker_weilChar art h₂), (hps π χ₁ χ₂ h₁ h₂ hh).symm, fun w => wdModel_r _ _ _ _ w, ?_⟩
    rw [wdModel_N]
    exact if_congr (isStW_weilChar_iff art hart χ₁ χ₂) rfl rfl
  · intro π
    constructor
    · intro hπ ρ hρ
      obtain ⟨ρ', hρ', hirr⟩ := hsc _ ⟨π, rfl, hπ⟩
      exact isIrreducible_of_iso (Quotient.exact (hρ'.trans hρ.symm)) hirr
    · intro hirr
      by_contra hπ
      obtain ⟨χ₁, χ₂, h₁, h₂, hh⟩ := hns.exhaustion π hπ
      exact not_isIrreducible_wdModel _ _ _ _ (hirr _ (hps π χ₁ χ₂ h₁ h₂ hh).symm)

open LocalGL2 in
/-- **The supercuspidal part of the dyadic case.** For each local field $K$ with $2 = 0$ in $k_K$ and each local Artin map, there is a bijection from the supercuspidal classes to the irreducible classes with `Langlands.LocalGL2.IsSupercuspidalEquiv`. -/
def LocalLanglandsGL2DyadicSupercuspidal : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K],
    (2 : 𝓀[K]) = 0 → ∀ (art : Kˣ ≃ₜ* WeilGroup.Ab K), IsLocalArtinMap K art →
      ∃ es : {x // x ∈ scClasses K} ≃ {y // y ∈ irrClasses K}, IsSupercuspidalEquiv K art es

open LocalGL2 in
/-- **The positive level part of the dyadic case.** For each local field $K$ with $2 = 0$ in $k_K$ and each local Artin map, there is a bijection from the supercuspidal classes that are not of level zero to the irreducible classes that are not of level zero, with `Langlands.LocalGL2.IsPositiveLevelEquiv`. Here level zero means the classes of the pairs of level zero, that is the twists of the supercuspidals of depth zero, and their tame parameters. -/
def LocalLanglandsGL2DyadicPositiveLevel : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K],
    (2 : 𝓀[K]) = 0 → ∀ (art : Kˣ ≃ₜ* WeilGroup.Ab K), IsLocalArtinMap K art →
      ∃ ep : {x // x ∈ scClasses K ∧ x ∉ levelZeroClasses K} ≃
        {y // y ∈ irrClasses K ∧ y ∉ levelZeroParams K}, IsPositiveLevelEquiv K art ep

/-- The positive level part of the dyadic case gives its supercuspidal part: level zero is proved for all $p$ by `Langlands.LocalGL2.exists_isSupercuspidalEquiv_of_isPositiveLevelEquiv`. -/
theorem localLanglandsGL2DyadicSupercuspidal_of_positiveLevel
    (h : LocalLanglandsGL2DyadicPositiveLevel.{u}) : LocalLanglandsGL2DyadicSupercuspidal.{u} := by
  intro K _ _ _ _ hp art hart
  obtain ⟨ep, hep⟩ := h K hp art hart
  exact LocalGL2.exists_isSupercuspidalEquiv_of_isPositiveLevelEquiv art hart ep hep

/-- **The local Langlands correspondence for $GL_2$, modulo the supercuspidal part at $p = 2$.** The case $2 \ne 0$ is `Langlands.localLanglandsGL2_of_two_ne_zero`, and the case $2 = 0$ is `Langlands.localLanglandsGL2_of_isSupercuspidalEquiv`. -/
theorem localLanglandsGL2_of_dyadicSupercuspidal (h : LocalLanglandsGL2DyadicSupercuspidal.{u}) :
    LocalLanglandsGL2.{u} := by
  intro K _ _ _ _ art hart
  by_cases hp : (2 : 𝓀[K]) = 0
  · obtain ⟨es, hes⟩ := h K hp art hart
    exact localLanglandsGL2_of_isSupercuspidalEquiv K art hart es hes
  · exact localLanglandsGL2_of_two_ne_zero K hp art hart

/-- **The local Langlands correspondence for $GL_2$, modulo the positive level supercuspidals at $p = 2$.** `Langlands.LocalLanglandsGL2` holds if `Langlands.LocalLanglandsGL2DyadicPositiveLevel` holds. At $p = 2$ the classes that are not supercuspidal and the supercuspidal classes of level zero are handled here. -/
theorem localLanglandsGL2_of_dyadicPositiveLevel (h : LocalLanglandsGL2DyadicPositiveLevel.{u}) :
    LocalLanglandsGL2.{u} :=
  localLanglandsGL2_of_dyadicSupercuspidal (localLanglandsGL2DyadicSupercuspidal_of_positiveLevel h)

/-- The positive level part of the dyadic case gives the dyadic case `Langlands.LocalLanglandsGL2Dyadic`. -/
theorem localLanglandsGL2Dyadic_of_positiveLevel (h : LocalLanglandsGL2DyadicPositiveLevel.{u}) :
    LocalLanglandsGL2Dyadic.{u} :=
  localLanglandsGL2_iff_dyadic.1 (localLanglandsGL2_of_dyadicPositiveLevel h)

end Langlands
