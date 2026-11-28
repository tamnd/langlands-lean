/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.PSLFactorInduced

/-!
# The integrals of the principal series give $L(s, \chi_1) L(s, \chi_2)$

Let $K$ be a nonarchimedean local field with residue field of $q$ elements and let $\chi_1, \chi_2$ be smooth characters of $K^\times$. This file proves `Langlands.LocalGL2.PSZetaGenerates K` of `Langlands/Local/PSLFactorInduced.lean`: there are a Schwartz-Bruhat function $\Phi$ on $M_2(K)$, a function $v$ in the principal series of $(\chi_1, \chi_2)$ and a constant $C \ne 0$ such that $L(s, \chi_1) L(s, \chi_2) = C^{-1} \int \Phi(x) v(x) |\det x|^{s - 3/2} \, dx$ for $\mathrm{Re}(s)$ large.

## Main definitions

* `Langlands.LocalGL2.pszVec`: the function of the principal series with support $B U$ and the value $\chi_1(a) \chi_2(d) |a/d|^{1/2}$ at $b u$, for an open subgroup $U$.
* `Langlands.LocalGL2.pszInd`: the indicator function of the ball $\varpi^m \mathcal{O}_K$.
* `Langlands.LocalGL2.pszF`: the function $(a, b, c, d) \mapsto \varphi_2(a) 1_{\mathcal{O}_K}(b) 1_{\mathcal{O}_K}(c) \varphi_1(d)$ on $K^4$.

## Main results

* `Langlands.LocalGL2.psz_vec_mem`: the function `pszVec` is in the principal series.
* `Langlands.LocalGL2.psz_fn_eq_zero`: the integrand of `pszVec` for a small congruence subgroup is zero off the region `Langlands.LocalGL2.plRegion`.
* `Langlands.LocalGL2.psz_exists_tate`: for each smooth $\chi$ there is a test function $\varphi$ on $\mathcal{O}_K$ with $Z(\varphi, \chi, s) = \mathrm{vol}(\mathcal{O}_K^\times) L(s, \chi)$.
* `Langlands.LocalGL2.psz_integral`: the integral of `pszF` against the integrand of `pszVec` is a product of two Tate zeta integrals and two volumes.
* `Langlands.LocalGL2.psZetaGenerates_holds`: the statement `Langlands.LocalGL2.PSZetaGenerates K` holds.
* `Langlands.LocalGL2.psz_isGJLFactor`: $L(s, \chi_1) L(s, \chi_2)$ is the L-factor of the principal series if `PSZetaCoeffSpan` and `PSZetaRealize` hold.

## Proof

Take an open congruence subgroup $U$ of level $\varpi^M$ on which $\chi_1 \otimes \chi_2 \cdot \delta_B^{1/2}$ is trivial, and let $v$ be the function `pszVec` for $U$. Then $v(n^-(t)) = 1$ for $\mathrm{ord}(t) > M$, and $v(g) = 0$ if $g_{11} = 0$ or $\mathrm{ord}(g_{10} / g_{11}) \le M$. Hence the integrand of $v$ in the coordinates `Langlands.LocalGL2.psiE` is zero off `plRegion (M + 1)`, and `Langlands.LocalGL2.psi_region_eq` applies. After the substitution, the function `psiSub` for $F$ = `pszF` is a product of functions of one variable, because $\varphi_2$ is zero off $\mathcal{O}_K$ and $F$ is invariant under small translations. Then the integral is $Z(\varphi_2, \chi_2, s) \mathrm{vol}(\mathcal{O}_K) \mathrm{vol}(\varpi^{M + 1} \mathcal{O}_K) Z(\varphi_1, \chi_1, s)$, and Tate's computation gives $L(s, \chi_1) L(s, \chi_2)$ up to a constant that is not zero.

## Still open

* `Langlands.LocalGL2.PSZetaCoeffSpan` and `Langlands.LocalGL2.PSZetaRealize` stay open. They need the averaging of a smooth linear form over a compact open subgroup and Fubini on $GL_2(K) \times U$.

## References

* R. Godement, H. Jacquet, Zeta functions of simple algebras, LNM 260, Springer, 1972, section 3.
* H. Jacquet, R. P. Langlands, Automorphic forms on GL(2), LNM 114, Springer, 1970, section 3.
* C. J. Bushnell, G. Henniart, The local Langlands conjecture for GL(2), Grundlehren 335, Springer, 2006, chapter 6, section 26.
-/

namespace Langlands.LocalGL2

universe u

open LocalGL1 GL2 MeasureTheory Topology Filter ValuativeRel

section Vector

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

open scoped Classical in
/-- The function on $GL_2(K)$ with support $B U$ and the value $\chi_1(a) \chi_2(d) |a/d|^{1/2}$ at $b u$, for $b \in B$ with the diagonal $(a, d)$ and $u \in U$. -/
noncomputable def pszVec (χ₁ χ₂ : Kˣ →* ℂˣ) (U : Subgroup (GL (Fin 2) K)) (g : GL (Fin 2) K) : ℂ :=
  if h : ∃ b : borel K, (b : GL (Fin 2) K)⁻¹ * g ∈ U then
    ((borelChar χ₁ χ₂ * sqrtModulus K) h.choose : ℂ) else 0

/-- If the character $\chi_1 \otimes \chi_2 \cdot \delta_B^{1/2}$ is trivial on $B \cap U$ and $b^{-1} g \in U$, then `pszVec` at $g$ is the value of this character at $b$. -/
theorem psz_vec_eq {χ₁ χ₂ : Kˣ →* ℂˣ} {U : Subgroup (GL (Fin 2) K)}
    (hθU : ∀ b : borel K, (b : GL (Fin 2) K) ∈ U → (borelChar χ₁ χ₂ * sqrtModulus K) b = 1)
    (b : borel K) (g : GL (Fin 2) K) (hb : (b : GL (Fin 2) K)⁻¹ * g ∈ U) :
    pszVec χ₁ χ₂ U g = ((borelChar χ₁ χ₂ * sqrtModulus K) b : ℂ) := by
  have h : ∃ b : borel K, (b : GL (Fin 2) K)⁻¹ * g ∈ U := ⟨b, hb⟩
  rw [pszVec, dite_eq_left_of_eq_true (eq_true h)]
  have hc := h.choose_spec
  have hm : ((b⁻¹ * h.choose : borel K) : GL (Fin 2) K) =
      ((b : GL (Fin 2) K)⁻¹ * g) * (((h.choose : borel K) : GL (Fin 2) K)⁻¹ * g)⁻¹ := by
    simp [mul_assoc]
  have h1 := hθU _ (by rw [hm]; exact U.mul_mem hb (U.inv_mem hc))
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  rw [← h1]

/-- The function `pszVec` is zero off $B U$. -/
theorem psz_vec_zero {χ₁ χ₂ : Kˣ →* ℂˣ} {U : Subgroup (GL (Fin 2) K)} {g : GL (Fin 2) K}
    (hg : ¬∃ b : borel K, (b : GL (Fin 2) K)⁻¹ * g ∈ U) : pszVec χ₁ χ₂ U g = 0 := by
  rw [pszVec, dite_eq_right_of_eq_false (eq_false hg)]

/-- **The vector is in the principal series.** If $U$ is open and the character $\chi_1 \otimes \chi_2 \cdot \delta_B^{1/2}$ is trivial on $B \cap U$, then `pszVec χ₁ χ₂ U` is in the principal series of $(\chi_1, \chi_2)$. -/
theorem psz_vec_mem {χ₁ χ₂ : Kˣ →* ℂˣ} {U : Subgroup (GL (Fin 2) K)}
    (hU : IsOpen (U : Set (GL (Fin 2) K)))
    (hθU : ∀ b : borel K, (b : GL (Fin 2) K) ∈ U → (borelChar χ₁ χ₂ * sqrtModulus K) b = 1) :
    pszVec χ₁ χ₂ U ∈ principalSeriesSpace K χ₁ χ₂ := by
  have hθb : ∀ (b : GL (Fin 2) K) (hb : b.1 1 0 = 0) (a d : Kˣ), b.1 0 0 = a → b.1 1 1 = d →
      ((borelChar χ₁ χ₂ * sqrtModulus K) ⟨b, (mem_borel b).2 hb⟩ : ℂ) =
        (χ₁ a : ℂ) * χ₂ d * (Real.sqrt (normAbs K ((a : K) / d)) : ℂ) := by
    intro b hb a d ha hd
    have ea : diagFst (⟨b, (mem_borel b).2 hb⟩ : borel K) = a :=
      Units.ext (by rw [val_diagFst]; exact ha)
    have ed : diagSnd (⟨b, (mem_borel b).2 hb⟩ : borel K) = d :=
      Units.ext (by rw [val_diagSnd]; exact hd)
    simp only [MonoidHom.mul_apply, Units.val_mul, borelChar_apply, sqrtModulus_apply, ea, ed]
    rw [← ha, ← hd]
  refine ⟨fun b g a d hb ha hd => ?_, U, hU, fun g u hu => ?_⟩
  · rw [← hθb b hb a d ha hd]
    by_cases hg : ∃ c : borel K, (c : GL (Fin 2) K)⁻¹ * g ∈ U
    · obtain ⟨c, hc⟩ := hg
      rw [psz_vec_eq hθU c g hc, psz_vec_eq hθU (⟨b, (mem_borel b).2 hb⟩ * c) (b * g)
        (by simpa [mul_assoc] using hc), map_mul, Units.val_mul]
    · have : ¬∃ c : borel K, (c : GL (Fin 2) K)⁻¹ * (b * g) ∈ U := by
        rintro ⟨c, hc⟩
        exact hg ⟨⟨b, (mem_borel b).2 hb⟩⁻¹ * c, by simpa [mul_assoc] using hc⟩
      rw [psz_vec_zero hg, psz_vec_zero this, mul_zero]
  · by_cases hg : ∃ c : borel K, (c : GL (Fin 2) K)⁻¹ * g ∈ U
    · obtain ⟨c, hc⟩ := hg
      rw [psz_vec_eq hθU c g hc, psz_vec_eq hθU c (g * u) (by rw [← mul_assoc]; exact U.mul_mem hc hu)]
    · have : ¬∃ c : borel K, (c : GL (Fin 2) K)⁻¹ * (g * u) ∈ U := by
        rintro ⟨c, hc⟩
        refine hg ⟨c, ?_⟩
        have := U.mul_mem hc (U.inv_mem hu)
        simpa [mul_assoc] using this
      rw [psz_vec_zero hg, psz_vec_zero this]

/-- **The support of the vector.** If `pszVec` for the congruence subgroup of level $\gamma$ is not zero at $g$, then $g_{11} \ne 0$ and $v(g_{10} / g_{11}) < \gamma$. -/
theorem psz_vec_support {χ₁ χ₂ : Kˣ →* ℂˣ} {γ : ValueGroupWithZero K} {hγ0 : γ ≠ 0} {hγ1 : γ ≤ 1}
    {g : GL (Fin 2) K} (hg : pszVec χ₁ χ₂ (congruence K γ hγ0 hγ1) g ≠ 0) :
    g.1 1 1 ≠ 0 ∧ valuation K (g.1 1 0 / g.1 1 1) < γ := by
  by_cases h : ∃ b : borel K, (b : GL (Fin 2) K)⁻¹ * g ∈ congruence K γ hγ0 hγ1
  · obtain ⟨b, hb⟩ := h
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ congruence K γ hγ0 hγ1, g = (b : GL (Fin 2) K) * u :=
      ⟨_, hb, (mul_inv_cancel_left _ _).symm⟩
    have hu' : IsSmallMatrix γ (u.1 - 1) ∧ IsSmallMatrix γ ((u⁻¹).1 - 1) := hu
    have hb10 : (b : GL (Fin 2) K).1 1 0 = 0 := b.2
    have hb11 : (b : GL (Fin 2) K).1 1 1 ≠ 0 := val_one_one_ne_zero b.2
    have hu10 : valuation K (u.1 1 0) < γ := by
      have := hu'.1 1 0
      rwa [Matrix.sub_apply, Matrix.one_apply_ne (by decide), sub_zero] at this
    have hu11 : valuation K (u.1 1 1 - 1) < γ := by
      have := hu'.1 1 1
      rwa [Matrix.sub_apply, Matrix.one_apply_eq] at this
    have hv11 : valuation K (u.1 1 1) = 1 := by
      have := Valuation.map_eq_of_sub_lt (valuation K) (x := 1) (y := u.1 1 1)
        (by rw [map_one]; exact hu11.trans_le hγ1)
      rwa [map_one] at this
    have hu0 : u.1 1 1 ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hv11
      exact zero_ne_one hv11
    have h10 : ((b : GL (Fin 2) K) * u).1 1 0 = (b : GL (Fin 2) K).1 1 1 * u.1 1 0 := by
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hb10, zero_mul, zero_add]
    have h11 : ((b : GL (Fin 2) K) * u).1 1 1 = (b : GL (Fin 2) K).1 1 1 * u.1 1 1 := by
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hb10, zero_mul, zero_add]
    refine ⟨by rw [h11]; exact mul_ne_zero hb11 hu0, ?_⟩
    rw [h10, h11, mul_div_mul_left _ _ hb11, map_div₀, hv11, div_one]
    exact hu10
  · exact absurd (psz_vec_zero h) hg

/-- **The vector on the lower unipotent matrices.** If $v(t) < \gamma$, then `pszVec` for the congruence subgroup of level $\gamma$ is $1$ at $n^-(t)$. -/
theorem psz_vec_lower {χ₁ χ₂ : Kˣ →* ℂˣ} {γ : ValueGroupWithZero K} {hγ0 : γ ≠ 0} {hγ1 : γ ≤ 1}
    (hθU : ∀ b : borel K, (b : GL (Fin 2) K) ∈ congruence K γ hγ0 hγ1 →
      (borelChar χ₁ χ₂ * sqrtModulus K) b = 1) {t : K} (ht : valuation K t < γ) :
    pszVec χ₁ χ₂ (congruence K γ hγ0 hγ1) (lowerUnip t) = 1 := by
  rw [psz_vec_eq hθU 1 _ (by simpa using lowerUnip_mem_congruence hγ0 hγ1 ht), map_one, Units.val_one]

end Vector

section Level

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The valuation of $\varpi^M$ is not zero. -/
theorem psz_val_ne_zero (M : ℤ) : valuation K ((unif K : K) ^ M) ≠ 0 :=
  (Valuation.ne_zero_iff _).2 (zpow_ne_zero _ (Units.ne_zero _))

/-- For $M \ge 0$, the valuation of $\varpi^M$ is at most $1$. -/
theorem psz_val_le_one {M : ℤ} (hM : 0 ≤ M) : valuation K ((unif K : K) ^ M) ≤ 1 := by
  have hϖ : ((unif K : K) ^ M) ≠ 0 := zpow_ne_zero _ (Units.ne_zero _)
  have := (valuation_le_iff hϖ one_ne_zero).2 (by rw [ord_one, ord_zpow, ord_unif]; omega)
  rwa [map_one] at this

/-- If $v(t) < v(\varpi^M)$, then $t$ is in the ball $\varpi^{M + 1} \mathcal{O}_K$. -/
theorem psz_mem_ordBall (M : ℤ) {t : K} (ht : valuation K t < valuation K ((unif K : K) ^ M)) :
    t ∈ ordBall K (M + 1) := by
  by_cases h0 : t = 0
  · exact Or.inl h0
  refine (mem_ordBall_of_ne_zero h0).2 ?_
  by_contra hlt
  have hϖ : ((unif K : K) ^ M) ≠ 0 := zpow_ne_zero _ (Units.ne_zero _)
  have := (valuation_le_iff hϖ h0).2 (by rw [ord_zpow, ord_unif]; omega)
  exact absurd this (not_le.2 ht)

/-- If $t$ is in the ball $\varpi^{M + 1} \mathcal{O}_K$, then $v(t) < v(\varpi^M)$. -/
theorem psz_val_lt (M : ℤ) {t : K} (ht : t ∈ ordBall K (M + 1)) :
    valuation K t < valuation K ((unif K : K) ^ M) := by
  by_cases h0 : t = 0
  · rw [h0, map_zero]
    exact zero_lt_iff.2 (psz_val_ne_zero M)
  have hϖ : ((unif K : K) ^ M) ≠ 0 := zpow_ne_zero _ (Units.ne_zero _)
  have h := (mem_ordBall_of_ne_zero h0).1 ht
  refine lt_of_not_ge fun hle => ?_
  have := (valuation_le_iff hϖ h0).1 hle
  rw [ord_zpow, ord_unif] at this
  omega

end Level

section Integrand

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The support of the integrand.** Assume $v(t) < \gamma$ implies $t \in \varpi^R \mathcal{O}_K$. Then the integrand `psiFn` of `pszVec` for the congruence subgroup of level $\gamma$ is zero off `plRegion R`. -/
theorem psz_fn_eq_zero {χ₁ χ₂ : Kˣ →* ℂˣ} {γ : ValueGroupWithZero K} {hγ0 : γ ≠ 0} {hγ1 : γ ≤ 1}
    {R : ℤ} (hγ : ∀ t : K, valuation K t < γ → t ∈ ordBall K R)
    (hv : pszVec χ₁ χ₂ (congruence K γ hγ0 hγ1) ∈ principalSeriesSpace K χ₁ χ₂) (s : ℂ)
    {p : K × K × K × K} (hp : p ∉ plRegion R) :
    psiFn (pszVec χ₁ χ₂ (congruence K γ hγ0 hγ1)) s p = 0 := by
  by_cases ha : p.1 = 0
  · rw [psiFn, psiMat]
    split_ifs with h
    · have : pszVec χ₁ χ₂ (congruence K γ hγ0 hγ1) (Matrix.nonsingInvUnit _ h) = 0 := by
        by_contra hne
        exact (psz_vec_support hne).1 ha
      rw [this, zero_mul]
    · rfl
  · rw [psi_fn_eq hv s ha]
    have : pszVec χ₁ χ₂ (congruence K γ hγ0 hγ1) (lowerUnip (p.2.2.1 * p.1⁻¹)) = 0 := by
      by_contra hne
      have h := (psz_vec_support hne).2
      have e : (lowerUnip (p.2.2.1 * p.1⁻¹)).1 1 0 / (lowerUnip (p.2.2.1 * p.1⁻¹)).1 1 1 =
          p.2.2.1 * p.1⁻¹ := by
        simp [lowerUnip]
      rw [e] at h
      exact hp ⟨ha, hγ _ h⟩
    rw [this, zero_mul, zero_mul]

end Integrand

section Tate

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]

/-- **The Tate test function.** For a smooth $\chi$ there is a locally constant $\varphi$ with compact support in $\mathcal{O}_K$ such that $Z(\varphi, \chi, s) = \mathrm{vol}(\mathcal{O}_K^\times) L(s, \chi)$ for $|\chi(\varpi) q^{1 - s}| \le 1$. The function is $1_{\mathcal{O}_K}$ for unramified $\chi$ and $1_{\mathcal{O}_K^\times} \chi^{-1}$ otherwise. -/
theorem psz_exists_tate (χ : Kˣ →* ℂˣ) (hχ : IsSmoothChar K χ) :
    ∃ φ : K → ℂ, IsLocallyConstant φ ∧ HasCompactSupport φ ∧ (∀ a ∉ ordBall K 0, φ a = 0) ∧
      ∀ s : ℂ, ‖zetaRatio χ s‖ ≤ 1 →
        zeta χ μ φ s = (μ.real (ordShell K 0) : ℂ) * charLFactor K (unif K) χ s := by
  by_cases hunr : ∀ x : Kˣ, normAbs K x = 1 → χ x = 1
  · refine ⟨(ordBall K 0).indicator fun _ => (1 : ℂ),
      isLocallyConstant_indicator (isOpen_ordBall 0) (isClosed_ordBall 0)
        (fun _ _ => Eventually.of_forall fun _ => rfl),
      HasCompactSupport.intro (isCompact_ordBall 0) (fun _ hy => Set.indicator_of_notMem hy _),
      fun _ ha => Set.indicator_of_notMem ha _, fun s hs => ?_⟩
    have h0 := ballZeta_one_zero χ μ hχ hs
    rw [shellCoeff_one_of_unramified χ μ hunr] at h0
    have h1 := one_sub_ne_zero χ hs
    unfold charLFactor
    rw [ite_eq_left_of_eq_true _ _ (eq_true hunr), zeta_indicator_ordBall, ← h0, mul_assoc, mul_inv_cancel₀ h1, mul_one]
  · refine ⟨(ordShell K 0).indicator fun y => (LocalGL1.extChar χ y)⁻¹,
      isLocallyConstant_indicator (isOpen_ordShell 0) (isClosed_ordShell 0)
        (fun y hy => (eventually_extChar_eq χ hχ hy.1).mono fun z hz => by rw [hz]),
      HasCompactSupport.intro (isCompact_ordShell 0) (fun _ hy => Set.indicator_of_notMem hy _),
      fun _ ha => Set.indicator_of_notMem (fun h => ha (ordShell_subset_ordBall 0 h)) _,
      fun s _ => ?_⟩
    unfold charLFactor
    rw [ite_eq_right_of_eq_false _ _ (eq_false hunr), zeta_indicator_ordShell, mul_one]

end Tate

section Product

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The indicator function of the ball $\varpi^m \mathcal{O}_K$. -/
noncomputable def pszInd (m : ℤ) : K → ℂ :=
  (ordBall K m).indicator fun _ => 1

/-- The indicator function of a ball is $1$ on the ball. -/
theorem psz_ind_of_mem {m : ℤ} {x : K} (h : x ∈ ordBall K m) : pszInd m x = 1 :=
  Set.indicator_of_mem h _

/-- The indicator function of a ball is $0$ off the ball. -/
theorem psz_ind_of_notMem {m : ℤ} {x : K} (h : x ∉ ordBall K m) : pszInd m x = 0 :=
  Set.indicator_of_notMem h _

/-- The indicator function of a ball is locally constant. -/
theorem psz_isLocallyConstant_ind (m : ℤ) : IsLocallyConstant (pszInd (K := K) m) :=
  isLocallyConstant_indicator (isOpen_ordBall m) (isClosed_ordBall m)
    (fun _ _ => Eventually.of_forall fun _ => rfl)

/-- The function $(a, b, c, d) \mapsto \varphi_2(a) 1_{\mathcal{O}_K}(b) 1_{\mathcal{O}_K}(c) \varphi_1(d)$ on $K^4$. -/
noncomputable def pszF (φ₁ φ₂ : K → ℂ) (p : K × K × K × K) : ℂ :=
  φ₂ p.1 * (pszInd 0 p.2.1 * (pszInd 0 p.2.2.1 * φ₁ p.2.2.2))

/-- The function `pszF φ₁ φ₂` is locally constant for locally constant $\varphi_1, \varphi_2$. -/
theorem psz_isLocallyConstant_F {φ₁ φ₂ : K → ℂ} (h₁ : IsLocallyConstant φ₁)
    (h₂ : IsLocallyConstant φ₂) : IsLocallyConstant (pszF φ₁ φ₂) :=
  (h₂.comp_continuous continuous_fst).mul
    (((psz_isLocallyConstant_ind 0).comp_continuous continuous_snd.fst).mul
      (((psz_isLocallyConstant_ind 0).comp_continuous continuous_snd.snd.fst).mul
        (h₁.comp_continuous continuous_snd.snd.snd)))

/-- The function `pszF φ₁ φ₂` has compact support for $\varphi_1, \varphi_2$ with compact support. -/
theorem psz_hasCompactSupport_F {φ₁ φ₂ : K → ℂ} (h₁ : HasCompactSupport φ₁)
    (h₂ : HasCompactSupport φ₂) : HasCompactSupport (pszF φ₁ φ₂) := by
  refine HasCompactSupport.intro (IsCompact.prod h₂ ((isCompact_ordBall 0).prod
    ((isCompact_ordBall 0).prod h₁))) fun p hp => ?_
  simp only [Set.mem_prod, not_and_or] at hp
  rcases hp with h | h | h | h
  · rw [pszF, image_eq_zero_of_notMem_tsupport h, zero_mul]
  · rw [pszF, psz_ind_of_notMem h, zero_mul, mul_zero]
  · rw [pszF, psz_ind_of_notMem h, zero_mul, mul_zero, mul_zero]
  · rw [pszF, image_eq_zero_of_notMem_tsupport h, mul_zero, mul_zero, mul_zero]

/-- **The substitution for the product function.** Let $\varphi_2$ be zero off $\mathcal{O}_K$, let `pszF φ₁ φ₂` be invariant under the translations by $(\varpi^N \mathcal{O}_K)^4$, let $N \le R$ and $0 \le R$, and let $f(n^-(t)) = 1$ on $\varpi^R \mathcal{O}_K$. Then `psiSub R (pszF φ₁ φ₂) f` is $\varphi_2(a) 1_{\mathcal{O}_K}(b) 1_{\varpi^R \mathcal{O}_K}(t) \varphi_1(d)$. -/
theorem psz_sub_eq {φ₁ φ₂ : K → ℂ} (hφ₂ : ∀ a ∉ ordBall K 0, φ₂ a = 0) {N R : ℤ} (hNR : N ≤ R)
    (hR : 0 ≤ R) (hN : ∀ p, ∀ h ∈ plBox N, pszF φ₁ φ₂ (p + h) = pszF φ₁ φ₂ p)
    {f : GL (Fin 2) K → ℂ} (hf : ∀ t ∈ ordBall K R, f (lowerUnip t) = 1) (p : K × K × K × K) :
    psiSub R (pszF φ₁ φ₂) f p = φ₂ p.1 * (pszInd 0 p.2.1 * (pszInd R p.2.2.1 * φ₁ p.2.2.2)) := by
  obtain ⟨a, b, t, d⟩ := p
  simp only [psiSub, plSub]
  by_cases ht : t ∈ ordBall K R
  · rw [Set.indicator_of_mem ht, Pi.one_apply, one_mul, hf t ht, mul_one, psz_ind_of_mem ht, one_mul]
    by_cases hb : b ∈ ordBall K 0
    · have htb : t * b ∈ ordBall K R := by
        have := mul_mem_ordBall_add ht hb
        rwa [add_zero] at this
      have hmem : ((0 : K), (0 : K), (0 : K), t * b) ∈ plBox N :=
        pl_mem_box.2 ⟨zero_mem_ordBall N, zero_mem_ordBall N, zero_mem_ordBall N, ordBall_anti hNR htb⟩
      have h := hN (a, b, a * t, d) _ hmem
      simp only [Prod.mk_add_mk, add_zero] at h
      rw [h]
      by_cases ha : a ∈ ordBall K 0
      · have hat : a * t ∈ ordBall K 0 := by
          have := mul_mem_ordBall_add ha ht
          rw [zero_add] at this
          exact ordBall_anti hR this
        simp only [pszF, psz_ind_of_mem hat, one_mul]
      · simp only [pszF, hφ₂ a ha, zero_mul]
    · simp only [pszF, psz_ind_of_notMem hb, zero_mul, mul_zero]
  · rw [Set.indicator_of_notMem ht, zero_mul, zero_mul, psz_ind_of_notMem ht, zero_mul, mul_zero,
      mul_zero]

variable [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]

omit [μ.IsAddHaarMeasure] in
/-- The integral of the indicator function of a ball is its volume. -/
theorem psz_integral_ind (m : ℤ) : ∫ x, pszInd m x ∂μ = (μ.real (ordBall K m) : ℂ) := by
  rw [pszInd, integral_indicator_const _ (isClosed_ordBall m).measurableSet, Complex.real_smul,
    mul_one]

omit [BorelSpace K] in
/-- The volume of a ball is not zero. -/
theorem psz_measureReal_ne_zero (m : ℤ) : μ.real (ordBall K m) ≠ 0 := by
  rw [measureReal_def, ENNReal.toReal_ne_zero]
  exact ⟨measure_ordBall_ne_zero μ m, measure_ordBall_ne_top μ m⟩

/-- **The integral of the product function.** Let $f$ be in the principal series with the integrand zero off `plRegion R` for $R \ge 0$, and assume the form of `psiSub` of `psz_sub_eq`. Then for $\mathrm{Re}(s)$ large, $\int F \cdot$ `psiFn f s` is $Z(\varphi_2, \chi_2, s) \mathrm{vol}(\mathcal{O}_K) \mathrm{vol}(\varpi^R \mathcal{O}_K) Z(\varphi_1, \chi_1, s)$ for $F$ = `pszF φ₁ φ₂`. -/
theorem psz_integral {χ₁ χ₂ : Kˣ →* ℂˣ} (hχ₁ : IsSmoothChar K χ₁) (hχ₂ : IsSmoothChar K χ₂)
    {s : ℂ} (hs : psiBound χ₁ χ₂ < s.re) {f : GL (Fin 2) K → ℂ}
    (hf : f ∈ principalSeriesSpace K χ₁ χ₂) {φ₁ φ₂ : K → ℂ} (hF : IsLocallyConstant (pszF φ₁ φ₂))
    (hFs : HasCompactSupport (pszF φ₁ φ₂)) {R : ℤ} (hR : 0 ≤ R)
    (hsupp : ∀ p ∉ plRegion R, psiFn f s p = 0)
    (hsub : ∀ p, psiSub R (pszF φ₁ φ₂) f p =
      φ₂ p.1 * (pszInd 0 p.2.1 * (pszInd R p.2.2.1 * φ₁ p.2.2.2))) :
    ∫ p, pszF φ₁ φ₂ p * psiFn f s p ∂(plProd μ) =
      zeta χ₂ μ φ₂ s * ((∫ x, pszInd 0 x ∂μ) * ((∫ x, pszInd R x ∂μ) * zeta χ₁ μ φ₁ s)) := by
  obtain ⟨h1, h2, h3⟩ := psi_norm_le_of_bound χ₁ χ₂ hs
  have e1 : ∀ p, pszF φ₁ φ₂ p * psiFn f s p = psiReg χ₁ χ₂ R (pszF φ₁ φ₂) f s p := by
    intro p
    rw [← psi_reg_eq hf R (pszF φ₁ φ₂) s p]
    by_cases hp : p ∈ plRegion R
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp, hsupp p hp, mul_zero]
  obtain ⟨_, _, hrhs⟩ := psi_rhs μ hχ₁ hχ₂ (psi_isLocallyConstant_sub hf R hF)
    (psi_hasCompactSupport_sub hR hFs f)
  have e2 : ∀ p, psiSub R (pszF φ₁ φ₂) f p * zetaFn χ₂ s p.1 * zetaFn χ₁ s p.2.2.2 =
      (φ₂ p.1 * zetaFn χ₂ s p.1) * (pszInd 0 p.2.1 * (pszInd R p.2.2.1 *
        (φ₁ p.2.2.2 * zetaFn χ₁ s p.2.2.2))) := by
    intro p
    rw [hsub p]
    ring
  rw [integral_congr_ae (μ := plProd μ) (Eventually.of_forall e1),
    psi_region_eq μ hχ₁ hχ₂ h1 h3 hf hF hFs hR (hrhs s h1 h2).1,
    integral_congr_ae (μ := plProd μ) (Eventually.of_forall e2),
    pl_integral_prod4 μ (fun x => φ₂ x * zetaFn χ₂ s x) (pszInd 0) (pszInd R)
      (fun x => φ₁ x * zetaFn χ₁ s x)]
  rfl

end Product

section Main

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The integrals of the principal series give $L(s, \chi_1) L(s, \chi_2)$.** The statement `Langlands.LocalGL2.PSZetaGenerates K` holds, with one Schwartz-Bruhat function, the vector `pszVec` for a small congruence subgroup and a constant Laurent polynomial. -/
theorem psZetaGenerates_holds : PSZetaGenerates K := by
  intro χ₁ χ₂ hχ₁ hχ₂
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  obtain ⟨φ₁, hφ₁l, hφ₁s, -, hφ₁⟩ := psz_exists_tate (Measure.addHaar : Measure K) χ₁ hχ₁
  obtain ⟨φ₂, hφ₂l, hφ₂s, hφ₂0, hφ₂⟩ := psz_exists_tate (Measure.addHaar : Measure K) χ₂ hχ₂
  have hF := psz_isLocallyConstant_F hφ₁l hφ₂l
  have hFs := psz_hasCompactSupport_F hφ₁s hφ₂s
  obtain ⟨-, N, -, -, hN⟩ := pl_exists_forall_add_eq hF hFs
  obtain ⟨γ, hγ0, hγ1, hθγ⟩ := exists_congruence_borelChar (hχ₁.mul isSmoothChar_sqrtAbsChar)
    (hχ₂.mul isSmoothChar_sqrtAbsChar.inv)
  rw [← borelChar_mul_sqrtModulus] at hθγ
  obtain ⟨N₀, hN₀⟩ := exists_ordBall_subset ((isOpen_valuation_sub_lt (0 : K) γ).mem_nhds
    (by simpa using zero_lt_iff.2 hγ0))
  set M : ℤ := max N₀ (max N 0) with hM
  have hM0 : 0 ≤ M := le_max_of_le_right (le_max_right _ _)
  have hMN : N ≤ M := le_max_of_le_right (le_max_left _ _)
  have hMN₀ : N₀ ≤ M := le_max_left _ _
  have hγ' : valuation K ((unif K : K) ^ M) ≤ γ := by
    have hϖ : ((unif K : K) ^ M) ≠ 0 := zpow_ne_zero _ (Units.ne_zero _)
    have h := hN₀ ((mem_ordBall_of_ne_zero hϖ).2 (by rw [ord_zpow, ord_unif, mul_one]; exact hMN₀))
    simp only [Set.mem_ofPred_eq, sub_zero] at h
    exact h.le
  set U := congruence K (valuation K ((unif K : K) ^ M)) (psz_val_ne_zero M) (psz_val_le_one hM0)
  have hθU : ∀ b : borel K, (b : GL (Fin 2) K) ∈ U → (borelChar χ₁ χ₂ * sqrtModulus K) b = 1 :=
    fun b hb => by
      have hb' : IsSmallMatrix _ ((b : GL (Fin 2) K).1 - 1) ∧
          IsSmallMatrix _ (((b : GL (Fin 2) K)⁻¹).1 - 1) := hb
      exact hθγ b ⟨fun i j => (hb'.1 i j).trans_le hγ', fun i j => (hb'.2 i j).trans_le hγ'⟩
  have hv := psz_vec_mem (isOpen_congruence _ _ _) hθU
  let vv : (principalSeries K χ₁ χ₂).V := ⟨pszVec χ₁ χ₂ U, hv⟩
  obtain ⟨c, hc0, hcJ⟩ := psi_exists_scalar (K := K) (Measure.addHaar : Measure K)
  have hV₀ : (((Measure.addHaar : Measure K).real (ordShell K 0) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (measureReal_ordShell_ne_zero _)
  have hI₀ : (((Measure.addHaar : Measure K).real (ordBall K 0) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (psz_measureReal_ne_zero _ 0)
  have hI₁ : (((Measure.addHaar : Measure K).real (ordBall K (M + 1)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (psz_measureReal_ne_zero _ (M + 1))
  have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc0.ne'
  refine ⟨1, fun _ => pszF φ₁ φ₂ ∘ psiE K, fun _ => vv,
    fun _ => Polynomial.C ((c : ℂ) * ((((Measure.addHaar : Measure K).real (ordShell K 0) : ℝ) : ℂ) *
      ((((Measure.addHaar : Measure K).real (ordBall K 0) : ℝ) : ℂ) *
        ((((Measure.addHaar : Measure K).real (ordBall K (M + 1)) : ℝ) : ℂ) *
          (((Measure.addHaar : Measure K).real (ordShell K 0) : ℝ) : ℂ)))))⁻¹, 0, psiBound χ₁ χ₂,
    fun _ => ⟨hF.comp_continuous (psiE K).continuous, hFs.comp_homeomorph (psiE K)⟩,
    fun s hs => ?_⟩
  obtain ⟨h1, h2, -⟩ := psi_norm_le_of_bound χ₁ χ₂ hs
  have hJ := hcJ (fun x => (pszF φ₁ φ₂ ∘ psiE K) x * psiMat vv.1 s x)
  beta_reduce at hJ
  have hpsi : ∫ p, (pszF φ₁ φ₂ ∘ psiE K) ((psiE K).symm p) * psiMat vv.1 s ((psiE K).symm p)
      ∂(plProd (Measure.addHaar : Measure K)) =
        ∫ p, pszF φ₁ φ₂ p * psiFn (pszVec χ₁ χ₂ U) s p ∂(plProd (Measure.addHaar : Measure K)) :=
    integral_congr_ae (Eventually.of_forall fun p => by
      beta_reduce
      rw [Function.comp_apply, Homeomorph.apply_symm_apply]
      rfl)
  have hsupp : ∀ p ∉ plRegion (M + 1), psiFn (pszVec χ₁ χ₂ U) s p = 0 :=
    fun p hp => psz_fn_eq_zero (fun t ht => psz_mem_ordBall M ht) hv s hp
  have hsub := psz_sub_eq hφ₂0 (by omega : N ≤ M + 1) (by omega : (0 : ℤ) ≤ M + 1) hN
    (f := pszVec χ₁ χ₂ U) (fun t ht => psz_vec_lower hθU (psz_val_lt M ht))
  rw [Fin.sum_univ_one]
  beta_reduce
  rw [Polynomial.eval_C, pow_zero, div_one, hJ, hpsi,
    psz_integral (Measure.addHaar : Measure K) hχ₁ hχ₂ hs hv hF hFs (by omega) hsupp hsub,
    psz_integral_ind, psz_integral_ind, hφ₁ s h1, hφ₂ s h2]
  field_simp

/-- **The L-factor of the principal series.** For smooth $\chi_1, \chi_2$, the function $L(s, \chi_1) L(s, \chi_2)$ is the Godement-Jacquet L-factor of the principal series of $(\chi_1, \chi_2)$, if `PSZetaCoeffSpan` and `PSZetaRealize` hold. -/
theorem psz_isGJLFactor (h₁ : PSZetaCoeffSpan K) (h₂ : PSZetaRealize K) {χ₁ χ₂ : Kˣ →* ℂˣ}
    (hχ₁ : IsSmoothChar K χ₁) (hχ₂ : IsSmoothChar K χ₂) :
    IsGJLFactor K (principalSeries K χ₁ χ₂) fun s =>
      charLFactor K (unif K) χ₁ s * charLFactor K (unif K) χ₂ s :=
  psi_isGJLFactor h₁ h₂ psZetaGenerates_holds hχ₁ hχ₂

end Main

end Langlands.LocalGL2
