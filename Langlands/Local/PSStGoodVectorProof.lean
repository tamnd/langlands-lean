/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.PSStZetaGoodProof

/-!
# A good vector of the principal series for the Steinberg L-factor

Let $K$ be a nonarchimedean local field with residue field of $q$ elements and let $\chi_1 = \chi_2 |\cdot|$ with $\chi_1$ trivial on $\mathcal{O}_K^\times$. This file proves the statement `Langlands.LocalGL2.PSStGoodVector` of `Langlands/Local/PSStZetaGoodProof.lean`: the normalized principal series of $(\chi_1, \chi_2)$ has a nonzero vector $f$ such that $Z(\Phi, f, s) = \int \Phi(x) f(x) |\det x|^{s - 3/2} \, dx$ is good for $L(s, \chi_1)$ for each Schwartz-Bruhat function $\Phi$. With `Langlands.LocalGL2.psStZetaGood_of_goodVector`, this proves `Langlands.LocalGL2.PSStZetaGood`.

## Main results

* `Langlands.LocalGL2.pssv_good_rhs`: for $G$ locally constant with compact support on $K^4$ with $\int \int \int G(0, b, t, d) \, dd \, dt \, db = 0$, the integral $\int G(a, b, t, d) \chi_2(a) |a|^{s - 1} \chi_1(d) |d|^{s - 1}$ is good for $L(s, \chi_1)$.
* `Langlands.LocalGL2.pssv_vec_lower`: the vector `pszVec` of the congruence subgroup of level $\varpi^M$ is $\mathbf{1}_{\varpi^{M + 1} \mathcal{O}_K}(t)$ at $n^-(t)$.
* `Langlands.LocalGL2.pssv_vec_w`: this vector is zero at $n^-(t) w$ for $t \in \varpi \mathcal{O}_K$.
* `Langlands.LocalGL2.psStGoodVector_holds`: the statement `PSStGoodVector`.
* `Langlands.LocalGL2.psStZetaGood_holds`: the statement `PSStZetaGood`.
* `Langlands.LocalGL2.psLFactorSteinberg_holds`: the statement `PSLFactorSteinberg`, the L-factor of a twisted Steinberg representation.
* `Langlands.LocalGL2.nonSupercuspidalLLC_holds`: the statement `NonSupercuspidalLLC`, the correspondence for the representations of GL(2) that are not supercuspidal.

## Proof

Let $v_M$ = `pszVec` for the congruence subgroup of level $\varpi^M$, with $M$ large, and let $f = v_M - q v_{M + 1}$. Then $f(1) = 1 - q \ne 0$ and $f(n^-(t)) = \varphi(t) = \mathbf{1}_{\varpi^{M + 1} \mathcal{O}_K}(t) - q \mathbf{1}_{\varpi^{M + 2} \mathcal{O}_K}(t)$, so $\int \varphi = 0$. Since $f(n^-(t) w) = 0$ for $t \in \varpi \mathcal{O}_K$, the second region of `Langlands.LocalGL2.psi_split` gives nothing, and $Z(\Phi, f, s)$ is a constant times $\int G(a, b, t, d) \chi_2(a) |a|^{s - 1} \chi_1(d) |d|^{s - 1}$ with $G(a, b, t, d) = \mathbf{1}_{\mathcal{O}_K}(t) F(a, b, a t, d + t b) \varphi(t)$.

Write $G$ as a finite sum $\sum_r G(r) \mathbf{1}_{B_1(r)}(a) \mathbf{1}_{B_2(r)}(b) \mathbf{1}_{B_3(r)}(t) \mathbf{1}_{B_4(r)}(d)$ of products of balls of radius $q^{-N}$. A ball $B_1(r)$ that does not contain $0$ gives a Laurent polynomial in $q^{-s}$, so these terms are good for $L(s, \chi_1)$. The balls $B_1(r)$ that contain $0$ are $\varpi^N \mathcal{O}_K$, and these terms give $T_N(s, \chi_2) Z(\psi, \chi_1, s)$ with $\psi = \sum_r G(r) \mathrm{vol}(B_2(r)) \mathrm{vol}(B_3(r)) \mathbf{1}_{B_4(r)}$. Then $\int \psi = \int \int \int G(0, b, t, d)$, and this is zero: the integral over $d$ of $F(0, b, 0, d + t b)$ does not depend on $t$, and $\int \varphi = 0$. By `Langlands.LocalGL2.pssg_good_tate`, the product $T_N(s, \chi_2) Z(\psi, \chi_1, s)$ is good for $L(s, \chi_1)$.

## References

* H. Jacquet, R. P. Langlands, Automorphic forms on GL(2), LNM 114, Springer, 1970, section 3.
* C. J. Bushnell, G. Henniart, The local Langlands conjecture for GL(2), Grundlehren 335, Springer, 2006, chapter 6, section 26.
-/

namespace Langlands.LocalGL2

universe u

open LocalGL1 GL2 SmoothRep MeasureTheory Topology Filter ValuativeRel

section Sum

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- A finite combination of ball indicators is locally constant. -/
theorem pssv_isLocallyConstant_sum {ι : Type*} (S : Finset ι) (c : ι → ℂ) (b : ι → K) (N : ℤ) :
    IsLocallyConstant fun y => ∑ i ∈ S, c i * ballIndicator (b i) N y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsLocallyConstant.const 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact IsLocallyConstant.comp₂ (isLocallyConstant_ballIndicator (b a) N) ih
      fun u v => c a * u + v

/-- A finite combination of ball indicators has compact support. -/
theorem pssv_hasCompactSupport_sum {ι : Type*} (S : Finset ι) (c : ι → ℂ) (b : ι → K) (N : ℤ) :
    HasCompactSupport fun y => ∑ i ∈ S, c i * ballIndicator (b i) N y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact HasCompactSupport.zero
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    have h1 : HasCompactSupport ((fun _ => c a) * ballIndicator (b a) N) :=
      (hasCompactSupport_ballIndicator (b a) N).mul_left
    exact h1.add ih

/-- The value of a ball indicator at $0$. -/
theorem pssv_ballIndicator_zero (r : K) (N : ℤ) [Decidable (r ∈ ordBall K N)] :
    ballIndicator r N 0 = if r ∈ ordBall K N then 1 else 0 := by
  unfold ballIndicator
  rw [zero_sub]
  by_cases h : r ∈ ordBall K N
  · rw [Set.indicator_of_mem (neg_mem_ordBall h), ite_eq_left h, Pi.one_apply]
  · have h' : -r ∉ ordBall K N := fun h' => h (by simpa using neg_mem_ordBall h')
    rw [Set.indicator_of_notMem h', ite_eq_right h]

end Sum

section Tate

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]

omit [BorelSpace K] [μ.IsAddHaarMeasure] in
/-- If $r \in \varpi^N \mathcal{O}_K$, then the zeta integral of the ball $r + \varpi^N \mathcal{O}_K$ is $T_N(s, \chi)$. -/
theorem pssv_zeta_ball_of_mem (χ : Kˣ →* ℂˣ) {r : K} {N : ℤ} (hr : r ∈ ordBall K N) (s : ℂ) :
    zeta χ μ (ballIndicator r N) s = ballZeta χ μ (fun _ => 1) s N := by
  unfold zeta ballZeta ballIndicator
  congr 1
  funext y
  by_cases hy : y ∈ ordBall K N
  · have hy' : y - r ∈ ordBall K N := by
      rw [sub_eq_add_neg]
      exact add_mem_ordBall hy (neg_mem_ordBall hr)
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy', Pi.one_apply, one_mul]
  · have hy' : y - r ∉ ordBall K N := fun h => hy (by simpa using add_mem_ordBall h hr)
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy', zero_mul]

/-- If $r \notin \varpi^N \mathcal{O}_K$, then the zeta integral of the ball $r + \varpi^N \mathcal{O}_K$ is a Laurent polynomial in $q^{-s}$. -/
theorem pssv_good_zeta_ball (χ : Kˣ →* ℂˣ) (hχ : IsSmoothChar K χ) {r : K} {N : ℤ}
    (hr : r ∉ ordBall K N) : PlGood K (fun _ => 1) (zeta χ μ (ballIndicator r N)) := by
  classical
  obtain ⟨A, M, N', hA⟩ := exists_zeta_eq χ μ hχ (isLocallyConstant_ballIndicator r N)
    (hasCompactSupport_ballIndicator r N)
  refine ⟨A, M, zetaBound χ, fun s hs => ?_⟩
  beta_reduce
  rw [hA s (norm_zetaRatio_le χ hs), pssv_ballIndicator_zero r N, ite_eq_right hr]
  ring

omit [BorelSpace K] [μ.IsAddHaarMeasure] in
/-- The integral of a finite combination of ball indicators. -/
theorem pssv_integral_sum {ι : Type*} (S : Finset ι) (c : ι → ℂ) (b : ι → K) (N : ℤ)
    (hb : ∀ i, Integrable (ballIndicator (b i) N) μ) :
    ∫ y, ∑ i ∈ S, c i * ballIndicator (b i) N y ∂μ =
      ∑ i ∈ S, c i * ∫ y, ballIndicator (b i) N y ∂μ := by
  rw [integral_finsetSum _ fun i _ => (hb i).const_mul _]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-- The zeta integral of a finite combination of ball indicators. -/
theorem pssv_zeta_sum (χ : Kˣ →* ℂˣ) (hχ : IsSmoothChar K χ) {s : ℂ} (hs : ‖zetaRatio χ s‖ ≤ 1)
    {ι : Type*} (S : Finset ι) (c : ι → ℂ) (b : ι → K) (N : ℤ) :
    zeta χ μ (fun y => ∑ i ∈ S, c i * ballIndicator (b i) N y) s =
      ∑ i ∈ S, c i * zeta χ μ (ballIndicator (b i) N) s := by
  unfold zeta
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun i _ =>
    (pl_integrable_ballIndicator_zetaFn μ χ hχ hs (b i) N).const_mul _]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-- **The integral of the four coordinates with the pole of $L(s, \chi_2)$ removed.** Let $\chi_1 = \chi_2 |\cdot|$ with $\chi_1$ trivial on $\mathcal{O}_K^\times$, and let $G$ be locally constant with compact support on $K^4$ with $\int \int \int G(0, b, t, d) \, dd \, dt \, db = 0$. Then $\int G(a, b, t, d) \chi_2(a) |a|^{s - 1} \chi_1(d) |d|^{s - 1}$ is good for $L(s, \chi_1)$. -/
theorem pssv_good_rhs {χ₁ χ₂ : Kˣ →* ℂˣ} (hχ₁ : IsSmoothChar K χ₁) (hχ₂ : IsSmoothChar K χ₂)
    (h : χ₁ = χ₂ * absChar K) (hunr : ∀ x : Kˣ, normAbs K x = 1 → χ₁ x = 1)
    {G : K × K × K × K → ℂ} (hG : IsLocallyConstant G) (hGs : HasCompactSupport G)
    (h0 : ∫ b, ∫ t, ∫ d, G (0, b, t, d) ∂μ ∂μ ∂μ = 0) :
    PlGood K (charLFactor K (unif K) χ₁)
      fun s => ∫ p, G p * zetaFn χ₂ s p.1 * zetaFn χ₁ s p.2.2.2 ∂(plProd μ) := by
  classical
  obtain ⟨N, T, hdec⟩ := pl_exists_eq_sum hG hGs
  have hbi : ∀ b : K, Integrable (ballIndicator b N) μ := fun b => pl_integrable_ballIndicator μ b N
  -- The expansion of the integral of $G$ along the balls.
  have hexp : ∀ s : ℂ, ‖zetaRatio χ₁ s‖ ≤ 1 → ‖zetaRatio χ₂ s‖ ≤ 1 →
      ∫ p, G p * zetaFn χ₂ s p.1 * zetaFn χ₁ s p.2.2.2 ∂(plProd μ) =
        ∑ r ∈ T ×ˢ T ×ˢ T ×ˢ T, G r * (zeta χ₂ μ (ballIndicator r.1 N) s *
          ((∫ x, ballIndicator r.2.1 N x ∂μ) * ((∫ x, ballIndicator r.2.2.1 N x ∂μ) *
            zeta χ₁ μ (ballIndicator r.2.2.2 N) s))) := by
    intro s hs hs'
    have hpt : (fun p => G p * zetaFn χ₂ s p.1 * zetaFn χ₁ s p.2.2.2) =
        fun p => ∑ r ∈ T ×ˢ T ×ˢ T ×ˢ T, G r *
          ((ballIndicator r.1 N p.1 * zetaFn χ₂ s p.1) *
            (ballIndicator r.2.1 N p.2.1 * (ballIndicator r.2.2.1 N p.2.2.1 *
              (ballIndicator r.2.2.2 N p.2.2.2 * zetaFn χ₁ s p.2.2.2)))) := by
      funext p
      rw [hdec p, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    have hint : ∀ r : K × K × K × K, Integrable (fun p : K × K × K × K =>
        (ballIndicator r.1 N p.1 * zetaFn χ₂ s p.1) *
          (ballIndicator r.2.1 N p.2.1 * (ballIndicator r.2.2.1 N p.2.2.1 *
            (ballIndicator r.2.2.2 N p.2.2.2 * zetaFn χ₁ s p.2.2.2)))) (plProd μ) := fun r =>
      pl_integrable_prod4 μ (f₁ := fun x => ballIndicator r.1 N x * zetaFn χ₂ s x)
        (f₂ := ballIndicator r.2.1 N) (f₃ := ballIndicator r.2.2.1 N)
        (f₄ := fun x => ballIndicator r.2.2.2 N x * zetaFn χ₁ s x)
        (pl_integrable_ballIndicator_zetaFn μ χ₂ hχ₂ hs' r.1 N) (hbi r.2.1) (hbi r.2.2.1)
        (pl_integrable_ballIndicator_zetaFn μ χ₁ hχ₁ hs r.2.2.2 N)
    rw [hpt, integral_finsetSum _ fun r _ => (hint r).const_mul _]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_const_mul, pl_integral_prod4 μ (fun x => ballIndicator r.1 N x * zetaFn χ₂ s x)
      (ballIndicator r.2.1 N) (ballIndicator r.2.2.1 N)
      (fun x => ballIndicator r.2.2.2 N x * zetaFn χ₁ s x)]
    rfl
  -- The expansion of the hypothesis along the balls.
  have hexp0 : ∑ r ∈ T ×ˢ T ×ˢ T ×ˢ T, G r * (ballIndicator r.1 N 0 *
      ((∫ x, ballIndicator r.2.1 N x ∂μ) * ((∫ x, ballIndicator r.2.2.1 N x ∂μ) *
        ∫ x, ballIndicator r.2.2.2 N x ∂μ))) = 0 := by
    refine Eq.trans ?_ h0
    have e3 : ∀ b t : K, ∫ d, G (0, b, t, d) ∂μ = ∑ r ∈ T ×ˢ T ×ˢ T ×ˢ T,
        (G r * ballIndicator r.1 N 0 * ballIndicator r.2.1 N b * ballIndicator r.2.2.1 N t) *
          ∫ x, ballIndicator r.2.2.2 N x ∂μ := by
      intro b t
      have : (fun d => G (0, b, t, d)) = fun d => ∑ r ∈ T ×ˢ T ×ˢ T ×ˢ T,
          (G r * ballIndicator r.1 N 0 * ballIndicator r.2.1 N b * ballIndicator r.2.2.1 N t) *
            ballIndicator r.2.2.2 N d := by
        funext d
        rw [hdec (0, b, t, d)]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      rw [this, pssv_integral_sum μ (T ×ˢ T ×ˢ T ×ˢ T) _
        (fun r : K × K × K × K => r.2.2.2) N fun r => hbi _]
    have e2 : ∀ b : K, ∫ t, ∫ d, G (0, b, t, d) ∂μ ∂μ = ∑ r ∈ T ×ˢ T ×ˢ T ×ˢ T,
        (G r * ballIndicator r.1 N 0 * ballIndicator r.2.1 N b *
          ∫ x, ballIndicator r.2.2.2 N x ∂μ) * ∫ x, ballIndicator r.2.2.1 N x ∂μ := by
      intro b
      have : (fun t => ∫ d, G (0, b, t, d) ∂μ) = fun t => ∑ r ∈ T ×ˢ T ×ˢ T ×ˢ T,
          (G r * ballIndicator r.1 N 0 * ballIndicator r.2.1 N b *
            ∫ x, ballIndicator r.2.2.2 N x ∂μ) * ballIndicator r.2.2.1 N t := by
        funext t
        rw [e3 b t]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      rw [this, pssv_integral_sum μ (T ×ˢ T ×ˢ T ×ˢ T) _
        (fun r : K × K × K × K => r.2.2.1) N fun r => hbi _]
    have e1 : (fun b => ∫ t, ∫ d, G (0, b, t, d) ∂μ ∂μ) = fun b => ∑ r ∈ T ×ˢ T ×ˢ T ×ˢ T,
        (G r * ballIndicator r.1 N 0 * (∫ x, ballIndicator r.2.2.2 N x ∂μ) *
          ∫ x, ballIndicator r.2.2.1 N x ∂μ) * ballIndicator r.2.1 N b := by
      funext b
      rw [e2 b]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [e1, pssv_integral_sum μ (T ×ˢ T ×ˢ T ×ˢ T) _
        (fun r : K × K × K × K => r.2.1) N fun r => hbi _]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  -- The function $\psi$ and its integral.
  have hψl := pssv_isLocallyConstant_sum ((T ×ˢ T ×ˢ T ×ˢ T).filter fun r => r.1 ∈ ordBall K N)
    (fun r => G r * ((∫ x, ballIndicator r.2.1 N x ∂μ) * ∫ x, ballIndicator r.2.2.1 N x ∂μ))
    (fun r => r.2.2.2) N
  have hψs := pssv_hasCompactSupport_sum ((T ×ˢ T ×ˢ T ×ˢ T).filter fun r => r.1 ∈ ordBall K N)
    (fun r => G r * ((∫ x, ballIndicator r.2.1 N x ∂μ) * ∫ x, ballIndicator r.2.2.1 N x ∂μ))
    (fun r => r.2.2.2) N
  have hψ0 : ∫ y, (∑ r ∈ (T ×ˢ T ×ˢ T ×ˢ T).filter fun r => r.1 ∈ ordBall K N,
      G r * ((∫ x, ballIndicator r.2.1 N x ∂μ) * ∫ x, ballIndicator r.2.2.1 N x ∂μ) *
        ballIndicator r.2.2.2 N y) ∂μ = 0 := by
    rw [pssv_integral_sum μ ((T ×ˢ T ×ˢ T ×ˢ T).filter fun r => r.1 ∈ ordBall K N) _
      (fun r : K × K × K × K => r.2.2.2) N fun r => hbi _, Finset.sum_filter]
    refine Eq.trans ?_ hexp0
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pssv_ballIndicator_zero r.1 N]
    split_ifs <;> ring
  have hT := pssg_good_tate μ hχ₁ hχ₂ h hunr hψl hψs hψ0 N
  have hR : PlGood K (charLFactor K (unif K) χ₁) fun s =>
      ∑ r ∈ (T ×ˢ T ×ˢ T ×ˢ T).filter (fun r => ¬r.1 ∈ ordBall K N),
        G r * (zeta χ₂ μ (ballIndicator r.1 N) s *
          ((∫ x, ballIndicator r.2.1 N x ∂μ) * ((∫ x, ballIndicator r.2.2.1 N x ∂μ) *
            zeta χ₁ μ (ballIndicator r.2.2.2 N) s))) :=
    pl_good_sum _ fun r hr => pl_good_const_mul (G r) (pl_good_congr (pl_good_mul
      (pssv_good_zeta_ball μ χ₂ hχ₂ (Finset.mem_filter.1 hr).2)
      (pl_good_const_mul _ (pl_good_const_mul _
        (pl_good_zeta μ χ₁ hχ₁ (isLocallyConstant_ballIndicator r.2.2.2 N)
          (hasCompactSupport_ballIndicator r.2.2.2 N))))) fun s => one_mul _)
  refine pl_good_of_eq (pl_good_add hT hR) (max (zetaBound χ₁) (zetaBound χ₂)) fun s hs => ?_
  have hs1 := norm_zetaRatio_le χ₁ (lt_of_le_of_lt (le_max_left _ _) hs)
  have hs2 := norm_zetaRatio_le χ₂ (lt_of_le_of_lt (le_max_right _ _) hs)
  rw [hexp s hs1 hs2, pssv_zeta_sum μ χ₁ hχ₁ hs1
    ((T ×ˢ T ×ˢ T ×ˢ T).filter fun r => r.1 ∈ ordBall K N) _ (fun r : K × K × K × K => r.2.2.2) N, Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not (T ×ˢ T ×ˢ T ×ˢ T) (fun r => r.1 ∈ ordBall K N)]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [pssv_zeta_ball_of_mem μ χ₂ (Finset.mem_filter.1 hr).2 s]
  ring

end Tate

section Vector

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The congruence subgroup of level $\varpi^M$ for $M \ge 0$. -/
noncomputable abbrev pssvU (M : ℤ) (hM : 0 ≤ M) : Subgroup (GL (Fin 2) K) :=
  congruence K (valuation K ((unif K : K) ^ M)) (psz_val_ne_zero M) (psz_val_le_one hM)

/-- **The level.** There is $M_0 \ge 0$ such that the character $\chi_1 \otimes \chi_2 \cdot \delta_B^{1/2}$ is trivial on $B \cap U$ for the congruence subgroup $U$ of each level $\varpi^M$ with $M \ge M_0$. -/
theorem pssv_exists_level {χ₁ χ₂ : Kˣ →* ℂˣ} (hχ₁ : IsSmoothChar K χ₁) (hχ₂ : IsSmoothChar K χ₂) :
    ∃ M₀ : ℤ, 0 ≤ M₀ ∧ ∀ (M : ℤ) (hM : 0 ≤ M), M₀ ≤ M → ∀ b : borel K,
      (b : GL (Fin 2) K) ∈ pssvU M hM → (borelChar χ₁ χ₂ * sqrtModulus K) b = 1 := by
  obtain ⟨γ, hγ0, hγ1, hθγ⟩ := exists_congruence_borelChar (hχ₁.mul isSmoothChar_sqrtAbsChar)
    (hχ₂.mul isSmoothChar_sqrtAbsChar.inv)
  rw [← borelChar_mul_sqrtModulus] at hθγ
  obtain ⟨N₀, hN₀⟩ := exists_ordBall_subset ((isOpen_valuation_sub_lt (0 : K) γ).mem_nhds
    (by simpa using zero_lt_iff.2 hγ0))
  refine ⟨max N₀ 0, le_max_right _ _, fun M hM hM₀ b hb => ?_⟩
  have hγ' : valuation K ((unif K : K) ^ M) ≤ γ := by
    have hϖ : ((unif K : K) ^ M) ≠ 0 := zpow_ne_zero _ (Units.ne_zero _)
    have h := hN₀ ((mem_ordBall_of_ne_zero hϖ).2 (by
      rw [ord_zpow, ord_unif, mul_one]; exact le_trans (le_max_left _ _) hM₀))
    simp only [Set.mem_ofPred_eq, sub_zero] at h
    exact h.le
  have hb' : IsSmallMatrix _ ((b : GL (Fin 2) K).1 - 1) ∧
      IsSmallMatrix _ (((b : GL (Fin 2) K)⁻¹).1 - 1) := hb
  exact hθγ b ⟨fun i j => (hb'.1 i j).trans_le hγ', fun i j => (hb'.2 i j).trans_le hγ'⟩

/-- **The vector on the lower unipotent matrices.** The vector `pszVec` of the congruence subgroup of level $\varpi^M$ is $\mathbf{1}_{\varpi^{M + 1} \mathcal{O}_K}(t)$ at $n^-(t)$. -/
theorem pssv_vec_lower {χ₁ χ₂ : Kˣ →* ℂˣ} {M : ℤ} {hM : 0 ≤ M}
    (hθU : ∀ b : borel K, (b : GL (Fin 2) K) ∈ pssvU M hM → (borelChar χ₁ χ₂ * sqrtModulus K) b = 1)
    (t : K) : pszVec χ₁ χ₂ (pssvU M hM) (lowerUnip t) = pszInd (M + 1) t := by
  by_cases ht : t ∈ ordBall K (M + 1)
  · rw [psz_ind_of_mem ht]
    exact psz_vec_lower hθU (psz_val_lt M ht)
  · rw [psz_ind_of_notMem ht]
    by_contra hne
    have h := (psz_vec_support hne).2
    have e : (lowerUnip t).1 1 0 / (lowerUnip t).1 1 1 = t := by
      simp [lowerUnip]
    rw [e] at h
    exact ht (psz_mem_ordBall M h)

/-- **The vector on the translates by $w$.** The vector `pszVec` of the congruence subgroup of level $\varpi^M$ is zero at $n^-(t) w$ for $t \in \varpi \mathcal{O}_K$. -/
theorem pssv_vec_w {χ₁ χ₂ : Kˣ →* ℂˣ} {M : ℤ} {hM : 0 ≤ M} {t : K} (ht : t ∈ ordBall K 1) :
    pszVec χ₁ χ₂ (pssvU M hM) (lowerUnip t * psiW) = 0 := by
  by_contra hne
  obtain ⟨h11, h10⟩ := psz_vec_support hne
  have e11 : (lowerUnip t * psiW).1 1 1 = t := by
    change ((!![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) K) *
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K)) 1 1 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e10 : (lowerUnip t * psiW).1 1 0 = 1 := by
    change ((!![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) K) *
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K)) 1 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [e11] at h11
  rw [e10, e11] at h10
  have h1 : 1 / t ∈ ordBall K 1 := ordBall_anti (by omega) (psz_mem_ordBall M h10)
  have hinv : (1 / t : K) ≠ 0 := one_div_ne_zero h11
  have ht' := (mem_ordBall_of_ne_zero h11).1 ht
  have h1' := (mem_ordBall_of_ne_zero hinv).1 h1
  rw [one_div, ord_inv h11] at h1'
  omega

end Vector

section Good

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The function $f = v_M - q v_{M + 1}$, with $v_M$ = `pszVec` of the congruence subgroup of level $\varpi^M$. -/
noncomputable def pssvFun (χ₁ χ₂ : Kˣ →* ℂˣ) (M : ℤ) (hM : 0 ≤ M) : GL (Fin 2) K → ℂ :=
  pszVec χ₁ χ₂ (pssvU M hM) - (residueCard K : ℂ) • pszVec χ₁ χ₂ (pssvU (M + 1) (by omega))

/-- The value of `pssvFun`. -/
theorem pssv_fun_apply (χ₁ χ₂ : Kˣ →* ℂˣ) {M : ℤ} (hM : 0 ≤ M) (g : GL (Fin 2) K) :
    pssvFun χ₁ χ₂ M hM g = pszVec χ₁ χ₂ (pssvU M hM) g -
      (residueCard K : ℂ) * pszVec χ₁ χ₂ (pssvU (M + 1) (by omega)) g :=
  rfl

/-- The function `pssvFun` at $n^-(t)$. -/
theorem pssv_fun_lower {χ₁ χ₂ : Kˣ →* ℂˣ} {M : ℤ} {hM : 0 ≤ M}
    (hθ : ∀ (M' : ℤ) (hM' : 0 ≤ M'), M ≤ M' → ∀ b : borel K,
      (b : GL (Fin 2) K) ∈ pssvU M' hM' → (borelChar χ₁ χ₂ * sqrtModulus K) b = 1) (t : K) :
    pssvFun χ₁ χ₂ M hM (lowerUnip t) =
      pszInd (M + 1) t - (residueCard K : ℂ) * pszInd (M + 1 + 1) t := by
  rw [pssv_fun_apply, pssv_vec_lower (hθ M hM le_rfl),
    pssv_vec_lower (hθ (M + 1) (by omega) (by omega))]

/-- The function `pssvFun` is zero at $n^-(t) w$ for $t \in \varpi \mathcal{O}_K$. -/
theorem pssv_fun_w {χ₁ χ₂ : Kˣ →* ℂˣ} {M : ℤ} {hM : 0 ≤ M} {t : K} (ht : t ∈ ordBall K 1) :
    pssvFun χ₁ χ₂ M hM (lowerUnip t * psiW) = 0 := by
  rw [pssv_fun_apply, pssv_vec_w ht, pssv_vec_w ht, mul_zero, sub_zero]

/-- The function `pssvFun` is in the principal series. -/
theorem pssv_fun_mem {χ₁ χ₂ : Kˣ →* ℂˣ} {M : ℤ} {hM : 0 ≤ M}
    (hθ : ∀ (M' : ℤ) (hM' : 0 ≤ M'), M ≤ M' → ∀ b : borel K,
      (b : GL (Fin 2) K) ∈ pssvU M' hM' → (borelChar χ₁ χ₂ * sqrtModulus K) b = 1) :
    pssvFun χ₁ χ₂ M hM ∈ principalSeriesSpace K χ₁ χ₂ :=
  Submodule.sub_mem _ (psz_vec_mem (isOpen_congruence _ _ _) (hθ M hM le_rfl))
    (Submodule.smul_mem _ (residueCard K : ℂ)
      (psz_vec_mem (isOpen_congruence _ _ _) (hθ (M + 1) (by omega) (by omega))))

variable [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]

/-- The indicator function of a ball is integrable. -/
theorem pssv_integrable_ind (m : ℤ) : Integrable (pszInd (K := K) m) μ := by
  have e : pszInd (K := K) m = ballIndicator 0 m := by
    funext x
    exact congrArg (fun y => (ordBall K m).indicator (fun _ => (1 : ℂ)) y) (sub_zero x).symm
  rw [e]
  exact pl_integrable_ballIndicator μ 0 m

/-- The integral of $\mathbf{1}_{\varpi^{M + 1} \mathcal{O}_K} - q \mathbf{1}_{\varpi^{M + 2} \mathcal{O}_K}$ is zero. -/
theorem pssv_integral_ind (M : ℤ) :
    ∫ t, (pszInd (M + 1) t - (residueCard K : ℂ) * pszInd (M + 1 + 1) t) ∂μ = 0 := by
  have hq : (residueCard K : ℂ) ≠ 0 := by exact_mod_cast residueCard_pos'.ne'
  have e : (residueCard K : ℂ) ^ (-(M + 1)) =
      (residueCard K : ℂ) * (residueCard K : ℂ) ^ (-(M + 1 + 1)) := by
    rw [show -(M + 1) = 1 + -(M + 1 + 1) by ring, zpow_add₀ hq, zpow_one]
  rw [integral_sub (pssv_integrable_ind μ _) ((pssv_integrable_ind μ _).const_mul _),
    integral_const_mul, psz_integral_ind, psz_integral_ind, measureReal_ordBall μ (M + 1),
    measureReal_ordBall μ (M + 1 + 1)]
  simp only [Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_natCast]
  rw [e]
  ring

/-- **The vanishing at $a = 0$.** For $G$ = `psiSub 0 F f` with $f$ = `pssvFun`, the integral $\int \int \int G(0, b, t, d) \, dd \, dt \, db$ is zero. -/
theorem pssv_integral_zero {χ₁ χ₂ : Kˣ →* ℂˣ} {M : ℤ} {hM : 0 ≤ M}
    (hθ : ∀ (M' : ℤ) (hM' : 0 ≤ M'), M ≤ M' → ∀ b : borel K,
      (b : GL (Fin 2) K) ∈ pssvU M' hM' → (borelChar χ₁ χ₂ * sqrtModulus K) b = 1)
    (F : K × K × K × K → ℂ) :
    ∫ b, ∫ t, ∫ d, psiSub 0 F (pssvFun χ₁ χ₂ M hM) (0, b, t, d) ∂μ ∂μ ∂μ = 0 := by
  have hφ0 : ∀ t : K, (ordBall K 0).indicator 1 t *
      (pszInd (M + 1) t - (residueCard K : ℂ) * pszInd (M + 1 + 1) t) =
        pszInd (M + 1) t - (residueCard K : ℂ) * pszInd (M + 1 + 1) t := by
    intro t
    by_cases ht : t ∈ ordBall K 0
    · rw [Set.indicator_of_mem ht, Pi.one_apply, one_mul]
    · have h1 : t ∉ ordBall K (M + 1) := fun h => ht (ordBall_anti (by omega) h)
      have h2 : t ∉ ordBall K (M + 1 + 1) := fun h => ht (ordBall_anti (by omega) h)
      rw [Set.indicator_of_notMem ht, psz_ind_of_notMem h1, psz_ind_of_notMem h2]
      ring
  have e : ∀ b t : K, ∫ d, psiSub 0 F (pssvFun χ₁ χ₂ M hM) (0, b, t, d) ∂μ =
      (pszInd (M + 1) t - (residueCard K : ℂ) * pszInd (M + 1 + 1) t) *
        ∫ d, F (0, b, 0, d) ∂μ := by
    intro b t
    have : (fun d => psiSub 0 F (pssvFun χ₁ χ₂ M hM) (0, b, t, d)) =
        fun d => (pszInd (M + 1) t - (residueCard K : ℂ) * pszInd (M + 1 + 1) t) *
          F (0, b, 0, d + t * b) := by
      funext d
      simp only [psiSub, plSub, zero_mul]
      rw [pssv_fun_lower hθ, mul_right_comm, hφ0 t]
    rw [this, integral_const_mul,
      integral_add_right_eq_self (μ := μ) (fun d => F (0, b, 0, d)) (t * b)]
  simp_rw [e]
  have h2 : ∀ b : K, ∫ t, (pszInd (M + 1) t - (residueCard K : ℂ) * pszInd (M + 1 + 1) t) *
      ∫ d, F (0, b, 0, d) ∂μ ∂μ = 0 := by
    intro b
    rw [integral_mul_const, pssv_integral_ind μ M, zero_mul]
  simp only [h2, integral_zero]

end Good

section Main

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The good vector** (Jacquet and Langlands, section 3; Bushnell and Henniart, chapter 6, section 26). The statement `Langlands.LocalGL2.PSStGoodVector` holds. -/
theorem psStGoodVector_holds : PSStGoodVector K := by
  intro χ₁ χ₂ hχ₁ hχ₂ h hunr
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  obtain ⟨M, hM, hθ⟩ := pssv_exists_level hχ₁ hχ₂
  have hf : pssvFun χ₁ χ₂ M hM ∈ principalSeriesSpace K χ₁ χ₂ := pssv_fun_mem hθ
  refine ⟨psstOfFun hχ₁ hχ₂ ⟨_, hf⟩, ?_, ?_⟩
  · show ∀ Φ : Matrix (Fin 2) (Fin 2) K → ℂ, IsSchwartzBruhat K Φ →
      PlGood K (charLFactor K (unif K) χ₁) (pssgZ Φ (pssvFun χ₁ χ₂ M hM))
    intro Φ hΦ
    obtain ⟨c, -, hcJ⟩ := psi_exists_scalar (K := K) (Measure.addHaar : Measure K)
    have hF : IsLocallyConstant fun p => Φ ((psiE K).symm p) :=
      hΦ.1.comp_continuous (psiE K).symm.continuous
    have hFs : HasCompactSupport fun p => Φ ((psiE K).symm p) := hΦ.2.comp_homeomorph (psiE K).symm
    have hG0 := psi_isLocallyConstant_sub hf 0 hF
    have hG0s := psi_hasCompactSupport_sub le_rfl hFs (pssvFun χ₁ χ₂ M hM)
    obtain ⟨N, T, hR⟩ := psi_rhs Measure.addHaar hχ₁ hχ₂ hG0 hG0s
    have hW : ∀ s : ℂ, ∫ p, psiReg χ₁ χ₂ 1 (fun q => Φ ((psiE K).symm (plSwap q)))
        (fun g => pssvFun χ₁ χ₂ M hM (g * psiW)) s p ∂(plProd Measure.addHaar) = 0 := by
      intro s
      have : psiReg χ₁ χ₂ 1 (fun q => Φ ((psiE K).symm (plSwap q)))
          (fun g => pssvFun χ₁ χ₂ M hM (g * psiW)) s = fun _ => 0 := by
        funext p
        unfold psiReg
        by_cases hp : p ∈ plRegion 1
        · simp only [Set.indicator_of_mem hp, pssv_fun_w hp.2, zero_mul, mul_zero]
        · rw [Set.indicator_of_notMem hp]
      rw [this, integral_zero]
    have key : PlGood K (charLFactor K (unif K) χ₁) fun s =>
        ∫ p, Φ ((psiE K).symm p) * psiFn (pssvFun χ₁ χ₂ M hM) s p ∂(plProd Measure.addHaar) := by
      refine pl_good_of_eq (pssv_good_rhs Measure.addHaar hχ₁ hχ₂ h hunr hG0 hG0s
        (pssv_integral_zero Measure.addHaar hθ _)) (psiBound χ₁ χ₂) fun s hs => ?_
      obtain ⟨hs1, hs2, hs3⟩ := psi_norm_le_of_bound χ₁ χ₂ hs
      rw [psi_split Measure.addHaar hχ₁ hχ₂ hs1 hs3 hf hF hFs,
        psi_region_eq Measure.addHaar hχ₁ hχ₂ hs1 hs3 hf hF hFs le_rfl (hR s hs1 hs2).1, hW s,
        add_zero]
    refine pl_good_of_eq (pl_good_const_mul (c : ℂ) key) 0 fun s _ => ?_
    unfold pssgZ
    rw [hcJ]
    rfl
  · intro h0
    have e : pssvFun χ₁ χ₂ M hM (lowerUnip 0) = 0 :=
      congrArg (fun v => psstFun v (lowerUnip 0)) h0
    rw [pssv_fun_lower hθ, psz_ind_of_mem (zero_mem_ordBall _),
      psz_ind_of_mem (zero_mem_ordBall _), mul_one, sub_eq_zero] at e
    have hq : residueCard K = 1 := by exact_mod_cast e.symm
    exact absurd hq (one_lt_residueCard' (K := K)).ne'

/-- **The integrals of the Steinberg subspace and the pole of $L(s, \chi_2)$.** The statement `Langlands.LocalGL2.PSStZetaGood` holds. -/
theorem psStZetaGood_holds : PSStZetaGood K :=
  psStZetaGood_of_goodVector psStGoodVector_holds

/-- **The L-factor of a twisted Steinberg representation** (Bushnell and Henniart, chapter 6, section 26). The statement `Langlands.LocalGL2.PSLFactorSteinberg` holds. -/
theorem psLFactorSteinberg_holds : PSLFactorSteinberg K :=
  psLFactorSteinberg_of_good psStZetaGood_holds

/-- **The inputs for the non-supercuspidal representations of GL(2).** The structure `Langlands.LocalGL2.NonSupercuspidalInputs K` holds. -/
theorem nonSupercuspidalInputs_holds : NonSupercuspidalInputs K :=
  nonSupercuspidalInputs_of_stZetaGood psStZetaGood_holds

/-- **The correspondence off the supercuspidal representations** (Jacquet and Langlands, LNM 114; Bushnell and Henniart, chapters 2 and 33). For a local Artin map $\mathrm{art}_K$, the statement `Langlands.LocalGL2.NonSupercuspidalLLC` holds. -/
theorem nonSupercuspidalLLC_holds (art : Kˣ ≃ₜ* WeilGroup.Ab K) (hart : IsLocalArtinMap K art) :
    NonSupercuspidalLLC K art :=
  nonSupercuspidalLLC_of_inputs art hart nonSupercuspidalInputs_holds

end Main

end Langlands.LocalGL2
