/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.PSLFactorHolds

/-!
# The pole of L(s, χ₂) for the Steinberg subspace

Let $K$ be a nonarchimedean local field with residue field of $q$ elements and let $\chi_1 = \chi_2 |\cdot|$ with $\chi_1$ trivial on $\mathcal{O}_K^\times$. The statement `Langlands.LocalGL2.PSStZetaGood` of `Langlands/Local/PSLFactorSteinbergProof.lean` says that the integral $Z(\Phi, f, s) = \int_{M_2(K)} \Phi(x) f(x) |\det x|^{s - 3/2} \, dx$ is good for $L(s, \chi_1)$ for each $f$ in the Steinberg subspace $W_0$ = `Langlands.normSteinbergSub` and each Schwartz-Bruhat function $\Phi$. This file reduces it to the existence of one nonzero vector with this property, and proves the computation with Tate integrals that such a vector needs.

## Main definitions

* `Langlands.LocalGL2.pssgZ`: the integral $Z(\Phi, f, s)$ for a function $f$ on $GL_2(K)$.
* `Langlands.LocalGL2.pssgGoodSub`: the subspace of the vectors $f$ of the normalized principal series such that $Z(\Phi, f, s)$ is good for $L(s, \chi_1)$ for each $\Phi$.
* `Langlands.LocalGL2.PSStGoodVector`: the good subspace has a nonzero vector.

## Main results

* `Langlands.LocalGL2.pssg_zeta_right`: $Z(\Phi, f(\cdot\, g), s) = c \, q^{-ns} Z(\Phi(\cdot\, g^{-1}), f, s)$ with $n = -\mathrm{ord}(\det g)$.
* `Langlands.LocalGL2.pssg_integrable_mat`: $\Phi \cdot$ `psiMat f s` is integrable for $\mathrm{Re}(s)$ large.
* `Langlands.LocalGL2.pssg_goodSub_stable`: the good subspace is stable under $GL_2(K)$.
* `Langlands.LocalGL2.pssg_le_goodSub`: a nonzero good vector gives $W_0 \le$ `pssgGoodSub`.
* `Langlands.LocalGL2.pssg_good_tate`: for $\int \varphi = 0$, the product $T_N(s, \chi_2) Z(\varphi, \chi_1, s)$ of Tate integrals is good for $L(s, \chi_1)$.
* `Langlands.LocalGL2.psStZetaGood_of_goodVector`: `PSStGoodVector` implies `PSStZetaGood`.

## Proof

The good subspace is a subspace, since the integrals converge for $\mathrm{Re}(s) >$ `Langlands.LocalGL2.psiBound` and good functions form a vector space. It is stable: the right translation by $g$ of $M_2(K)$ scales the Haar measure by a constant, and $|\det(x g)|^{s - 3/2} = |\det g|^{s - 3/2} |\det x|^{s - 3/2}$, so $Z(\Phi, \pi(g) f, s)$ is a constant times $q^{-ns}$ times $Z(\Phi', f, s)$ for the Schwartz-Bruhat function $\Phi' = \Phi(\cdot\, g^{-1})$. By `Langlands.normSteinbergSub_le_of_ne_bot`, a nonzero stable subspace contains $W_0$.

For the Tate computation, let $\beta = \chi_2(\varpi)$ and choose $t$ with $q^{-t} = \beta^{-1}$. Then $\chi_1(\varpi) q^{1 - t} = 1$, so $\chi_1(y) |y|^{t - 1} = 1$ for $y \ne 0$ and $Z(\varphi, \chi_1, t) = \int \varphi = 0$. Write $Z(\varphi, \chi_1, s) (1 - \chi_1(\varpi) X) = Q(X) X^{-M}$ with $X = q^{-s}$. Then $Q(\beta^{-1}) = 0$, so $X - \beta^{-1}$ divides $Q$, and this factor cancels the pole $1 / (1 - \beta X)$ of $T_N(s, \chi_2)$.

## Still open

* `Langlands.LocalGL2.PSStGoodVector`: the existence of a nonzero good vector.
-/

namespace Langlands.LocalGL2

universe u

open LocalGL1 GL2 SmoothRep MeasureTheory Topology Filter ValuativeRel

section Shift

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- A good function times $(q^{-s})^n$ is good, for each $n \in \mathbb{Z}$. -/
theorem pssg_good_zpow_mul {L f : ℂ → ℂ} (n : ℤ) (hf : PlGood K L f) :
    PlGood K L fun s => ((residueCard K : ℂ) ^ (-s)) ^ n * f s := by
  obtain ⟨A, k, s₀, hA⟩ := hf
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, n = (a : ℤ) - (b : ℤ) := ⟨n.toNat, (-n).toNat, by omega⟩
  refine ⟨A * Polynomial.X ^ a, k + b, s₀, fun s hs => ?_⟩
  have hX := pl_cpow_ne_zero (K := K) s
  beta_reduce
  rw [hA s hs, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zpow_sub₀ hX,
    zpow_natCast, zpow_natCast, pow_add]
  field_simp

end Shift

section Right

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The right multiplication $x \mapsto x g$ on $M_2(K)$ as an additive equivalence. -/
def pssgRight (g : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K ≃+ Matrix (Fin 2) (Fin 2) K where
  toFun x := x * g.1
  invFun x := x * (g⁻¹ : GL (Fin 2) K).1
  left_inv x := by
    change x * g.1 * (g⁻¹ : GL (Fin 2) K).1 = x
    rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  right_inv x := by
    change x * (g⁻¹ : GL (Fin 2) K).1 * g.1 = x
    rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  map_add' x y := Matrix.add_mul x y g.1

/-- **The right translation of the Haar measure of $M_2(K)$.** For $g \in GL_2(K)$ there is $c > 0$ with $\int f(x g) \, dx = c \int f(x) \, dx$ for each $f$. -/
theorem pssg_exists_scalar_right (g : GL (Fin 2) K) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : Matrix (Fin 2) (Fin 2) K → ℂ,
      (letI := matrixBorel K 2; ∫ x, f (x * g.1) ∂(matrixHaar K 2)) =
        (c : ℂ) * letI := matrixBorel K 2; ∫ x, f x ∂(matrixHaar K 2) := by
  let := matrixBorel K 2
  have : BorelSpace (Matrix (Fin 2) (Fin 2) K) := ⟨rfl⟩
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → K))
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → K))
  have : (matrixHaar K 2).IsAddHaarMeasure := by
    unfold matrixHaar
    infer_instance
  have hc : Continuous (pssgRight g) := continuous_id.matrix_mul continuous_const
  have hc' : Continuous (pssgRight g).symm := continuous_id.matrix_mul continuous_const
  let e : Matrix (Fin 2) (Fin 2) K ≃ₜ Matrix (Fin 2) (Fin 2) K := ⟨(pssgRight g).toEquiv, hc, hc'⟩
  set ν := Measure.map (pssgRight g) (matrixHaar K 2)
  have : ν.IsAddHaarMeasure := (pssgRight g).isAddHaarMeasure_map _ hc hc'
  have hν := Measure.isAddLeftInvariant_eq_smul ν (matrixHaar K 2)
  refine ⟨(ν.addHaarScalarFactor (matrixHaar K 2) : ℝ),
    NNReal.coe_pos.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _), fun f => ?_⟩
  have h1 : ∫ x, f (x * g.1) ∂(matrixHaar K 2) = ∫ x, f x ∂ν := by
    rw [show ν = Measure.map e (matrixHaar K 2) from rfl, e.measurableEmbedding.integral_map]
    rfl
  have h2 := congrArg (fun m : Measure (Matrix (Fin 2) (Fin 2) K) => ∫ x, f x ∂m) hν
  rw [h1, h2]
  change ∫ x, f x ∂(ν.addHaarScalarFactor (matrixHaar K 2) • matrixHaar K 2) = _
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

/-- **The value at $x g$.** With $w = s + 1/2 - 2$, the value of `psiMat f s` at $x g$ is $|\det g|^w$ times the value of `psiMat` for the function $y \mapsto f(y g)$ at $x$. -/
theorem pssg_psiMat_mul (f : GL (Fin 2) K → ℂ) (s : ℂ) (g : GL (Fin 2) K)
    (x : Matrix (Fin 2) (Fin 2) K) :
    psiMat f s (x * g.1) = (normAbs K g.1.det : ℂ) ^ (s + (((2 : ℕ) : ℂ) - 1) / 2 - ((2 : ℕ) : ℂ)) *
      psiMat (fun y => f (y * g)) s x := by
  have hg : IsUnit g.1.det := Matrix.isUnits_det_units g
  by_cases hx : IsUnit x.det
  · have hxg : IsUnit (x * g.1).det := by
      rw [Matrix.det_mul]
      exact hx.mul hg
    have he : Matrix.nonsingInvUnit (x * g.1) hxg = Matrix.nonsingInvUnit x hx * g := Units.ext rfl
    rw [psiMat, psiMat, dite_eq_left hx, dite_eq_left hxg, he, Matrix.det_mul, normAbs_mul,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (normAbs_nonneg _) (normAbs_nonneg _)]
    ring
  · have hxg : ¬IsUnit (x * g.1).det := by
      rw [Matrix.det_mul]
      exact fun h => hx (isUnit_of_mul_isUnit_left h)
    rw [psiMat, psiMat, dite_eq_right hx, dite_eq_right hxg, mul_zero]

/-- The zeta integral $\int_{M_2(K)} \Phi(x) f(x) |\det x|^{s - 3/2} \, dx$ of $\Phi$ and a function $f$ on $GL_2(K)$. -/
noncomputable def pssgZ (Φ : Matrix (Fin 2) (Fin 2) K → ℂ) (f : GL (Fin 2) K → ℂ) (s : ℂ) : ℂ :=
  letI := matrixBorel K 2
  ∫ x, Φ x * psiMat f s x ∂(matrixHaar K 2)

/-- **The right translation of the zeta integral.** For $g \in GL_2(K)$ with $n = \mathrm{ord}(\det g)$ there is $c$ with $Z(\Phi, f(\cdot\, g), s) = c (q^{-s})^{-n} Z(\Phi(\cdot\, g^{-1}), f, s)$ for each $s$. -/
theorem pssg_zeta_right (Φ : Matrix (Fin 2) (Fin 2) K → ℂ) (f : GL (Fin 2) K → ℂ)
    (g : GL (Fin 2) K) :
    ∃ c : ℂ, ∀ s : ℂ, pssgZ Φ (fun y => f (y * g)) s =
      c * (((residueCard K : ℂ) ^ (-s)) ^ (-ord K g.1.det) *
        pssgZ (fun x => Φ (x * (g⁻¹ : GL (Fin 2) K).1)) f s) := by
  obtain ⟨c, -, hc⟩ := pssg_exists_scalar_right g
  have hd : g.1.det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
  have hq : (residueCard K : ℂ) ≠ 0 := by exact_mod_cast residueCard_pos'.ne'
  set a : ℂ := (((2 : ℕ) : ℂ) - 1) / 2 - ((2 : ℕ) : ℂ) with ha
  refine ⟨(c : ℂ) * ((residueCard K : ℂ) ^ (-a)) ^ (-ord K g.1.det), fun s => ?_⟩
  have hD : (normAbs K g.1.det : ℂ) ^ (s + (((2 : ℕ) : ℂ) - 1) / 2 - ((2 : ℕ) : ℂ)) =
      ((residueCard K : ℂ) ^ (-s)) ^ ord K g.1.det * ((residueCard K : ℂ) ^ (-a)) ^ ord K g.1.det := by
    rw [normAbs_cpow hd, show -(s + (((2 : ℕ) : ℂ) - 1) / 2 - ((2 : ℕ) : ℂ)) = -s + -a by
      rw [ha]; ring, Complex.cpow_add _ _ hq, mul_zpow]
  have hD0 : (normAbs K g.1.det : ℂ) ^ (s + (((2 : ℕ) : ℂ) - 1) / 2 - ((2 : ℕ) : ℂ)) ≠ 0 := by
    rw [hD]
    exact mul_ne_zero (zpow_ne_zero _ (pl_cpow_ne_zero s))
      (zpow_ne_zero _ (Complex.cpow_ne_zero_iff.2 (Or.inl hq)))
  have hpt : ∀ x : Matrix (Fin 2) (Fin 2) K, Φ x * psiMat (fun y => f (y * g)) s x =
      ((normAbs K g.1.det : ℂ) ^ (s + (((2 : ℕ) : ℂ) - 1) / 2 - ((2 : ℕ) : ℂ)))⁻¹ *
        (fun y => Φ (y * (g⁻¹ : GL (Fin 2) K).1) * psiMat f s y) (x * g.1) := by
    intro x
    beta_reduce
    rw [pssg_psiMat_mul, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.mul_one, mul_left_comm, inv_mul_cancel_left₀ hD0]
  have h3 := hc (fun y => Φ (y * (g⁻¹ : GL (Fin 2) K).1) * psiMat f s y)
  unfold pssgZ
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul, h3, hD, zpow_neg, zpow_neg,
    mul_inv]
  ring

end Right

section Sub

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Integrability on $K^4$.** For $\mathrm{Re}(s) >$ `psiBound χ₁ χ₂`, a function $f$ of the principal series and a locally constant $F$ with compact support on $K^4$, the function $F \cdot$ `psiFn f s` is integrable. -/
theorem pssg_integrable_four [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [μ.IsAddHaarMeasure] {χ₁ χ₂ : Kˣ →* ℂˣ} (hχ₁ : IsSmoothChar K χ₁) (hχ₂ : IsSmoothChar K χ₂)
    {s : ℂ} (hs : psiBound χ₁ χ₂ < s.re) {f : GL (Fin 2) K → ℂ}
    (hf : f ∈ principalSeriesSpace K χ₁ χ₂) {F : K × K × K × K → ℂ} (hF : IsLocallyConstant F)
    (hFs : HasCompactSupport F) : Integrable (fun p => F p * psiFn f s p) (plProd μ) := by
  obtain ⟨hs₁, -, hs₂⟩ := psi_norm_le_of_bound χ₁ χ₂ hs
  have hFσ : IsLocallyConstant fun p => F (plSwap p) := hF.comp_continuous pl_continuous_swap
  have hFσs := pl_hasCompactSupport_swap hFs
  have hI0 := psi_integrable_reg μ hχ₁ hχ₂ hs₁ hs₂ hf hF hFs le_rfl
  have hI1 := psi_integrable_reg μ hχ₁ hχ₂ hs₁ hs₂ (psi_mem_w hf) hFσ hFσs zero_le_one
  have hI1' := (pl_measurePreserving_swap μ).integrable_comp_of_integrable hI1
  refine (hI0.add hI1').congr (Eventually.of_forall fun p => ?_)
  have e := psi_split_pt (fun p => F p * psiFn f s p) (psi_fn_zero_zero F f s) p
  rw [psi_reg_eq hf 0 F s p, psi_swap_reg_eq hf F s p] at e
  exact e.symm

/-- **Integrability on $M_2(K)$.** For $\mathrm{Re}(s) >$ `psiBound χ₁ χ₂`, a function $f$ of the principal series and a Schwartz-Bruhat function $\Phi$, the function $\Phi \cdot$ `psiMat f s` is integrable for the Haar measure of $M_2(K)$. -/
theorem pssg_integrable_mat {χ₁ χ₂ : Kˣ →* ℂˣ} (hχ₁ : IsSmoothChar K χ₁)
    (hχ₂ : IsSmoothChar K χ₂) {s : ℂ} (hs : psiBound χ₁ χ₂ < s.re) {f : GL (Fin 2) K → ℂ}
    (hf : f ∈ principalSeriesSpace K χ₁ χ₂) {Φ : Matrix (Fin 2) (Fin 2) K → ℂ}
    (hΦ : IsSchwartzBruhat K Φ) :
    letI := matrixBorel K 2
    Integrable (fun x => Φ x * psiMat f s x) (matrixHaar K 2) := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let := matrixBorel K 2
  have : BorelSpace (Matrix (Fin 2) (Fin 2) K) := ⟨rfl⟩
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → K))
  have : (matrixHaar K 2).IsAddHaarMeasure := by
    unfold matrixHaar
    infer_instance
  set μ : Measure K := Measure.addHaar
  set e := (psiE K).toMeasurableEquiv
  set ν := Measure.map e (matrixHaar K 2)
  have : ν.IsAddHaarMeasure := (psiEAdd K).isAddHaarMeasure_map (matrixHaar K 2)
    (psiE K).continuous (psiE K).symm.continuous
  have hν := Measure.isAddLeftInvariant_eq_smul ν (plProd μ)
  have hm : matrixHaar K 2 = Measure.map e.symm ν := by
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  rw [hm, integrable_map_equiv, hν]
  refine Integrable.smul_measure_nnreal ?_
  exact (pssg_integrable_four μ hχ₁ hχ₂ hs hf (hΦ.1.comp_continuous (psiE K).symm.continuous)
    (hΦ.2.comp_homeomorph (psiE K).symm)).congr (Eventually.of_forall fun p => rfl)

/-- The function `psiMat` of a sum is the sum of the functions `psiMat`. -/
theorem pssg_psiMat_add (f g : GL (Fin 2) K → ℂ) (s : ℂ) (x : Matrix (Fin 2) (Fin 2) K) :
    psiMat (fun y => f y + g y) s x = psiMat f s x + psiMat g s x := by
  unfold psiMat
  split_ifs <;> ring

/-- The function `psiMat` of a multiple is the multiple of the function `psiMat`. -/
theorem pssg_psiMat_smul (c : ℂ) (f : GL (Fin 2) K → ℂ) (s : ℂ) (x : Matrix (Fin 2) (Fin 2) K) :
    psiMat (fun y => c * f y) s x = c * psiMat f s x := by
  unfold psiMat
  split_ifs <;> ring

/-- The function `psiMat` of the zero function is zero. -/
theorem pssg_psiMat_zero (s : ℂ) (x : Matrix (Fin 2) (Fin 2) K) :
    psiMat (fun _ : GL (Fin 2) K => (0 : ℂ)) s x = 0 := by
  unfold psiMat
  split_ifs <;> ring

variable (χ₁ χ₂ : Kˣ →* ℂˣ) (hχ₁ : IsSmoothChar K χ₁) (hχ₂ : IsSmoothChar K χ₂)

/-- The subspace of the vectors $f$ of the normalized principal series such that $Z(\Phi, f, s)$ is good for $L(s, \chi_1)$ for each Schwartz-Bruhat function $\Phi$. -/
noncomputable def pssgGoodSub : Submodule ℂ (normPrincipalSeries χ₁ χ₂ hχ₁ hχ₂).V where
  carrier := {f | ∀ Φ : Matrix (Fin 2) (Fin 2) K → ℂ, IsSchwartzBruhat K Φ →
    PlGood K (charLFactor K (unif K) χ₁) (pssgZ Φ (psstFun f))}
  zero_mem' := by
    intro Φ _
    refine pl_good_of_eq (pl_good_zero (K := K) _) 0 fun s _ => ?_
    unfold pssgZ
    rw [show psstFun (0 : (normPrincipalSeries χ₁ χ₂ hχ₁ hχ₂).V) = fun _ => 0 from rfl]
    simp [pssg_psiMat_zero]
  add_mem' := by
    intro f g hf hg Φ hΦ
    refine pl_good_of_eq (pl_good_add (hf Φ hΦ) (hg Φ hΦ)) (psiBound χ₁ χ₂) fun s hs => ?_
    have e : psstFun (f + g) = fun y => psstFun f y + psstFun g y := rfl
    unfold pssgZ
    rw [e]
    simp only [pssg_psiMat_add, mul_add]
    exact integral_add (pssg_integrable_mat hχ₁ hχ₂ hs (psst_fun_mem f) hΦ)
      (pssg_integrable_mat hχ₁ hχ₂ hs (psst_fun_mem g) hΦ)
  smul_mem' := by
    intro c f hf Φ hΦ
    refine pl_good_of_eq (pl_good_const_mul c (hf Φ hΦ)) 0 fun s _ => ?_
    have e : psstFun (c • f) = fun y => c * psstFun f y := rfl
    unfold pssgZ
    rw [e]
    simp only [pssg_psiMat_smul, mul_left_comm _ c]
    exact integral_const_mul c _

/-- **The good subspace is stable.** The subspace `pssgGoodSub` is stable under $GL_2(K)$. -/
theorem pssg_goodSub_stable :
    IsStableSubspace (normPrincipalSeries χ₁ χ₂ hχ₁ hχ₂).ρ (pssgGoodSub χ₁ χ₂ hχ₁ hχ₂) := by
  intro g f hf Φ hΦ
  have hΦ' : IsSchwartzBruhat K fun x => Φ (x * (g⁻¹ : GL (Fin 2) K).1) :=
    ⟨hΦ.1.comp_continuous (continuous_id.matrix_mul continuous_const),
      hΦ.2.comp_homeomorph ⟨(pssgRight g⁻¹).toEquiv, continuous_id.matrix_mul continuous_const,
        continuous_id.matrix_mul continuous_const⟩⟩
  obtain ⟨c, hc⟩ := pssg_zeta_right Φ (psstFun f) g
  refine pl_good_of_eq (pl_good_const_mul c (pssg_good_zpow_mul (-ord K g.1.det) (hf _ hΦ'))) 0 fun s _ => ?_
  exact hc s

/-- If the good subspace has a nonzero vector, then it contains $W_0$. -/
theorem pssg_le_goodSub (h : χ₁ = χ₂ * absChar K) {f : (normPrincipalSeries χ₁ χ₂ hχ₁ hχ₂).V}
    (hf : f ∈ pssgGoodSub χ₁ χ₂ hχ₁ hχ₂) (hne : f ≠ 0) :
    normSteinbergSub χ₁ χ₂ hχ₁ hχ₂ ≤ pssgGoodSub χ₁ χ₂ hχ₁ hχ₂ :=
  normSteinbergSub_le_of_ne_bot h (pssg_goodSub_stable χ₁ χ₂ hχ₁ hχ₂)
    fun hb => hne ((Submodule.eq_bot_iff _).1 hb f hf)

end Sub

section Tate

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]

/-- The formula $T_N = (\chi(\varpi) q^{-s})^N T_0$ for $\varphi = 1$ and each $N \in \mathbb{Z}$. -/
theorem pssg_ballZeta_zpow (χ : Kˣ →* ℂˣ) (s : ℂ) (N : ℤ) :
    ballZeta χ μ (fun _ => 1) s N =
      ((χ (unif K) : ℂ) * (residueCard K : ℂ) ^ (-s)) ^ N * ballZeta χ μ (fun _ => 1) s 0 := by
  have hβ : (χ (unif K) : ℂ) * (residueCard K : ℂ) ^ (-s) ≠ 0 :=
    mul_ne_zero (Units.ne_zero _) (pl_cpow_ne_zero s)
  induction N using Int.induction_on with
  | zero => simp
  | succ n ih => rw [ballZeta_one_succ, ih, zpow_add_one₀ hβ]; ring
  | pred n ih =>
    have h := ballZeta_one_succ χ μ s (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by ring, ih] at h
    rw [zpow_sub_one₀ hβ]
    calc ballZeta χ μ (fun _ => 1) s (-(n : ℤ) - 1)
        = ((χ (unif K) : ℂ) * (residueCard K : ℂ) ^ (-s))⁻¹ *
          (((χ (unif K) : ℂ) * (residueCard K : ℂ) ^ (-s)) *
            ballZeta χ μ (fun _ => 1) s (-(n : ℤ) - 1)) := (inv_mul_cancel_left₀ hβ _).symm
      _ = _ := by rw [← h]; ring

omit [μ.IsAddHaarMeasure] [MeasurableSpace K] [BorelSpace K] in
/-- For $\chi$ trivial on $\mathcal{O}_K^\times$ and $\chi(\varpi) q^{1 - s} = 1$, the function $\chi(y) |y|^{s - 1}$ is $1$ for $y \ne 0$. -/
theorem pssg_zetaFn_eq_one {χ : Kˣ →* ℂˣ} (hunr : ∀ x : Kˣ, normAbs K x = 1 → χ x = 1) {s : ℂ}
    (hs : zetaRatio χ s = 1) {y : K} (hy : y ≠ 0) : zetaFn χ s y = 1 := by
  have hu := mem_ordShell_zero_div hy
  rw [zetaFn_eq_zetaRatio χ hy, hs, one_zpow, one_mul, extChar_of_ne_zero χ hu.1,
    hunr _ (by rw [Units.val_mk0]; exact (normAbs_eq_one_iff hu.1).2 hu.2), Units.val_one]

/-- If $\chi(y) |y|^{s - 1} = 1$ for $y \ne 0$, then $Z(\varphi, \chi, s) = \int \varphi$. -/
theorem pssg_zeta_eq_integral {χ : Kˣ →* ℂˣ} {s : ℂ} (h : ∀ y : K, y ≠ 0 → zetaFn χ s y = 1)
    (φ : K → ℂ) : zeta χ μ φ s = ∫ y, φ y ∂μ := by
  have := neBot_nhdsNE_zero (K := K)
  unfold zeta
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne μ (0 : K)] with y hy
  rw [h y hy, mul_one]

omit [MeasurableSpace K] [BorelSpace K] in
/-- For $\beta \ne 0$ there is $s$ with $q^{-s} = \beta^{-1}$. -/
theorem pssg_exists_cpow_eq {β : ℂ} (hβ : β ≠ 0) :
    ∃ s : ℂ, (residueCard K : ℂ) ^ (-s) = β⁻¹ := by
  have hq : (1 : ℝ) < residueCard K := by exact_mod_cast one_lt_residueCard
  have hq0 : (residueCard K : ℂ) ≠ 0 := by exact_mod_cast residueCard_pos'.ne'
  have hl : Complex.log (residueCard K : ℂ) ≠ 0 := by
    rw [show (residueCard K : ℂ) = ((residueCard K : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by linarith)]
    exact Complex.ofReal_ne_zero.2 (Real.log_pos hq).ne'
  refine ⟨-Complex.log β⁻¹ / Complex.log (residueCard K : ℂ), ?_⟩
  rw [Complex.cpow_def_of_ne_zero hq0, neg_div, neg_neg, mul_div_cancel₀ _ hl,
    Complex.exp_log (inv_ne_zero hβ)]

/-- The polynomial identity $Z(\varphi, \chi, s) (1 - \chi(\varpi) X) = Q(X) X^{-M}$ with $X = q^{-s}$, for $\chi$ trivial on $\mathcal{O}_K^\times$ and each $s$ with $|\chi(\varpi) q^{1 - s}| \le 1$. -/
theorem pssg_exists_zeta_mul {χ : Kˣ →* ℂˣ} (hχ : IsSmoothChar K χ)
    (hunr : ∀ x : Kˣ, normAbs K x = 1 → χ x = 1) {φ : K → ℂ}
    (hφ : IsLocallyConstant φ) (hφs : HasCompactSupport φ) :
    ∃ (Q : Polynomial ℂ) (M : ℕ), ∀ s : ℂ, ‖zetaRatio χ s‖ ≤ 1 →
      zeta χ μ φ s * (1 - (χ (unif K) : ℂ) * (residueCard K : ℂ) ^ (-s)) =
        Q.eval ((residueCard K : ℂ) ^ (-s)) / ((residueCard K : ℂ) ^ (-s)) ^ M := by
  obtain ⟨A, M, N, hA⟩ := exists_zeta_eq χ μ hχ hφ hφs
  refine ⟨A * (1 - Polynomial.C (χ (unif K) : ℂ) * Polynomial.X) +
      Polynomial.C (φ 0 * (μ.real (ordShell K 0) : ℂ) * (χ (unif K) : ℂ) ^ N) *
        Polynomial.X ^ (N + M), M, fun s hs' => ?_⟩
  have h0 := ballZeta_one_zero χ μ hχ hs'
  rw [shellCoeff_one_of_unramified χ μ hunr] at h0
  rw [hA s hs']
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow]
  have hXs := pl_cpow_ne_zero (K := K) s
  rw [← h0]
  generalize (residueCard K : ℂ) ^ (-s) = X at hXs ⊢
  generalize (χ (unif K) : ℂ) = c
  field_simp
  ring

omit [MeasurableSpace K] [BorelSpace K] in
/-- If $\chi_1 = \chi_2 |\cdot|$ and $\chi_1$ is trivial on $\mathcal{O}_K^\times$, then $\chi_2$ is trivial on $\mathcal{O}_K^\times$. -/
theorem pssg_unr_two {χ₁ χ₂ : Kˣ →* ℂˣ} (h : χ₁ = χ₂ * absChar K)
    (hunr : ∀ x : Kˣ, normAbs K x = 1 → χ₁ x = 1) (x : Kˣ) (hx : normAbs K x = 1) : χ₂ x = 1 := by
  have e : χ₁ x = χ₂ x * absChar K x := by rw [h]; rfl
  have ha : absChar K x = 1 := Units.ext (by rw [absChar_apply, hx]; simp)
  rw [hunr x hx, ha, mul_one] at e
  exact e.symm

omit [MeasurableSpace K] [BorelSpace K] in
/-- If $\chi_1 = \chi_2 |\cdot|$, then $\chi_1(\varpi) = \chi_2(\varpi) q^{-1}$. -/
theorem pssg_unif_eq {χ₁ χ₂ : Kˣ →* ℂˣ} (h : χ₁ = χ₂ * absChar K) :
    (χ₁ (unif K) : ℂ) = (χ₂ (unif K) : ℂ) * ((residueCard K : ℂ))⁻¹ := by
  have e : χ₁ (unif K) = χ₂ (unif K) * absChar K (unif K) := by rw [h]; rfl
  rw [e, Units.val_mul, absChar_apply, pcNormAbs_unif]

/-- **The cancellation of the pole of $L(s, \chi_2)$.** Let $\chi_1 = \chi_2 |\cdot|$ with $\chi_1$ trivial on $\mathcal{O}_K^\times$, and let $\varphi$ be locally constant with compact support and $\int \varphi = 0$. Then $T_N(s, \chi_2) Z(\varphi, \chi_1, s)$ is good for $L(s, \chi_1)$, where $T_N(s, \chi_2)$ is the zeta integral of the ball $\mathrm{ord} \ge N$. -/
theorem pssg_good_tate {χ₁ χ₂ : Kˣ →* ℂˣ} (hχ₁ : IsSmoothChar K χ₁) (hχ₂ : IsSmoothChar K χ₂)
    (h : χ₁ = χ₂ * absChar K) (hunr : ∀ x : Kˣ, normAbs K x = 1 → χ₁ x = 1) {φ : K → ℂ}
    (hφ : IsLocallyConstant φ) (hφs : HasCompactSupport φ) (h0 : ∫ y, φ y ∂μ = 0) (N : ℤ) :
    PlGood K (charLFactor K (unif K) χ₁)
      fun s => ballZeta χ₂ μ (fun _ => 1) s N * zeta χ₁ μ φ s := by
  have hunr2 := pssg_unr_two h hunr
  have hα := pssg_unif_eq h
  set β : ℂ := (χ₂ (unif K) : ℂ) with hβ_def
  have hβ : β ≠ 0 := Units.ne_zero _
  have hq0 : (residueCard K : ℂ) ≠ 0 := by exact_mod_cast residueCard_pos'.ne'
  obtain ⟨t, ht⟩ := pssg_exists_cpow_eq (K := K) hβ
  have hrt : zetaRatio χ₁ t = 1 := by
    rw [zetaRatio, hα, ht]
    field_simp
  obtain ⟨Q, M, hQ⟩ := pssg_exists_zeta_mul μ hχ₁ hunr hφ hφs
  have hroot : Q.IsRoot β⁻¹ := by
    have e := hQ t (by rw [hrt, norm_one])
    rw [pssg_zeta_eq_integral μ (fun y hy => pssg_zetaFn_eq_one hunr hrt hy), h0, zero_mul,
      ht] at e
    exact (div_eq_zero_iff.1 e.symm).resolve_right (pow_ne_zero _ (inv_ne_zero hβ))
  set Q' := Q /ₘ (Polynomial.X - Polynomial.C β⁻¹)
  have hQQ := (Polynomial.mul_divByMonic_eq_iff_isRoot).2 hroot
  have hbase : PlGood K (charLFactor K (unif K) χ₁) fun s =>
      Q'.eval ((residueCard K : ℂ) ^ (-s)) / ((residueCard K : ℂ) ^ (-s)) ^ M *
        charLFactor K (unif K) χ₁ s := ⟨Q', M, 0, fun s _ => rfl⟩
  refine pl_good_of_eq (pssg_good_zpow_mul N (pl_good_const_mul
    (-(β ^ N * (μ.real (ordShell K 0) : ℂ) * β⁻¹)) hbase)) (max (zetaBound χ₁) (zetaBound χ₂))
    fun s hs => ?_
  have hs1 := norm_zetaRatio_le χ₁ (lt_of_le_of_lt (le_max_left _ _) hs)
  have hs2 := norm_zetaRatio_le χ₂ (lt_of_le_of_lt (le_max_right _ _) hs)
  have e2 := ballZeta_one_zero χ₂ μ hχ₂ hs2
  rw [shellCoeff_one_of_unramified χ₂ μ hunr2] at e2
  have e3 := hQ s hs1
  have h1 := one_sub_ne_zero χ₁ hs1
  have h2 := one_sub_ne_zero χ₂ hs2
  have hX := pl_cpow_ne_zero (K := K) s
  have hT : ballZeta χ₂ μ (fun _ => 1) s 0 =
      (μ.real (ordShell K 0) : ℂ) / (1 - β * (residueCard K : ℂ) ^ (-s)) := by
    rw [← e2, mul_div_cancel_right₀ _ h2]
  have hZ : zeta χ₁ μ φ s = Q.eval ((residueCard K : ℂ) ^ (-s)) /
      ((residueCard K : ℂ) ^ (-s)) ^ M / (1 - (χ₁ (unif K) : ℂ) * (residueCard K : ℂ) ^ (-s)) := by
    rw [← e3, mul_div_cancel_right₀ _ h1]
  have hE : Q.eval ((residueCard K : ℂ) ^ (-s)) =
      ((residueCard K : ℂ) ^ (-s) - β⁻¹) * Q'.eval ((residueCard K : ℂ) ^ (-s)) := by
    conv_lhs => rw [← hQQ]
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [pssg_ballZeta_zpow μ χ₂ s N, mul_zpow, hT, hZ, hE, charLFactor, ite_eq_left hunr]
  simp only [← hβ_def] at h2 ⊢
  generalize (residueCard K : ℂ) ^ (-s) = X at hX h1 h2 ⊢
  generalize (χ₁ (unif K) : ℂ) = α at h1 ⊢
  field_simp
  ring

end Tate

section Reduction

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **A good vector** (Bushnell and Henniart, chapter 6, section 26; Jacquet and Langlands, section 3). Let $\chi_1 = \chi_2 |\cdot|$ with $\chi_1$ unramified. Then the normalized principal series of $(\chi_1, \chi_2)$ has a nonzero vector $f$ such that $Z(\Phi, f, s)$ is good for $L(s, \chi_1)$ for each Schwartz-Bruhat function $\Phi$. -/
def PSStGoodVector : Prop :=
  ∀ (χ₁ χ₂ : Kˣ →* ℂˣ) (hχ₁ : IsSmoothChar K χ₁) (hχ₂ : IsSmoothChar K χ₂),
    χ₁ = χ₂ * absChar K → (∀ x : Kˣ, normAbs K x = 1 → χ₁ x = 1) →
      ∃ f ∈ pssgGoodSub χ₁ χ₂ hχ₁ hχ₂, f ≠ 0

variable {K}

/-- **The reduction.** `PSStGoodVector` implies `PSStZetaGood`. -/
theorem psStZetaGood_of_goodVector (hV : PSStGoodVector K) : PSStZetaGood K := by
  intro χ₁ χ₂ hχ₁ hχ₂ h hunr f hf Φ hΦ
  obtain ⟨f₀, hf₀, hne⟩ := hV χ₁ χ₂ hχ₁ hχ₂ h hunr
  exact pssg_le_goodSub χ₁ χ₂ hχ₁ hχ₂ h hf₀ hne hf Φ hΦ

end Reduction

end Langlands.LocalGL2
