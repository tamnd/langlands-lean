/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.PSLFactorInduced
import Langlands.Local.PSContragredient

/-!
# The integrals of the principal series are zeta integrals

Let $K$ be a nonarchimedean local field and let $\chi_1, \chi_2$ be smooth characters of $K^\times$. This file proves `Langlands.LocalGL2.PSZetaRealize K` of `Langlands/Local/PSLFactorInduced.lean`: for a Schwartz-Bruhat function $\Phi$ on $M_2(K)$ and a function $v$ in the principal series of $(\chi_1, \chi_2)$, there is a smooth linear form $\lambda$ with $Z(\Phi, s, \lambda(\pi(\cdot) v)) = \int \Phi(x) v(x) |\det x|^{s - 3/2} \, dx$ for $\mathrm{Re}(s)$ large.

## Main definitions

* `Langlands.LocalGL2.przLeft`: the left multiplication $x \mapsto g x$ on $M_2(K)$ as an additive isomorphism.
* `Langlands.LocalGL2.przStab`: the subgroup of the elements $g$ of $GL_2(K)$ with $\Phi(g x) = \Phi(x)$ for each $x$.
* `Langlands.LocalGL2.przMean`: the linear form $\lambda(w) = \int_U w(u) \, du$ on the principal series, for a compact subgroup $U$ with the Haar measure of mass $1$.

## Main results

* `Langlands.LocalGL2.prz_map_left`: the left multiplication by an element of $GL_2(\mathcal{O}_K)$ preserves the Haar measure of $M_2(K)$.
* `Langlands.LocalGL2.prz_measurePreserving_act`: the map $(x, u) \mapsto u x$ from $M_2(K) \times U$ to $M_2(K)$ preserves the measures.
* `Langlands.LocalGL2.prz_integrable`: for $\mathrm{Re}(s)$ large, the function $x \mapsto \Phi(x) v(x) |\det x|^{s - 3/2}$ is integrable on $M_2(K)$.
* `Langlands.LocalGL2.prz_exists_subgroup`: there is a compact open subgroup $U$ of $GL_2(\mathcal{O}_K)$ with $\Phi(u x) = \Phi(x)$ for $u \in U$.
* `Langlands.LocalGL2.prz_mean_mem`: the linear form `przMean` is smooth.
* `Langlands.LocalGL2.prz_gjZeta_eq`: the zeta integral for `przMean` is the integral of $\Phi$ against the function of the principal series.
* `Langlands.LocalGL2.psZetaRealize_holds`: the statement `Langlands.LocalGL2.PSZetaRealize K` holds.

## Proof

The stabilizer of $\Phi$ under left multiplication is a subgroup. It is open, because $\Phi$ is locally constant with compact support, so it contains a compact open subgroup $U$ of $GL_2(\mathcal{O}_K)$. Let $\lambda(w) = \int_U w(u) \, du$. Then $\lambda$ is fixed by $U$, so it is smooth. The integrand of the zeta integral at $x$ is $\int_U H(u x) \, du$ with $H(y) = \Phi(y) v(y) |\det y|^{s - 3/2}$, because $\Phi(u x) = \Phi(x)$ and $|\det u| = 1$. The left multiplication by $u \in GL_2(\mathcal{O}_K)$ preserves the Haar measure of $M_2(K)$, because it maps the compact open set of the matrices with entries in $\varpi \mathcal{O}_K$ onto itself. Thus the map $(x, u) \mapsto u x$ preserves the measures, $(x, u) \mapsto H(u x)$ is integrable on $M_2(K) \times U$, and Fubini's theorem gives $\int_{M_2(K)} \int_U H(u x) \, du \, dx = \int_U \int_{M_2(K)} H(x) \, dx \, du = \int H$.

## References

* R. Godement, H. Jacquet, Zeta functions of simple algebras, LNM 260, Springer, 1972, section 3.
* C. J. Bushnell, G. Henniart, The local Langlands conjecture for GL(2), Grundlehren 335, Springer, 2006, chapter 6, section 26.
-/

namespace Langlands

universe u

namespace LocalGL2

open LocalGL1 GL2 MeasureTheory Topology Filter ValuativeRel
open scoped NNReal ENNReal

section LeftMul

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The left multiplication $x \mapsto g x$ on $M_2(K)$ as an additive isomorphism. -/
noncomputable def przLeft (g : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K ≃+ Matrix (Fin 2) (Fin 2) K where
  toFun x := g.1 * x
  invFun x := (g⁻¹).1 * x
  left_inv x := by
    change (g⁻¹).1 * (g.1 * x) = x
    rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  right_inv x := by
    change g.1 * ((g⁻¹).1 * x) = x
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  map_add' x y := Matrix.mul_add _ _ _

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- If $M$ is integral and each entry of $x$ has valuation less than $1$, then each entry of $M x$ has valuation less than $1$. -/
theorem prz_mul_lt {M x : Matrix (Fin 2) (Fin 2) K} (hM : IsIntegralMatrix M)
    (hx : ∀ i j, valuation K (x i j) < 1) : ∀ i j, valuation K ((M * x) i j) < 1 := by
  intro i j
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' (hM i k)).trans_lt (hx k j)

/-- **The left multiplication preserves the Haar measure.** For $g \in GL_2(\mathcal{O}_K)$, the image of the Haar measure of $M_2(K)$ under $x \mapsto g x$ is the Haar measure. -/
theorem prz_map_left {g : GL (Fin 2) K} (hg : g ∈ maxCompact K) :
    (letI := matrixBorel K 2; Measure.map (fun x => g.1 * x) (matrixHaar K 2)) = matrixHaar K 2 := by
  let := matrixBorel K 2
  have : BorelSpace (Matrix (Fin 2) (Fin 2) K) := ⟨rfl⟩
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → K))
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → K))
  have : (matrixHaar K 2).IsAddHaarMeasure := by unfold matrixHaar; infer_instance
  have hc : Continuous fun x : Matrix (Fin 2) (Fin 2) K => g.1 * x :=
    continuous_const.matrix_mul continuous_id
  have hc' : Continuous fun x : Matrix (Fin 2) (Fin 2) K => (g⁻¹).1 * x :=
    continuous_const.matrix_mul continuous_id
  have : (Measure.map (fun x => g.1 * x) (matrixHaar K 2)).IsAddHaarMeasure :=
    (przLeft g).isAddHaarMeasure_map _ hc hc'
  set ν := Measure.map (fun x => g.1 * x) (matrixHaar K 2) with hνdef
  have hν := Measure.isAddLeftInvariant_eq_smul ν (matrixHaar K 2)
  set S : Set (Matrix (Fin 2) (Fin 2) K) := {x | ∀ i j, valuation K (x i j) < 1} with hSdef
  have hSo : IsOpen S := by
    have : S = ⋂ i, ⋂ j, (fun x : Matrix (Fin 2) (Fin 2) K => x i j) ⁻¹'
        {y : K | valuation K (y - 0) < 1} := by
      ext x
      simp [S]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (isOpen_valuation_sub_lt 0 1).preimage ((continuous_apply j).comp (continuous_apply i))
  let A : Set (Matrix (Fin 2) (Fin 2) K) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => {x : K | valuation K x ≤ 1}
  have hA : IsCompact A := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    IsNonarchimedeanLocalField.isCompact_closedBall K 1
  have hSA : S ⊆ A := fun x hx i _ j _ => (hx i j).le
  have hS0 : matrixHaar K 2 S ≠ 0 := hSo.measure_ne_zero _ ⟨0, fun i j => by simp⟩
  have hST : matrixHaar K 2 S ≠ ⊤ := ((measure_mono hSA).trans_lt hA.measure_lt_top).ne
  have hpre : (fun x : Matrix (Fin 2) (Fin 2) K => g.1 * x) ⁻¹' S = S := by
    ext x
    constructor
    · intro hx
      have h := prz_mul_lt hg.2 hx
      rwa [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mul] at h
    · exact fun hx => prz_mul_lt hg.1 hx
  have h1 : ν S = matrixHaar K 2 S := by
    rw [hνdef, Measure.map_apply hc.measurable hSo.measurableSet, hpre]
  have h2 := congrArg (fun m : Measure (Matrix (Fin 2) (Fin 2) K) => m S) hν
  simp only [Measure.smul_apply, h1, ENNReal.smul_def, smul_eq_mul] at h2
  have hc1 : (ν.addHaarScalarFactor (matrixHaar K 2) : ℝ≥0∞) = 1 := by
    have h3 : (ν.addHaarScalarFactor (matrixHaar K 2) : ℝ≥0∞) * matrixHaar K 2 S =
        1 * matrixHaar K 2 S := by rw [one_mul]; exact h2.symm
    exact (ENNReal.mul_left_inj hS0 hST).1 h3
  rw [hν]
  have hc2 : ν.addHaarScalarFactor (matrixHaar K 2) = 1 := by exact_mod_cast hc1
  rw [hc2, one_smul]

end LeftMul

section Act

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {U : Subgroup (GL (Fin 2) K)} [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

/-- **The action map preserves the measures.** For a compact subgroup $U$ of $GL_2(\mathcal{O}_K)$, the map $(x, u) \mapsto u x$ sends the product of the Haar measure of $M_2(K)$ and the Haar measure of mass $1$ on $U$ to the Haar measure of $M_2(K)$. -/
theorem prz_measurePreserving_act (hU : U ≤ maxCompact K) :
    letI := matrixBorel K 2
    MeasurePreserving (fun p : Matrix (Fin 2) (Fin 2) K × U => (p.2 : GL (Fin 2) K).1 * p.1)
      ((matrixHaar K 2).prod (pcHaar U)) (matrixHaar K 2) := by
  let := matrixBorel K 2
  have : BorelSpace (Matrix (Fin 2) (Fin 2) K) := ⟨rfl⟩
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → K))
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → K))
  have : (matrixHaar K 2).IsAddHaarMeasure := by unfold matrixHaar; infer_instance
  have hcont : Continuous fun p : Matrix (Fin 2) (Fin 2) K × U =>
      (p.2 : GL (Fin 2) K).1 * p.1 :=
    (Units.continuous_val.comp (continuous_subtype_val.comp continuous_snd)).matrix_mul
      continuous_fst
  have hmeas := hcont.measurable
  refine ⟨hmeas, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply hmeas hS, Measure.prod_apply_symm (hmeas hS)]
  have e : ∀ w : U, matrixHaar K 2 ((fun x => (x, w)) ⁻¹'
      ((fun p : Matrix (Fin 2) (Fin 2) K × U => (p.2 : GL (Fin 2) K).1 * p.1) ⁻¹' S)) =
        matrixHaar K 2 S := by
    intro w
    have hw : (w : GL (Fin 2) K) ∈ maxCompact K := hU w.2
    have hm : Measurable fun x : Matrix (Fin 2) (Fin 2) K => (w : GL (Fin 2) K).1 * x :=
      (continuous_const.matrix_mul continuous_id).measurable
    have := Measure.map_apply hm hS (μ := matrixHaar K 2)
    rw [prz_map_left hw] at this
    exact this.symm
  simp only [e, lintegral_const, measure_univ, mul_one]

end Act

section Integral

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- For $g \in GL_2(\mathcal{O}_K)$, the substitution $x \mapsto g x$ does not change the integral over $M_2(K)$. -/
theorem prz_integral_left {g : GL (Fin 2) K} (hg : g ∈ maxCompact K)
    (H : Matrix (Fin 2) (Fin 2) K → ℂ) :
    (letI := matrixBorel K 2; ∫ x, H (g.1 * x) ∂(matrixHaar K 2)) =
      (letI := matrixBorel K 2; ∫ x, H x ∂(matrixHaar K 2)) := by
  let := matrixBorel K 2
  have : BorelSpace (Matrix (Fin 2) (Fin 2) K) := ⟨rfl⟩
  have hc : Continuous fun x : Matrix (Fin 2) (Fin 2) K => g.1 * x :=
    continuous_const.matrix_mul continuous_id
  have hc' : Continuous fun x : Matrix (Fin 2) (Fin 2) K => (g⁻¹).1 * x :=
    continuous_const.matrix_mul continuous_id
  let e : Matrix (Fin 2) (Fin 2) K ≃ₜ Matrix (Fin 2) (Fin 2) K := ⟨(przLeft g).toEquiv, hc, hc'⟩
  have hp : MeasurePreserving (fun x : Matrix (Fin 2) (Fin 2) K => g.1 * x)
      (matrixHaar K 2) (matrixHaar K 2) := ⟨hc.measurable, prz_map_left hg⟩
  exact hp.integral_comp e.measurableEmbedding H

/-- **Integrability.** Let $f$ be in the principal series of $(\chi_1, \chi_2)$ and let $\Phi$ be a Schwartz-Bruhat function on $M_2(K)$. For $\mathrm{Re}(s)$ larger than `Langlands.LocalGL2.psiBound χ₁ χ₂`, the function $x \mapsto \Phi(x) f(x) |\det x|^{s - 3/2}$ is integrable on $M_2(K)$. -/
theorem prz_integrable {χ₁ χ₂ : Kˣ →* ℂˣ} (hχ₁ : IsSmoothChar K χ₁) (hχ₂ : IsSmoothChar K χ₂)
    {f : GL (Fin 2) K → ℂ} (hf : f ∈ principalSeriesSpace K χ₁ χ₂)
    {Φ : Matrix (Fin 2) (Fin 2) K → ℂ} (hΦ : IsSchwartzBruhat K Φ) {s : ℂ}
    (hs : psiBound χ₁ χ₂ < s.re) :
    letI := matrixBorel K 2
    Integrable (fun x => Φ x * psiMat f s x) (matrixHaar K 2) := by
  let := matrixBorel K 2
  have : BorelSpace (Matrix (Fin 2) (Fin 2) K) := ⟨rfl⟩
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → K))
  have : (matrixHaar K 2).IsAddHaarMeasure := by unfold matrixHaar; infer_instance
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.addHaar
  let F : K × K × K × K → ℂ := fun p => Φ ((psiE K).symm p)
  have hF : IsLocallyConstant F := hΦ.1.comp_continuous (psiE K).symm.continuous
  have hFs : HasCompactSupport F := hΦ.2.comp_homeomorph (psiE K).symm
  obtain ⟨hs1, -, hs3⟩ := psi_norm_le_of_bound χ₁ χ₂ hs
  have hFσ : IsLocallyConstant fun p => F (plSwap p) := hF.comp_continuous pl_continuous_swap
  have hFσs := pl_hasCompactSupport_swap hFs
  have hI0 := psi_integrable_reg μ hχ₁ hχ₂ hs1 hs3 hf hF hFs le_rfl
  have hI1 := psi_integrable_reg μ hχ₁ hχ₂ hs1 hs3 (psi_mem_w hf) hFσ hFσs zero_le_one
  have hI1' := (pl_measurePreserving_swap μ).integrable_comp_of_integrable hI1
  have hG : Integrable (fun p => F p * psiFn f s p) (plProd μ) := by
    have e : (fun p => F p * psiFn f s p) = fun p => psiReg χ₁ χ₂ 0 F f s p +
        psiReg χ₁ χ₂ 1 (fun q => F (plSwap q)) (fun g => f (g * psiW)) s (plSwap p) := by
      funext p
      rw [psi_split_pt (fun p => F p * psiFn f s p) (psi_fn_zero_zero F f s) p,
        psi_reg_eq hf 0 F s p, psi_swap_reg_eq hf F s p]
    rw [e]
    exact hI0.add hI1'
  let ν := Measure.map (psiE K) (matrixHaar K 2)
  have : ν.IsAddHaarMeasure := (psiEAdd K).isAddHaarMeasure_map (matrixHaar K 2)
    (psiE K).continuous (psiE K).symm.continuous
  have hν := Measure.isAddLeftInvariant_eq_smul ν (plProd μ)
  have hGν : Integrable (fun p => F p * psiFn f s p) ν := by
    rw [hν]
    exact hG.smul_measure_nnreal
  have h := ((psiE K).measurableEmbedding.integrable_map_iff).1 hGν
  simpa [F, psiFn, Function.comp_def] using h

end Integral

section Stab

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The subgroup of the elements $g$ of $GL_2(K)$ with $\Phi(g x) = \Phi(x)$ for each $x \in M_2(K)$. -/
def przStab (Φ : Matrix (Fin 2) (Fin 2) K → ℂ) : Subgroup (GL (Fin 2) K) where
  carrier := {g | ∀ x, Φ (g.1 * x) = Φ x}
  one_mem' x := by simp
  mul_mem' {a b} ha hb x := by
    change Φ ((a * b).1 * x) = Φ x
    rw [Units.val_mul, Matrix.mul_assoc, ha, hb]
  inv_mem' {a} ha x := by
    have h := ha ((a⁻¹).1 * x)
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul] at h
    exact h.symm

/-- For a Schwartz-Bruhat function $\Phi$, the subgroup `przStab Φ` is open. The function $(g, x) \mapsto \Phi(g x) - \Phi(x)$ is locally constant, and $\Phi$ has compact support. -/
theorem prz_isOpen_stab {Φ : Matrix (Fin 2) (Fin 2) K → ℂ} (hΦ : IsSchwartzBruhat K Φ) :
    IsOpen (przStab Φ : Set (GL (Fin 2) K)) := by
  have hc : Continuous fun p : GL (Fin 2) K × Matrix (Fin 2) (Fin 2) K => p.1.1 * p.2 :=
    (Units.continuous_val.comp continuous_fst).matrix_mul continuous_snd
  have hP : IsOpen {p : GL (Fin 2) K × Matrix (Fin 2) (Fin 2) K | Φ (p.1.1 * p.2) = Φ p.2} := by
    have h := ((hΦ.1.comp_continuous hc).sub (hΦ.1.comp_continuous continuous_snd)).isOpen_fiber 0
    simpa [Function.comp_def, sub_eq_zero] using h
  have hev : ∀ᶠ g in 𝓝 (1 : GL (Fin 2) K), ∀ y ∈ tsupport Φ, Φ (g.1 * y) = Φ y :=
    IsCompact.eventually_forall_of_forall_eventually hΦ.2 fun y _ =>
      hP.mem_nhds (by simp)
  have ht : Tendsto (fun g : GL (Fin 2) K => g⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (continuous_inv.tendsto (1 : GL (Fin 2) K))
  have hev' : ∀ᶠ g in 𝓝 (1 : GL (Fin 2) K), ∀ y ∈ tsupport Φ, Φ ((g⁻¹).1 * y) = Φ y :=
    ht.eventually hev
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [hev, hev'] with g hg hg'
  intro x
  by_cases hx : x ∈ tsupport Φ
  · exact hg x hx
  · rw [image_eq_zero_of_notMem_tsupport hx]
    by_cases hgx : g.1 * x ∈ tsupport Φ
    · have h := hg' _ hgx
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
        image_eq_zero_of_notMem_tsupport hx] at h
      exact h.symm
    · exact image_eq_zero_of_notMem_tsupport hgx

/-- **A compact open subgroup that fixes $\Phi$.** For a Schwartz-Bruhat function $\Phi$ on $M_2(K)$, there is a compact open subgroup $U$ of $GL_2(\mathcal{O}_K)$ with $\Phi(u x) = \Phi(x)$ for each $u \in U$ and $x \in M_2(K)$. -/
theorem prz_exists_subgroup {Φ : Matrix (Fin 2) (Fin 2) K → ℂ} (hΦ : IsSchwartzBruhat K Φ) :
    ∃ U : Subgroup (GL (Fin 2) K), U ≤ maxCompact K ∧ IsOpen (U : Set (GL (Fin 2) K)) ∧
      IsCompact (U : Set (GL (Fin 2) K)) ∧ ∀ u ∈ U, ∀ x, Φ (u.1 * x) = Φ x := by
  have hO : IsOpen ((przStab Φ ⊓ congruence K 1 one_ne_zero le_rfl : Subgroup (GL (Fin 2) K)) :
      Set (GL (Fin 2) K)) := by
    rw [Subgroup.coe_inf]
    exact (prz_isOpen_stab hΦ).inter (isOpen_congruence _ _ _)
  refine ⟨przStab Φ ⊓ congruence K 1 one_ne_zero le_rfl,
    inf_le_right.trans (congruence_le_maxCompact one_ne_zero le_rfl), hO, ?_,
    fun u hu => (Subgroup.mem_inf.1 hu).1⟩
  exact (isCompact_congruence one_ne_zero le_rfl).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ hO) fun g hg => (Subgroup.mem_inf.1 hg).2

end Stab

section Mean

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (χ₁ χ₂ : Kˣ →* ℂˣ) (U : Subgroup (GL (Fin 2) K)) [CompactSpace U] [MeasurableSpace U]
  [BorelSpace U]

omit [CompactSpace U] in
/-- A function of the principal series is integrable on $U$. -/
theorem prz_integrable_mean [CompactSpace U] (w : (principalSeries K χ₁ χ₂).V) :
    Integrable (fun u : U => w.1 u) (pcHaar U) :=
  ((pcContinuous_ps (α₁ := χ₁) (α₂ := χ₂) w).comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The linear form $\lambda(w) = \int_U w(u) \, du$ on the principal series, for the Haar measure of mass $1$ on the compact subgroup $U$. -/
noncomputable def przMean : Module.Dual ℂ (principalSeries K χ₁ χ₂).V where
  toFun w := ∫ u : U, w.1 u ∂pcHaar U
  map_add' w w' := integral_add (prz_integrable_mean χ₁ χ₂ U w) (prz_integrable_mean χ₁ χ₂ U w')
  map_smul' c _ := integral_const_mul c _

/-- The value of `przMean χ₁ χ₂ U` at $w$ is $\int_U w(u) \, du$. -/
theorem prz_mean_apply (w : (principalSeries K χ₁ χ₂).V) :
    przMean χ₁ χ₂ U w = ∫ u : U, w.1 u ∂pcHaar U :=
  rfl

/-- **The mean is smooth.** If $U$ is open, then the linear form `przMean χ₁ χ₂ U` is fixed by $U$, so it is a smooth vector of the contragredient. -/
theorem prz_mean_mem (hU : IsOpen (U : Set (GL (Fin 2) K))) :
    przMean χ₁ χ₂ U ∈ smoothVectors (principalSeries K χ₁ χ₂).ρ.dual := by
  refine Subgroup.isOpen_mono (H₁ := U) (fun g hg => ?_) hU
  rw [mem_vecStabilizer, Representation.dual_apply]
  refine LinearMap.ext fun w => ?_
  change ∫ u : U, w.1 (u * g⁻¹) ∂pcHaar U = ∫ u : U, w.1 u ∂pcHaar U
  exact integral_pcHaar_mul_right (fun u : U => w.1 u) ⟨g⁻¹, U.inv_mem hg⟩

end Mean

section Zeta

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The zeta integral for the mean.** Let $U$ be a compact subgroup of $GL_2(\mathcal{O}_K)$ with $\Phi(u x) = \Phi(x)$ for $u \in U$, and let $H(x) = \Phi(x) v(x) |\det x|^{s - 3/2}$ be integrable. Then $Z(\Phi, s, \lambda(\pi(\cdot) v)) = \int H$ for the linear form $\lambda$ = `przMean χ₁ χ₂ U`. -/
theorem prz_gjZeta_eq {χ₁ χ₂ : Kˣ →* ℂˣ} {U : Subgroup (GL (Fin 2) K)} [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U] (hU : U ≤ maxCompact K)
    {Φ : Matrix (Fin 2) (Fin 2) K → ℂ} (hΦU : ∀ u ∈ U, ∀ x, Φ (u.1 * x) = Φ x)
    (v : (principalSeries K χ₁ χ₂).V) {s : ℂ}
    (hint : letI := matrixBorel K 2
      Integrable (fun x => Φ x * psiMat v.1 s x) (matrixHaar K 2)) :
    gjZeta K (principalSeries K χ₁ χ₂) Φ v (przMean χ₁ χ₂ U) s =
      (letI := matrixBorel K 2; ∫ x, Φ x * psiMat v.1 s x ∂(matrixHaar K 2)) := by
  let := matrixBorel K 2
  have : BorelSpace (Matrix (Fin 2) (Fin 2) K) := ⟨rfl⟩
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → K))
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → K))
  have : (matrixHaar K 2).IsAddHaarMeasure := by unfold matrixHaar; infer_instance
  set H : Matrix (Fin 2) (Fin 2) K → ℂ := fun x => Φ x * psiMat v.1 s x with hH
  have hI : Integrable (Function.uncurry fun x (u : U) => H ((u : GL (Fin 2) K).1 * x))
      ((matrixHaar K 2).prod (pcHaar U)) :=
    ((prz_measurePreserving_act hU).integrable_comp hint.aestronglyMeasurable).2 hint
  unfold gjZeta
  calc _ = ∫ x, ∫ u : U, H ((u : GL (Fin 2) K).1 * x) ∂pcHaar U ∂(matrixHaar K 2) := by
        congr 1
        funext x
        by_cases h : IsUnit x.det
        · rw [dite_eq_left h]
          have e : ∀ u : U, H ((u : GL (Fin 2) K).1 * x) = Φ x *
              v.1 ((u : GL (Fin 2) K) * Matrix.nonsingInvUnit x h) *
                (normAbs K x.det : ℂ) ^ (s + (((2 : ℕ) : ℂ) - 1) / 2 - ((2 : ℕ) : ℂ)) := by
            intro u
            have hu : IsUnit ((u : GL (Fin 2) K).1).det :=
              (Matrix.isUnit_iff_isUnit_det _).1 (u : GL (Fin 2) K).isUnit
            have hd : IsUnit ((u : GL (Fin 2) K).1 * x).det := by
              rw [Matrix.det_mul]
              exact hu.mul h
            have hX : Matrix.nonsingInvUnit ((u : GL (Fin 2) K).1 * x) hd =
                (u : GL (Fin 2) K) * Matrix.nonsingInvUnit x h := Units.ext rfl
            simp only [H, psiMat, dite_eq_left hd, hX, hΦU u u.2 x]
            rw [Matrix.det_mul, normAbs_mul, normAbs_eq_one (pcV_det (hU u.2)), one_mul, mul_assoc]
          simp only [e]
          rw [integral_mul_const, integral_const_mul]
          rfl
        · rw [dite_eq_right h]
          have e : ∀ u : U, H ((u : GL (Fin 2) K).1 * x) = 0 := by
            intro u
            have hd : ¬IsUnit ((u : GL (Fin 2) K).1 * x).det := fun hd => by
              rw [Matrix.det_mul] at hd
              exact h (isUnit_of_mul_isUnit_right hd)
            simp only [H, psiMat, dite_eq_right hd, mul_zero]
          simp only [e, integral_zero]
    _ = ∫ u : U, ∫ x, H ((u : GL (Fin 2) K).1 * x) ∂(matrixHaar K 2) ∂pcHaar U :=
        integral_integral_swap hI
    _ = ∫ _u : U, ∫ x, H x ∂(matrixHaar K 2) ∂pcHaar U := by
        congr 1
        funext u
        exact prz_integral_left (hU u.2) H
    _ = ∫ x, H x ∂(matrixHaar K 2) := by simp

/-- **The integrals of the functions of the principal series are zeta integrals.** The statement `Langlands.LocalGL2.PSZetaRealize K` holds: for a Schwartz-Bruhat function $\Phi$ and a function $v$ of the principal series, the mean over a compact open subgroup of $GL_2(\mathcal{O}_K)$ that fixes $\Phi$ is a smooth linear form $\lambda$ with $Z(\Phi, s, \lambda(\pi(\cdot) v)) = \int \Phi(x) v(x) |\det x|^{s - 3/2} \, dx$ for $\mathrm{Re}(s)$ large. -/
theorem psZetaRealize_holds : PSZetaRealize K := by
  intro χ₁ χ₂ hχ₁ hχ₂ Φ v hΦ
  obtain ⟨U, hUK, hUo, hUc, hΦU⟩ := prz_exists_subgroup hΦ
  let : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  have : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  exact ⟨⟨przMean χ₁ χ₂ U, prz_mean_mem χ₁ χ₂ U hUo⟩, psiBound χ₁ χ₂, fun s hs =>
    prz_gjZeta_eq hUK hΦU v (prz_integrable hχ₁ hχ₂ v.2 hΦ hs)⟩

end Zeta

end LocalGL2

end Langlands
