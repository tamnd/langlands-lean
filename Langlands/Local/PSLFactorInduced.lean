/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.PSLFactor

/-!
# The zeta integrals of the principal series of GL(2)

Let $K$ be a nonarchimedean local field with residue field of $q$ elements and let $\chi_1, \chi_2$ be smooth characters of $K^\times$. This file computes the integrals $\int_{M_2(K)} \Phi(x) f(x) |\det x|^{s - 3/2} \, dx$ for a Schwartz-Bruhat function $\Phi$ and a function $f$ in the principal series of $(\chi_1, \chi_2)$. Each of these integrals is $A(q^{-s}) q^{ks} L(s, \chi_1) L(s, \chi_2)$ for $\mathrm{Re}(s)$ large, with a polynomial $A$.

The file then reduces the input `Langlands.LocalGL2.PSLFactorIrreducible` of `Langlands/Local/GL2PrincipalSeriesInputs.lean` to three statements about the principal series. The first two relate the zeta integrals of the matrix coefficients to the integrals of the functions of the principal series. The third states that the integrals of the functions of the principal series give $L(s, \chi_1) L(s, \chi_2)$. These three statements are open in this file.

## Main definitions

* `Langlands.LocalGL2.psiE`: the homeomorphism $M_2(K) \to K^4$ that sends a matrix to the entries $(x_{11}, x_{01}, x_{10}, x_{00})$.
* `Langlands.LocalGL2.psiMat`: the function $x \mapsto f(x) |\det x|^{s - 3/2}$ on $M_2(K)$, with the value $0$ off $GL_2(K)$.
* `Langlands.LocalGL2.PSZetaCoeffSpan`: each zeta integral of the principal series is a finite sum of integrals of `psiMat`.
* `Langlands.LocalGL2.PSZetaRealize`: each integral of `psiMat` against a Schwartz-Bruhat function is a zeta integral of the principal series.
* `Langlands.LocalGL2.PSZetaGenerates`: $L(s, \chi_1) L(s, \chi_2)$ is a finite sum of integrals of `psiMat` with Laurent polynomial coefficients in $q^{-s}$.

## Main results

* `Langlands.LocalGL2.psi_good_four`: for $F$ locally constant with compact support on $K^4$, the integral of $F$ times `psiMat` in the coordinates `psiE` is good for $L(s, \chi_1) L(s, \chi_2)$.
* `Langlands.LocalGL2.psi_good_mat`: for a Schwartz-Bruhat $\Phi$ on $M_2(K)$, the integral $\int \Phi(x) f(x) |\det x|^{s - 3/2} \, dx$ is good for $L(s, \chi_1) L(s, \chi_2)$.
* `Langlands.LocalGL2.psi_isGJLFactor`: if the three statements above hold, then $L(s, \chi_1) L(s, \chi_2)$ is the Godement-Jacquet L-factor of the principal series of $(\chi_1, \chi_2)$, for all smooth $\chi_1, \chi_2$.
* `Langlands.LocalGL2.psLFactorIrreducible_of`: the input `Langlands.LocalGL2.PSLFactorIrreducible` from the three statements above.

## Proof

Write a point of $K^4$ as $p = (a, b, c, d)$, so that the bottom row of the matrix $x$ with the coordinates $p$ is $(c, a)$. For $a \ne 0$, the Iwasawa decomposition $x = \begin{pmatrix} \alpha & b \\ 0 & a \end{pmatrix} n^-(c / a)$ with $\alpha = \det x / a$ gives $f(x) |\det x|^{s - 3/2} = f(n^-(c/a)) \chi_1(\alpha) |\alpha|^{s - 1} \chi_2(a) |a|^{s - 2}$. Each point with $(a, c) \ne (0, 0)$ is in exactly one of the region $\mathrm{ord}(c/a) \ge 0$ and the image of the region $\mathrm{ord}(c/a) \ge 1$ under the map `Langlands.LocalGL2.plSwap`. In the coordinates `psiE`, this map is the right multiplication by $w = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, and $g \mapsto f(g w)$ is again in the principal series. On each region, the change of variables $c = a t$ and $d \mapsto d + t b$ gives an integral $\int G(a, b, t, d) \chi_2(a) |a|^{s - 1} \chi_1(d) |d|^{s - 1}$ for a locally constant $G$ with compact support, because $t \mapsto f(n^-(t))$ is locally constant. As in `Langlands/Local/PSLFactor.lean`, this integral is a finite sum of products of zeta integrals on $K$, and Tate's computation gives the result. The Haar measure of $M_2(K)$ is a positive multiple of the product measure in the coordinates `psiE`, which gives `psi_good_mat`.

## References

* R. Godement, H. Jacquet, Zeta functions of simple algebras, LNM 260, Springer, 1972, section 3.
* H. Jacquet, R. P. Langlands, Automorphic forms on GL(2), LNM 114, Springer, 1970, section 3.
* C. J. Bushnell, G. Henniart, The local Langlands conjecture for GL(2), Grundlehren 335, Springer, 2006, chapter 6, section 26.
-/

namespace Langlands

universe u

namespace LocalGL2

open LocalGL1 MeasureTheory Topology Filter
open scoped NNReal ENNReal

section Coordinates

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

variable (K) in
/-- The homeomorphism $M_2(K) \to K^4$ that sends a matrix to the entries $(x_{11}, x_{01}, x_{10}, x_{00})$. In these coordinates the bottom row of the matrix is $(p_3, p_1)$. -/
def psiE : Matrix (Fin 2) (Fin 2) K ≃ₜ K × K × K × K where
  toFun x := (x 1 1, x 0 1, x 1 0, x 0 0)
  invFun p := Matrix.of ![![p.2.2.2, p.2.1], ![p.2.2.1, p.1]]
  left_inv x := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    change Continuous fun p : K × K × K × K => fun i j => ![![p.2.2.2, p.2.1], ![p.2.2.1, p.1]] i j
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop

variable (K) in
/-- The map `psiE` as an additive isomorphism. -/
def psiEAdd : Matrix (Fin 2) (Fin 2) K ≃+ K × K × K × K :=
  { (psiE K).toEquiv with map_add' := fun _ _ => rfl }

omit [Field K] [ValuativeRel K] [IsNonarchimedeanLocalField K] in
/-- The inverse of `psiE` sends $p$ to the matrix $\begin{pmatrix} p_4 & p_2 \\ p_3 & p_1 \end{pmatrix}$. -/
theorem psi_symm_apply (p : K × K × K × K) :
    (psiE K).symm p = !![p.2.2.2, p.2.1; p.2.2.1, p.1] :=
  rfl

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
/-- The determinant of the matrix with the coordinates $p$ is `plDet p`. -/
theorem psi_det_symm (p : K × K × K × K) : ((psiE K).symm p).det = plDet p := by
  rw [Matrix.det_fin_two]
  change p.2.2.2 * p.1 - p.2.1 * p.2.2.1 = _
  rw [plDet]
  ring

open scoped Classical in
/-- The function $x \mapsto f(x) |\det x|^{s + 1/2 - 2}$ on $M_2(K)$, with the value $0$ off $GL_2(K)$. This is the integrand of the Godement-Jacquet zeta integral with the matrix coefficient replaced by a function $f$ on $GL_2(K)$. -/
noncomputable def psiMat (f : GL (Fin 2) K → ℂ) (s : ℂ) (x : Matrix (Fin 2) (Fin 2) K) : ℂ :=
  if h : IsUnit x.det then
    f (Matrix.nonsingInvUnit x h) * (normAbs K x.det : ℂ) ^ (s + (((2 : ℕ) : ℂ) - 1) / 2 - ((2 : ℕ) : ℂ))
  else 0

/-- The function `psiMat f s` in the coordinates `psiE`. -/
noncomputable def psiFn (f : GL (Fin 2) K → ℂ) (s : ℂ) (p : K × K × K × K) : ℂ :=
  psiMat f s ((psiE K).symm p)

/-- The upper triangular matrix $\begin{pmatrix} \alpha & \beta \\ 0 & \delta \end{pmatrix}$ of $GL_2(K)$ for $\alpha \delta \ne 0$. -/
noncomputable def psiUpper (α β δ : K) (h : α * δ ≠ 0) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![α, β; 0, δ] (by simpa [Matrix.det_fin_two] using h)

/-- The matrix $w = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ of $GL_2(K)$. Right multiplication by $w$ exchanges the two columns. -/
noncomputable def psiW : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [Matrix.det_fin_two])

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The lower unipotent matrices satisfy $n^-(t + h) = n^-(t) n^-(h)$. -/
theorem psi_lowerUnip_add (t h : K) : GL2.lowerUnip (t + h) = GL2.lowerUnip t * GL2.lowerUnip h := by
  ext i j
  rw [Units.val_mul]
  fin_cases i <;> fin_cases j <;> simp [GL2.lowerUnip, Matrix.mul_apply, Fin.sum_univ_two]

end Coordinates

section Pointwise

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- For $r_1, r_2 > 0$, the equation $(r_1 / r_2)^{1/2} (r_1 r_2)^{s + 1/2 - 2} = r_1^{s - 1} r_2^{s - 2}$ holds. -/
theorem psi_cpow {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) (s : ℂ) :
    ((Real.sqrt (r₁ / r₂) : ℝ) : ℂ) * ((r₁ * r₂ : ℝ) : ℂ) ^ (s + (((2 : ℕ) : ℂ) - 1) / 2 - ((2 : ℕ) : ℂ)) =
      (r₁ : ℂ) ^ (s - 1) * (r₂ : ℂ) ^ (s - 1 - 1) := by
  have e : ∀ r : ℝ, 0 < r → ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := fun r hr => by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hr.le]
  have n₁ : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h₁.ne'
  have n₂ : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h₂.ne'
  rw [Real.sqrt_div h₁.le, Complex.ofReal_div, e r₁ h₁, e r₂ h₂,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg h₁.le h₂.le]
  simp only [Complex.cpow_def_of_ne_zero n₁, Complex.cpow_def_of_ne_zero n₂]
  rw [div_eq_mul_inv, ← Complex.exp_neg]
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- For $a \ne 0$, $|a| \chi(a) |a|^{s - 2} = \chi(a) |a|^{s - 1}$, in the form of `Langlands.LocalGL1.zetaFn`. -/
theorem psi_abs_zetaFn (χ : Kˣ →* ℂˣ) {a : K} (ha : a ≠ 0) (s : ℂ) :
    (((residueCard K : ℝ) ^ (-ord K a) : ℝ) : ℂ) * zetaFn χ (s - 1) a = zetaFn χ s a := by
  rw [← LocalGL1.normAbs_eq_zpow ha, zetaFn, zetaFn]
  have hn : (normAbs K a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (normAbs_pos ha).ne'
  rw [Complex.cpow_sub _ _ hn, Complex.cpow_one]
  field_simp

/-- **The integrand on the big cell.** Let $f$ be in the principal series of $(\chi_1, \chi_2)$ and let $p = (a, b, c, d)$ with $a \ne 0$. Then the matrix $x$ with the coordinates $p$ is $\begin{pmatrix} \alpha & b \\ 0 & a \end{pmatrix} n^-(c / a)$ with $\alpha = \det x / a$, and $f(x) |\det x|^{s + 1/2 - 2} = f(n^-(c/a)) \chi_1(\alpha) |\alpha|^{s - 1} \chi_2(a) |a|^{s - 2}$. -/
theorem psi_fn_eq {χ₁ χ₂ : Kˣ →* ℂˣ} {f : GL (Fin 2) K → ℂ} (hf : f ∈ principalSeriesSpace K χ₁ χ₂)
    (s : ℂ) {p : K × K × K × K} (ha : p.1 ≠ 0) :
    psiFn f s p = f (GL2.lowerUnip (p.2.2.1 * p.1⁻¹)) * zetaFn χ₁ s (plDet p * p.1⁻¹) *
      zetaFn χ₂ (s - 1) p.1 := by
  obtain ⟨a, b, c, d⟩ := p
  simp only at ha ⊢
  by_cases hD : plDet (a, b, c, d) = 0
  · have hu : ¬IsUnit ((psiE K).symm (a, b, c, d)).det := by
      rw [psi_det_symm, hD]
      exact not_isUnit_zero
    rw [psiFn, psiMat, dite_eq_right hu, hD, zero_mul, zetaFn_zero, mul_zero, zero_mul]
  have hu : IsUnit ((psiE K).symm (a, b, c, d)).det := by
    rw [psi_det_symm]
    exact Ne.isUnit hD
  set α := plDet (a, b, c, d) * a⁻¹ with hα_def
  have hα : α ≠ 0 := mul_ne_zero hD (inv_ne_zero ha)
  have hdet : plDet (a, b, c, d) = α * a := by
    rw [hα_def, mul_assoc, inv_mul_cancel₀ ha, mul_one]
  have hdec : Matrix.nonsingInvUnit ((psiE K).symm (a, b, c, d)) hu =
      psiUpper α b a (mul_ne_zero hα ha) * GL2.lowerUnip (c * a⁻¹) := by
    ext i j
    rw [Units.val_mul]
    change ((psiE K).symm (a, b, c, d)) i j = _
    fin_cases i <;> fin_cases j <;>
      simp [psi_symm_apply, psiUpper, GL2.lowerUnip, Matrix.mul_apply, Fin.sum_univ_two, hα_def, plDet,
        Matrix.GeneralLinearGroup.mkOfDetNeZero] <;> (try field_simp; try ring)
  rw [psiFn, psiMat, dite_eq_left hu, hdec,
    hf.1 (psiUpper α b a (mul_ne_zero hα ha)) (GL2.lowerUnip (c * a⁻¹)) (Units.mk0 α hα)
      (Units.mk0 a ha) rfl rfl rfl, psi_det_symm, hdet, zetaFn, zetaFn, extChar_of_ne_zero χ₁ hα,
    extChar_of_ne_zero χ₂ ha]
  simp only [Units.val_mk0]
  rw [normAbs_mul, normAbs_div]
  have e := psi_cpow (normAbs_pos hα) (normAbs_pos ha) s
  linear_combination (((χ₁ (Units.mk0 α hα) : ℂˣ) : ℂ) * ((χ₂ (Units.mk0 a ha) : ℂˣ) : ℂ) *
    f (GL2.lowerUnip (c * a⁻¹))) * e

/-- **The integrand after the substitution.** For $a \ne 0$, $f(x) |\det x|^{s + 1/2 - 2}$ at the point $(a, b, a t, d + t b)$ is $f(n^-(t)) \chi_1(d) |d|^{s - 1} \chi_2(a) |a|^{s - 2}$. -/
theorem psi_fn_sub {χ₁ χ₂ : Kˣ →* ℂˣ} {f : GL (Fin 2) K → ℂ} (hf : f ∈ principalSeriesSpace K χ₁ χ₂)
    (s : ℂ) {a : K} (ha : a ≠ 0) (b t d : K) :
    psiFn f s (a, b, a * t, d + t * b) =
      f (GL2.lowerUnip t) * zetaFn χ₁ s d * zetaFn χ₂ (s - 1) a := by
  rw [psi_fn_eq hf s (p := (a, b, a * t, d + t * b)) ha]
  simp only
  have h1 : a * t * a⁻¹ = t := by field_simp
  have h2 : plDet (a, b, a * t, d + t * b) * a⁻¹ = d := by
    rw [plDet]
    simp only
    field_simp
    ring
  rw [h1, h2]

/-- The function `psiMat f s` is zero on the matrices with $\det = 0$. -/
theorem psi_mat_of_det {f : GL (Fin 2) K → ℂ} (s : ℂ) {x : Matrix (Fin 2) (Fin 2) K} (hx : x.det = 0) :
    psiMat f s x = 0 := by
  have hu : ¬IsUnit x.det := by
    rw [hx]
    exact not_isUnit_zero
  rw [psiMat, dite_eq_right hu]

/-- The norm of $-1$ is $1$. -/
theorem psi_normAbs_neg_one : normAbs K (-1 : K) = 1 := by
  rw [LocalGL1.normAbs_eq_zpow (neg_ne_zero.2 one_ne_zero), pl_ord_neg_one, neg_zero, zpow_zero]

/-- **The exchange of the columns.** The value of `psiMat f s` at $x w$ is the value of `psiMat` for the function $g \mapsto f(g w)$ at $x$. -/
theorem psi_mat_mul_w (f : GL (Fin 2) K → ℂ) (s : ℂ) (x : Matrix (Fin 2) (Fin 2) K) :
    psiMat f s (x * ((psiW : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) = psiMat (fun g => f (g * psiW)) s x := by
  have hW : ((psiW : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det = -1 := by
    change (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K).det = -1
    simp [Matrix.det_fin_two]
  have hd : (x * ((psiW : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).det = -x.det := by
    rw [Matrix.det_mul, hW, mul_neg_one]
  by_cases h : IsUnit x.det
  · have h' : IsUnit (x * ((psiW : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).det := by
      rw [hd]
      exact h.neg
    have he : Matrix.nonsingInvUnit (x * ((psiW : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) h' =
        Matrix.nonsingInvUnit x h * psiW := Units.ext rfl
    rw [psiMat, psiMat, dite_eq_left h, dite_eq_left h', he, hd, show -x.det = (-1) * x.det by ring,
      normAbs_mul, psi_normAbs_neg_one, one_mul]
  · have h' : ¬IsUnit (x * ((psiW : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).det := by
      rw [hd]
      exact fun h'' => h (by simpa using h''.neg)
    rw [psiMat, psiMat, dite_eq_right h, dite_eq_right h']

variable [MeasurableSpace K] in
/-- In the coordinates `psiE`, the exchange of the two columns is the map `plSwap`. -/
theorem psi_fn_swap (f : GL (Fin 2) K → ℂ) (s : ℂ) (q : K × K × K × K) :
    psiFn f s (plSwap q) = psiFn (fun g => f (g * psiW)) s q := by
  have hx : (psiE K).symm (plSwap q) = (psiE K).symm q * ((psiW : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    change _ = ((psiE K).symm q * (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K)) i j
    fin_cases i <;> fin_cases j <;>
      simp [psi_symm_apply, pl_swap_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [psiFn, hx, psi_mat_mul_w, psiFn]

end Pointwise

section Region

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- A function in the principal series is locally constant on $GL_2(K)$. -/
theorem psi_isLocallyConstant {χ₁ χ₂ : Kˣ →* ℂˣ} {f : GL (Fin 2) K → ℂ}
    (hf : f ∈ principalSeriesSpace K χ₁ χ₂) : IsLocallyConstant f := by
  obtain ⟨U, hU, hfU⟩ := hf.2
  refine (IsLocallyConstant.iff_eventually_eq f).2 fun g => ?_
  have hmem : (fun y => g⁻¹ * y) ⁻¹' (U : Set (GL (Fin 2) K)) ∈ 𝓝 g :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using hU.mem_nhds U.one_mem)
  filter_upwards [hmem] with y hy
  have h := hfU g (g⁻¹ * y) hy
  rwa [mul_inv_cancel_left] at h

/-- The function $t \mapsto f(n^-(t))$ is locally constant for $f$ in the principal series. -/
theorem psi_isLocallyConstant_lower {χ₁ χ₂ : Kˣ →* ℂˣ} {f : GL (Fin 2) K → ℂ}
    (hf : f ∈ principalSeriesSpace K χ₁ χ₂) : IsLocallyConstant fun t : K => f (GL2.lowerUnip t) :=
  (psi_isLocallyConstant hf).comp_continuous GL2.continuous_lowerUnip

/-- The integrand of the zeta integral of $f$ on the region `Langlands.LocalGL2.plRegion m`, in the explicit form of `Langlands.LocalGL2.psi_fn_eq`. -/
noncomputable def psiReg (χ₁ χ₂ : Kˣ →* ℂˣ) (m : ℤ) (F : K × K × K × K → ℂ) (f : GL (Fin 2) K → ℂ)
    (s : ℂ) (p : K × K × K × K) : ℂ :=
  (plRegion m).indicator (fun p => F p * (f (GL2.lowerUnip (p.2.2.1 * p.1⁻¹)) *
    zetaFn χ₁ s (plDet p * p.1⁻¹) * zetaFn χ₂ (s - 1) p.1)) p

/-- On the region `plRegion m`, the integrand $F \cdot$ `psiFn f s` is `psiReg χ₁ χ₂ m F f s`. -/
theorem psi_reg_eq {χ₁ χ₂ : Kˣ →* ℂˣ} {f : GL (Fin 2) K → ℂ} (hf : f ∈ principalSeriesSpace K χ₁ χ₂)
    (m : ℤ) (F : K × K × K × K → ℂ) (s : ℂ) (p : K × K × K × K) :
    (plRegion m).indicator (fun p => F p * psiFn f s p) p = psiReg χ₁ χ₂ m F f s p := by
  unfold psiReg
  by_cases h : p ∈ plRegion m
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, psi_fn_eq hf s h.1]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]

/-- The function $(a, b, t, d) \mapsto \mathbf{1}_{\varpi^m \mathcal{O}_K}(t) F(a, b, a t, d + t b) f(n^-(t))$. -/
noncomputable def psiSub (m : ℤ) (F : K × K × K × K → ℂ) (f : GL (Fin 2) K → ℂ)
    (p : K × K × K × K) : ℂ :=
  plSub m F p * f (GL2.lowerUnip p.2.2.1)

/-- The function `psiSub m F f` is locally constant. -/
theorem psi_isLocallyConstant_sub {χ₁ χ₂ : Kˣ →* ℂˣ} {f : GL (Fin 2) K → ℂ}
    (hf : f ∈ principalSeriesSpace K χ₁ χ₂) (m : ℤ) {F : K × K × K × K → ℂ}
    (hF : IsLocallyConstant F) : IsLocallyConstant (psiSub m F f) :=
  (pl_isLocallyConstant_sub m hF).mul
    ((psi_isLocallyConstant_lower hf).comp_continuous continuous_snd.snd.fst)

/-- For $m \ge 0$, the function `psiSub m F f` has compact support. -/
theorem psi_hasCompactSupport_sub {m : ℤ} (hm : 0 ≤ m) {F : K × K × K × K → ℂ}
    (hFs : HasCompactSupport F) (f : GL (Fin 2) K → ℂ) : HasCompactSupport (psiSub m F f) :=
  (pl_hasCompactSupport_sub hm hFs).mul_right

variable [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]

/-- **The substitution on the region.** For fixed $a, b$, the substitution $c = a t$ and $d \mapsto d + t b$ gives $\int \int$ `psiReg` $= \int \int G(a, b, t, d) \chi_2(a) |a|^{s - 1} \chi_1(d) |d|^{s - 1}$ with $G$ = `psiSub m F f`. -/
theorem psi_region_iter (χ₁ χ₂ : Kˣ →* ℂˣ) (m : ℤ) (F : K × K × K × K → ℂ) (f : GL (Fin 2) K → ℂ)
    (s : ℂ) (a b : K) :
    ∫ c, ∫ d, psiReg χ₁ χ₂ m F f s (a, b, c, d) ∂μ ∂μ =
      ∫ t, ∫ d, psiSub m F f (a, b, t, d) * zetaFn χ₂ s a * zetaFn χ₁ s d ∂μ ∂μ := by
  by_cases ha : a = 0
  · subst ha
    have h1 : ∀ c d : K, psiReg χ₁ χ₂ m F f s ((0 : K), b, c, d) = 0 := fun c d =>
      Set.indicator_of_notMem (fun h => by simp only [plRegion, Set.mem_ofPred_eq] at h; exact h.1 rfl) _
    simp [h1, zetaFn_zero]
  have hreg : ∀ t d, psiReg χ₁ χ₂ m F f s (a, b, a * t, d) =
      (ordBall K m).indicator 1 t * F (a, b, a * t, d) * f (GL2.lowerUnip t) *
        zetaFn χ₁ s (d - t * b) * zetaFn χ₂ (s - 1) a := by
    intro t d
    have ht' : a * t * a⁻¹ = t := by field_simp
    have hd' : plDet (a, b, a * t, d) * a⁻¹ = d - t * b := by
      rw [plDet]
      simp only
      field_simp
    by_cases ht : t ∈ ordBall K m
    · rw [psiReg, Set.indicator_of_mem (show (a, b, a * t, d) ∈ plRegion m from
        ⟨ha, by simpa [ht'] using ht⟩), Set.indicator_of_mem ht, Pi.one_apply, one_mul]
      simp only
      rw [ht', hd']
      ring
    · rw [psiReg, Set.indicator_of_notMem (fun h => ht (by simpa [ht'] using h.2)),
        Set.indicator_of_notMem ht]
      simp
  have h1 := integral_comp_mul_left μ ha (fun c => ∫ d, psiReg χ₁ χ₂ m F f s (a, b, c, d) ∂μ)
  have hq : (0 : ℝ) < residueCard K := by exact_mod_cast residueCard_pos'
  have h1' : ∫ c, ∫ d, psiReg χ₁ χ₂ m F f s (a, b, c, d) ∂μ ∂μ =
      ((residueCard K : ℝ) ^ (-ord K a)) • ∫ t, ∫ d, psiReg χ₁ χ₂ m F f s (a, b, a * t, d) ∂μ ∂μ := by
    rw [h1, smul_smul, ← zpow_add₀ hq.ne', neg_add_cancel, zpow_zero, one_smul]
  have h2 : ∀ t, ∫ d, psiReg χ₁ χ₂ m F f s (a, b, a * t, d) ∂μ =
      ∫ d, (ordBall K m).indicator 1 t * F (a, b, a * t, d + t * b) * f (GL2.lowerUnip t) *
        zetaFn χ₁ s d * zetaFn χ₂ (s - 1) a ∂μ := by
    intro t
    simp_rw [hreg]
    rw [← integral_add_right_eq_self _ (t * b)]
    simp only [add_sub_cancel_right]
  rw [h1']
  simp_rw [h2]
  rw [← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun d => ?_)
  have e := psi_abs_zetaFn χ₂ ha s
  simp only [psiSub, plSub, Complex.real_smul]
  linear_combination ((ordBall K m).indicator 1 t * F (a, b, a * t, d + t * b) *
    f (GL2.lowerUnip t) * zetaFn χ₁ s d) * e

omit [μ.IsAddHaarMeasure] in
/-- **Integrability on the region.** For $m \ge 0$ and $\mathrm{Re}(s)$ large, the function `psiReg χ₁ χ₂ m F f s` is integrable on $K^4$: on the region it is bounded, and it is zero outside a box. -/
theorem psi_integrable_reg {χ₁ χ₂ : Kˣ →* ℂˣ} (hχ₁ : IsSmoothChar K χ₁) (hχ₂ : IsSmoothChar K χ₂)
    {s : ℂ} (hs₁ : ‖zetaRatio χ₁ s‖ ≤ 1) (hs₂ : ‖zetaRatio χ₂ (s - 1)‖ ≤ 1)
    {f : GL (Fin 2) K → ℂ} (hf : f ∈ principalSeriesSpace K χ₁ χ₂) {F : K × K × K × K → ℂ}
    (hF : IsLocallyConstant F) (hFs : HasCompactSupport F) {m : ℤ} (hm : 0 ≤ m)
    [IsFiniteMeasureOnCompacts (plProd μ)] :
    Integrable (psiReg χ₁ χ₂ m F f s) (plProd μ) := by
  obtain ⟨M, -, hF0⟩ := pl_exists_zero_outside hFs
  obtain ⟨CF, hCF⟩ := hF.continuous.bounded_above_of_compact_support hFs
  obtain ⟨Cf, hCf⟩ := (isCompact_ordBall (K := K) 0).exists_bound_of_continuousOn
    (psi_isLocallyConstant_lower hf).continuous.continuousOn
  obtain ⟨D₁, hD₁⟩ := pl_exists_bound_zetaFn χ₁ hχ₁ hs₁ M
  obtain ⟨D₂, hD₂⟩ := pl_exists_bound_zetaFn χ₂ hχ₂ hs₂ M
  have hsupp : Function.support (psiReg χ₁ χ₂ m F f s) ⊆ plBox M := by
    intro p hp
    by_contra h
    refine hp ?_
    unfold psiReg
    by_cases hr : p ∈ plRegion m
    · rw [Set.indicator_of_mem hr, hF0 p h, zero_mul]
    · rw [Set.indicator_of_notMem hr]
  have hmeas : Measurable (psiReg χ₁ χ₂ m F f s) := by
    unfold psiReg
    refine Measurable.indicator ?_ (pl_measurableSet_region m)
    have m1 : Measurable fun p : K × K × K × K => f (GL2.lowerUnip (p.2.2.1 * p.1⁻¹)) :=
      (psi_isLocallyConstant_lower hf).continuous.measurable.comp
        (measurable_snd.snd.fst.mul measurable_fst.inv)
    have m2 : Measurable fun p : K × K × K × K => zetaFn χ₁ s (plDet p * p.1⁻¹) :=
      (pl_measurable_zetaFn χ₁ hχ₁ s).comp (pl_continuous_det.measurable.mul measurable_fst.inv)
    have m3 : Measurable fun p : K × K × K × K => zetaFn χ₂ (s - 1) p.1 :=
      (pl_measurable_zetaFn χ₂ hχ₂ (s - 1)).comp measurable_fst
    exact hF.continuous.measurable.mul ((m1.mul m2).mul m3)
  refine (integrableOn_iff_integrable_of_support_subset hsupp).1 ?_
  refine Measure.integrableOn_of_bounded (M := max CF 0 * (max Cf 0 * max D₁ 0 * max D₂ 0))
    (pl_isCompact_box M).measure_lt_top.ne hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' (pl_isOpen_box M).measurableSet).2 (Eventually.of_forall fun p hp => ?_)
  have hB : 0 ≤ max CF 0 * (max Cf 0 * max D₁ 0 * max D₂ 0) := by positivity
  unfold psiReg
  by_cases hr : p ∈ plRegion m
  · rw [Set.indicator_of_mem hr]
    have hp' := pl_mem_box.1 hp
    have ht : p.2.2.1 * p.1⁻¹ ∈ ordBall K 0 := ordBall_anti hm hr.2
    have hdet : plDet p * p.1⁻¹ = p.2.2.2 - p.2.2.1 * p.1⁻¹ * p.2.1 := by
      have := hr.1
      rw [plDet]
      field_simp
    have hd : plDet p * p.1⁻¹ ∈ ordBall K M := by
      rw [hdet, sub_eq_add_neg]
      have h3 : p.2.2.1 * p.1⁻¹ * p.2.1 ∈ ordBall K M := by
        simpa using mul_mem_ordBall_add ht hp'.2.1
      exact add_mem_ordBall hp'.2.2.2 (neg_mem_ordBall h3)
    have e1 : ‖F p‖ ≤ max CF 0 := (hCF p).trans (le_max_left _ _)
    have e2 : ‖f (GL2.lowerUnip (p.2.2.1 * p.1⁻¹))‖ ≤ max Cf 0 := (hCf _ ht).trans (le_max_left _ _)
    have e3 : ‖zetaFn χ₁ s (plDet p * p.1⁻¹)‖ ≤ max D₁ 0 := (hD₁ _ hd).trans (le_max_left _ _)
    have e4 : ‖zetaFn χ₂ (s - 1) p.1‖ ≤ max D₂ 0 := (hD₂ _ hp'.1).trans (le_max_left _ _)
    rw [norm_mul, norm_mul, norm_mul]
    gcongr
  · rw [Set.indicator_of_notMem hr, norm_zero]
    exact hB

/-- **The region integral.** For $m \ge 0$ and $\mathrm{Re}(s)$ large, the integral of `psiReg χ₁ χ₂ m F f s` is the integral of `psiSub m F f` against $\chi_2(a) |a|^{s - 1} \chi_1(d) |d|^{s - 1}$. -/
theorem psi_region_eq {χ₁ χ₂ : Kˣ →* ℂˣ} (hχ₁ : IsSmoothChar K χ₁) (hχ₂ : IsSmoothChar K χ₂)
    {s : ℂ} (hs₁ : ‖zetaRatio χ₁ s‖ ≤ 1) (hs₂ : ‖zetaRatio χ₂ (s - 1)‖ ≤ 1)
    {f : GL (Fin 2) K → ℂ} (hf : f ∈ principalSeriesSpace K χ₁ χ₂) {F : K × K × K × K → ℂ}
    (hF : IsLocallyConstant F) (hFs : HasCompactSupport F) {m : ℤ} (hm : 0 ≤ m)
    (hR : Integrable (fun p => psiSub m F f p * zetaFn χ₂ s p.1 * zetaFn χ₁ s p.2.2.2)
      (plProd μ)) :
    ∫ p, psiReg χ₁ χ₂ m F f s p ∂(plProd μ) =
      ∫ p, psiSub m F f p * zetaFn χ₂ s p.1 * zetaFn χ₁ s p.2.2.2 ∂(plProd μ) := by
  rw [pl_integral_four μ (psi_integrable_reg μ hχ₁ hχ₂ hs₁ hs₂ hf hF hFs hm), pl_integral_four μ hR]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  exact psi_region_iter μ χ₁ χ₂ m F f s a b

end Region

section Rhs

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure] [μ.Regular]

omit [μ.Regular] in
/-- **The integral after the substitution, for two characters.** For a locally constant $G$ with compact support on $K^4$ there are $N$ and a finite set $T$ such that $\int G(a, b, t, d) \chi_2(a) |a|^{s - 1} \chi_1(d) |d|^{s - 1}$ is a finite sum of products of one-variable zeta integrals of ball indicators and volumes of balls. -/
theorem psi_rhs {χ₁ χ₂ : Kˣ →* ℂˣ} (hχ₁ : IsSmoothChar K χ₁) (hχ₂ : IsSmoothChar K χ₂)
    {G : K × K × K × K → ℂ} (hG : IsLocallyConstant G) (hGs : HasCompactSupport G) :
    ∃ (N : ℤ) (T : Finset K), ∀ s : ℂ, ‖zetaRatio χ₁ s‖ ≤ 1 → ‖zetaRatio χ₂ s‖ ≤ 1 →
      Integrable (fun p => G p * zetaFn χ₂ s p.1 * zetaFn χ₁ s p.2.2.2) (plProd μ) ∧
      ∫ p, G p * zetaFn χ₂ s p.1 * zetaFn χ₁ s p.2.2.2 ∂(plProd μ) =
        ∑ r ∈ T ×ˢ T ×ˢ T ×ˢ T, G r * (zeta χ₂ μ (ballIndicator r.1 N) s *
          ((∫ x, ballIndicator r.2.1 N x ∂μ) * ((∫ x, ballIndicator r.2.2.1 N x ∂μ) *
            zeta χ₁ μ (ballIndicator r.2.2.2 N) s))) := by
  obtain ⟨N, T, hdec⟩ := pl_exists_eq_sum hG hGs
  refine ⟨N, T, fun s hs hs' => ?_⟩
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
      (pl_integrable_ballIndicator_zetaFn μ χ₂ hχ₂ hs' r.1 N)
      (pl_integrable_ballIndicator μ r.2.1 N) (pl_integrable_ballIndicator μ r.2.2.1 N)
      (pl_integrable_ballIndicator_zetaFn μ χ₁ hχ₁ hs r.2.2.2 N)
  rw [hpt]
  refine ⟨integrable_finsetSum _ fun r _ => (hint r).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun r _ => (hint r).const_mul _]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_const_mul, pl_integral_prod4 μ (fun x => ballIndicator r.1 N x * zetaFn χ₂ s x)
    (ballIndicator r.2.1 N) (ballIndicator r.2.2.1 N)
    (fun x => ballIndicator r.2.2.2 N x * zetaFn χ₁ s x)]
  rfl

/-- The bound $\max(s_0(\chi_1), s_0(\chi_2) + 1)$ for the zeta integrals of the principal series. -/
noncomputable def psiBound (χ₁ χ₂ : Kˣ →* ℂˣ) : ℝ :=
  max (zetaBound χ₁) (zetaBound χ₂ + 1)

omit [MeasurableSpace K] [BorelSpace K] in
/-- For $\mathrm{Re}(s) > $ `psiBound χ₁ χ₂`, the numbers $|\chi_1(\varpi) q^{1 - s}|$, $|\chi_2(\varpi) q^{1 - s}|$ and $|\chi_2(\varpi) q^{2 - s}|$ are at most $1$. -/
theorem psi_norm_le_of_bound (χ₁ χ₂ : Kˣ →* ℂˣ) {s : ℂ} (hs : psiBound χ₁ χ₂ < s.re) :
    ‖zetaRatio χ₁ s‖ ≤ 1 ∧ ‖zetaRatio χ₂ s‖ ≤ 1 ∧ ‖zetaRatio χ₂ (s - 1)‖ ≤ 1 := by
  have h1 := le_max_left (zetaBound χ₁) (zetaBound χ₂ + 1)
  have h2 := le_max_right (zetaBound χ₁) (zetaBound χ₂ + 1)
  rw [psiBound] at hs
  refine ⟨norm_zetaRatio_le χ₁ (by linarith), norm_zetaRatio_le χ₂ (by linarith),
    norm_zetaRatio_le χ₂ ?_⟩
  rw [Complex.sub_re, Complex.one_re]
  linarith

/-- For a locally constant $G$ with compact support on $K^4$, the integral of $G(a, b, t, d) \chi_2(a) |a|^{s - 1} \chi_1(d) |d|^{s - 1}$ is good for $L(s, \chi_1) L(s, \chi_2)$. -/
theorem psi_good_rhs {χ₁ χ₂ : Kˣ →* ℂˣ} (hχ₁ : IsSmoothChar K χ₁) (hχ₂ : IsSmoothChar K χ₂)
    {G : K × K × K × K → ℂ} (hG : IsLocallyConstant G) (hGs : HasCompactSupport G) :
    PlGood K (fun s => charLFactor K (unif K) χ₁ s * charLFactor K (unif K) χ₂ s)
      fun s => ∫ p, G p * zetaFn χ₂ s p.1 * zetaFn χ₁ s p.2.2.2 ∂(plProd μ) := by
  obtain ⟨N, T, h⟩ := psi_rhs μ hχ₁ hχ₂ hG hGs
  have hb : ∀ b : K, IsLocallyConstant (ballIndicator b N) ∧ HasCompactSupport (ballIndicator b N) :=
    fun b => ⟨isLocallyConstant_ballIndicator b N, hasCompactSupport_ballIndicator b N⟩
  refine pl_good_of_eq (pl_good_congr (pl_good_sum (T ×ˢ T ×ˢ T ×ˢ T) fun r _ =>
    pl_good_const_mul (G r) (pl_good_mul (pl_good_zeta μ χ₂ hχ₂ (hb r.1).1 (hb r.1).2)
      (pl_good_const_mul (∫ x, ballIndicator r.2.1 N x ∂μ)
        (pl_good_const_mul (∫ x, ballIndicator r.2.2.1 N x ∂μ) (pl_good_zeta μ χ₁ hχ₁ (hb r.2.2.2).1
        (hb r.2.2.2).2))))) (fun s => mul_comm _ _)) (psiBound χ₁ χ₂) fun s hs => ?_
  obtain ⟨h1, h2, -⟩ := psi_norm_le_of_bound χ₁ χ₂ hs
  exact (h s h1 h2).2

end Rhs

section Split

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The function $g \mapsto f(g w)$ is in the principal series if $f$ is. -/
theorem psi_mem_w {χ₁ χ₂ : Kˣ →* ℂˣ} {f : GL (Fin 2) K → ℂ} (hf : f ∈ principalSeriesSpace K χ₁ χ₂) :
    (fun g => f (g * psiW)) ∈ principalSeriesSpace K χ₁ χ₂ :=
  principalSeriesSpace_stable K χ₁ χ₂ psiW hf

variable [MeasurableSpace K] [BorelSpace K]

omit [BorelSpace K] in
/-- **The two regions for a general integrand.** If $H(a, b, c, d) = 0$ for $a = c = 0$, then $H$ is the sum of its restrictions to the region `plRegion 0` and to the image of `plRegion 1` under the exchange of the rows. -/
theorem psi_split_pt (H : K × K × K × K → ℂ) (hH : ∀ p : K × K × K × K, p.1 = 0 → p.2.2.1 = 0 → H p = 0)
    (p : K × K × K × K) :
    H p = (plRegion 0).indicator H p + (plSwap ⁻¹' plRegion 1).indicator H p := by
  obtain ⟨a, b, c, d⟩ := p
  by_cases ha : a = 0
  · have h0 : (a, b, c, d) ∉ plRegion (K := K) 0 := fun h => h.1 ha
    rw [Set.indicator_of_notMem h0, zero_add]
    by_cases hc : c = 0
    · have h1 : (a, b, c, d) ∉ plSwap ⁻¹' plRegion (K := K) 1 := fun h => h.1 hc
      rw [Set.indicator_of_notMem h1]
      exact hH _ ha hc
    · have h1 : (a, b, c, d) ∈ plSwap ⁻¹' plRegion (K := K) 1 :=
        ⟨hc, by simpa [pl_swap_apply, ha] using zero_mem_ordBall (K := K) 1⟩
      rw [Set.indicator_of_mem h1]
  by_cases hc : c = 0
  · have h0 : (a, b, c, d) ∈ plRegion (K := K) 0 :=
      ⟨ha, by simpa [hc] using zero_mem_ordBall (K := K) 0⟩
    have h1 : (a, b, c, d) ∉ plSwap ⁻¹' plRegion (K := K) 1 := fun h => h.1 hc
    rw [Set.indicator_of_mem h0, Set.indicator_of_notMem h1, add_zero]
  have hx : c * a⁻¹ ≠ 0 := mul_ne_zero hc (inv_ne_zero ha)
  have hx' : a * c⁻¹ ≠ 0 := mul_ne_zero ha (inv_ne_zero hc)
  have ho : ord K (a * c⁻¹) = -ord K (c * a⁻¹) := by
    rw [ord_mul ha (inv_ne_zero hc), ord_mul hc (inv_ne_zero ha), ord_inv ha, ord_inv hc]
    ring
  by_cases h : 0 ≤ ord K (c * a⁻¹)
  · have h0 : (a, b, c, d) ∈ plRegion (K := K) 0 := ⟨ha, (mem_ordBall_of_ne_zero hx).2 h⟩
    have h1 : (a, b, c, d) ∉ plSwap ⁻¹' plRegion (K := K) 1 := by
      intro h1
      have := (mem_ordBall_of_ne_zero hx').1 h1.2
      omega
    rw [Set.indicator_of_mem h0, Set.indicator_of_notMem h1, add_zero]
  · have h0 : (a, b, c, d) ∉ plRegion (K := K) 0 := fun h0 =>
      h ((mem_ordBall_of_ne_zero hx).1 h0.2)
    have h1 : (a, b, c, d) ∈ plSwap ⁻¹' plRegion (K := K) 1 :=
      ⟨hc, (mem_ordBall_of_ne_zero hx').2 (by omega)⟩
    rw [Set.indicator_of_notMem h0, Set.indicator_of_mem h1, zero_add]

omit [MeasurableSpace K] [BorelSpace K] in
/-- The integrand $F \cdot$ `psiFn f s` is zero at the points with $a = c = 0$. -/
theorem psi_fn_zero_zero (F : K × K × K × K → ℂ) (f : GL (Fin 2) K → ℂ) (s : ℂ)
    (p : K × K × K × K) (ha : p.1 = 0) (hc : p.2.2.1 = 0) : F p * psiFn f s p = 0 := by
  have hD : ((psiE K).symm p).det = 0 := by
    rw [psi_det_symm, plDet, ha, hc]
    ring
  rw [psiFn, psi_mat_of_det s hD, mul_zero]

omit [BorelSpace K] in
/-- On the image of `plRegion 1` under the exchange of the rows, $F \cdot$ `psiFn f s` is `psiReg` of $F \circ$ `plSwap` and $g \mapsto f(g w)$ at the exchanged point. -/
theorem psi_swap_reg_eq {χ₁ χ₂ : Kˣ →* ℂˣ} {f : GL (Fin 2) K → ℂ}
    (hf : f ∈ principalSeriesSpace K χ₁ χ₂) (F : K × K × K × K → ℂ) (s : ℂ) (p : K × K × K × K) :
    (plSwap ⁻¹' plRegion 1).indicator (fun p => F p * psiFn f s p) p =
      psiReg χ₁ χ₂ 1 (fun q => F (plSwap q)) (fun g => f (g * psiW)) s (plSwap p) := by
  rw [← psi_reg_eq (psi_mem_w hf) 1 _ s (plSwap p)]
  by_cases h : plSwap p ∈ plRegion (K := K) 1
  · rw [Set.indicator_of_mem (show p ∈ plSwap ⁻¹' plRegion 1 from h), Set.indicator_of_mem h]
    rw [← psi_fn_swap f s (plSwap p)]
    rfl
  · rw [Set.indicator_of_notMem (show p ∉ plSwap ⁻¹' plRegion 1 from h), Set.indicator_of_notMem h]

variable (μ : Measure K) [μ.IsAddHaarMeasure]

omit [μ.IsAddHaarMeasure] in
/-- **The split of the integral.** For $\mathrm{Re}(s)$ large, $\int F \cdot$ `psiFn f s` is the integral of `psiReg` over `plRegion 0` plus the integral of `psiReg` for $F \circ$ `plSwap` and $g \mapsto f(g w)$ over `plRegion 1`. -/
theorem psi_split {χ₁ χ₂ : Kˣ →* ℂˣ} (hχ₁ : IsSmoothChar K χ₁) (hχ₂ : IsSmoothChar K χ₂)
    {s : ℂ} (hs₁ : ‖zetaRatio χ₁ s‖ ≤ 1) (hs₂ : ‖zetaRatio χ₂ (s - 1)‖ ≤ 1)
    {f : GL (Fin 2) K → ℂ} (hf : f ∈ principalSeriesSpace K χ₁ χ₂) {F : K × K × K × K → ℂ}
    (hF : IsLocallyConstant F) (hFs : HasCompactSupport F) [μ.IsAddHaarMeasure] :
    ∫ p, F p * psiFn f s p ∂(plProd μ) =
      ∫ p, psiReg χ₁ χ₂ 0 F f s p ∂(plProd μ) +
        ∫ p, psiReg χ₁ χ₂ 1 (fun q => F (plSwap q)) (fun g => f (g * psiW)) s p ∂(plProd μ) := by
  have hFσ : IsLocallyConstant fun p => F (plSwap p) := hF.comp_continuous pl_continuous_swap
  have hFσs := pl_hasCompactSupport_swap hFs
  have hI0 := psi_integrable_reg μ hχ₁ hχ₂ hs₁ hs₂ hf hF hFs le_rfl
  have hI1 := psi_integrable_reg μ hχ₁ hχ₂ hs₁ hs₂ (psi_mem_w hf) hFσ hFσs zero_le_one
  have e0 : (plRegion 0).indicator (fun p => F p * psiFn f s p) =
      psiReg χ₁ χ₂ 0 F f s := funext (psi_reg_eq hf 0 F s)
  have e1 : (plSwap ⁻¹' plRegion 1).indicator (fun p => F p * psiFn f s p) =
      fun p => psiReg χ₁ χ₂ 1 (fun q => F (plSwap q)) (fun g => f (g * psiW)) s (plSwap p) :=
    funext (psi_swap_reg_eq hf F s)
  have hI1' : Integrable (fun p => psiReg χ₁ χ₂ 1 (fun q => F (plSwap q)) (fun g => f (g * psiW)) s
      (plSwap p)) (plProd μ) := (pl_measurePreserving_swap μ).integrable_comp_of_integrable hI1
  rw [integral_congr_ae (μ := plProd μ) (Eventually.of_forall
    (psi_split_pt (fun p => F p * psiFn f s p) (psi_fn_zero_zero F f s)))]
  rw [integral_add (by rw [e0]; exact hI0) (by rw [e1]; exact hI1'), e0, e1]
  congr 1
  exact (pl_measurePreserving_swap μ).integral_comp' (fun p =>
    psiReg χ₁ χ₂ 1 (fun q => F (plSwap q)) (fun g => f (g * psiW)) s p)

end Split

section Good

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure] [μ.Regular]

/-- **The zeta integral of a function of the principal series on $K^4$.** Let $f$ be in the principal series of $(\chi_1, \chi_2)$ and let $F$ be locally constant with compact support on $K^4$. Then $\int F(p) f(x) |\det x|^{s - 3/2} \, dp$, where $x$ is the matrix with the coordinates $p$, is good for $L(s, \chi_1) L(s, \chi_2)$. -/
theorem psi_good_four {χ₁ χ₂ : Kˣ →* ℂˣ} (hχ₁ : IsSmoothChar K χ₁) (hχ₂ : IsSmoothChar K χ₂)
    {f : GL (Fin 2) K → ℂ} (hf : f ∈ principalSeriesSpace K χ₁ χ₂) {F : K × K × K × K → ℂ}
    (hF : IsLocallyConstant F) (hFs : HasCompactSupport F) :
    PlGood K (fun s => charLFactor K (unif K) χ₁ s * charLFactor K (unif K) χ₂ s)
      fun s => ∫ p, F p * psiFn f s p ∂(plProd μ) := by
  have hFσ : IsLocallyConstant fun p => F (plSwap p) := hF.comp_continuous pl_continuous_swap
  have hFσs := pl_hasCompactSupport_swap hFs
  have hf' := psi_mem_w hf
  have hG0 := psi_isLocallyConstant_sub hf 0 hF
  have hG0s := psi_hasCompactSupport_sub le_rfl hFs f
  have hG1 := psi_isLocallyConstant_sub hf' 1 hFσ
  have hG1s := psi_hasCompactSupport_sub zero_le_one hFσs (fun g => f (g * psiW))
  obtain ⟨N0, T0, h0⟩ := psi_rhs μ hχ₁ hχ₂ hG0 hG0s
  obtain ⟨N1, T1, h1⟩ := psi_rhs μ hχ₁ hχ₂ hG1 hG1s
  refine pl_good_of_eq (pl_good_add (psi_good_rhs μ hχ₁ hχ₂ hG0 hG0s)
    (psi_good_rhs μ hχ₁ hχ₂ hG1 hG1s)) (psiBound χ₁ χ₂) fun s hs => ?_
  obtain ⟨hs1, hs2, hs3⟩ := psi_norm_le_of_bound χ₁ χ₂ hs
  rw [psi_split μ hχ₁ hχ₂ hs1 hs3 hf hF hFs,
    psi_region_eq μ hχ₁ hχ₂ hs1 hs3 hf hF hFs le_rfl (h0 s hs1 hs2).1,
    psi_region_eq μ hχ₁ hχ₂ hs1 hs3 hf' hFσ hFσs zero_le_one (h1 s hs1 hs2).1]

end Good

section Matrix

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The Haar measure of $M_2(K)$ in the coordinates `psiE`.** There is $c > 0$ with $\int_{M_2(K)} f \, dx = c \int_{K^4} f \circ e^{-1} \, d\mu^{\otimes 4}$, where $e$ is `psiE`. -/
theorem psi_exists_scalar [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ f : Matrix (Fin 2) (Fin 2) K → ℂ,
      (letI := matrixBorel K 2; ∫ x, f x ∂(matrixHaar K 2)) =
        (c : ℂ) * ∫ p, f ((psiE K).symm p) ∂(plProd μ) := by
  let := matrixBorel K 2
  have : BorelSpace (Matrix (Fin 2) (Fin 2) K) := ⟨rfl⟩
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → K))
  have : (matrixHaar K 2).IsAddHaarMeasure := by
    unfold matrixHaar
    infer_instance
  set ν := Measure.map (psiE K) (matrixHaar K 2)
  have : ν.IsAddHaarMeasure := (psiEAdd K).isAddHaarMeasure_map (matrixHaar K 2)
    (psiE K).continuous (psiE K).symm.continuous
  have hν := Measure.isAddLeftInvariant_eq_smul ν (plProd μ)
  refine ⟨(ν.addHaarScalarFactor (plProd μ) : ℝ),
    NNReal.coe_pos.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _), fun f => ?_⟩
  have h1 : ∫ x, f x ∂(matrixHaar K 2) = ∫ p, f ((psiE K).symm p) ∂ν := by
    rw [(psiE K).measurableEmbedding.integral_map]
    simp
  have h2 := congrArg (fun m : Measure (K × K × K × K) => ∫ p, f ((psiE K).symm p) ∂m) hν
  rw [h1, h2, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]

/-- **The zeta integral of a function of the principal series.** Let $f$ be in the principal series of $(\chi_1, \chi_2)$ and let $\Phi$ be a Schwartz-Bruhat function on $M_2(K)$. Then $\int_{M_2(K)} \Phi(x) f(x) |\det x|^{s - 3/2} \, dx$ is $A(X) X^{-k} L(s, \chi_1) L(s, \chi_2)$ for $\mathrm{Re}(s)$ large. -/
theorem psi_good_mat {χ₁ χ₂ : Kˣ →* ℂˣ} (hχ₁ : IsSmoothChar K χ₁) (hχ₂ : IsSmoothChar K χ₂)
    {f : GL (Fin 2) K → ℂ} (hf : f ∈ principalSeriesSpace K χ₁ χ₂)
    {Φ : Matrix (Fin 2) (Fin 2) K → ℂ} (hΦ : IsSchwartzBruhat K Φ) :
    PlGood K (fun s => charLFactor K (unif K) χ₁ s * charLFactor K (unif K) χ₂ s)
      fun s => letI := matrixBorel K 2; ∫ x, Φ x * psiMat f s x ∂(matrixHaar K 2) := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  obtain ⟨c, -, hcJ⟩ := psi_exists_scalar (K := K) (Measure.addHaar : Measure K)
  refine pl_good_of_eq (pl_good_const_mul (c : ℂ) (psi_good_four Measure.addHaar hχ₁ hχ₂ hf
    (hΦ.1.comp_continuous (psiE K).symm.continuous) (hΦ.2.comp_homeomorph (psiE K).symm)))
      0 fun s _ => ?_
  rw [hcJ]
  rfl

/-- The function $X \mapsto L(s, \chi)$ is $P(X)^{-1}$ with $X = q^{-s}$ and $P(0) = 1$. -/
theorem psi_exists_poly (χ : Kˣ →* ℂˣ) :
    ∃ P : Polynomial ℂ, P.coeff 0 = 1 ∧
      ∀ s, charLFactor K (unif K) χ s = (P.eval ((residueCard K : ℂ) ^ (-s)))⁻¹ := by
  classical
  by_cases hunr : ∀ x : Kˣ, normAbs K x = 1 → χ x = 1
  · refine ⟨1 - Polynomial.C (χ (unif K) : ℂ) * Polynomial.X, by simp, fun s => ?_⟩
    unfold charLFactor
    rw [ite_eq_left hunr]
    simp
  · refine ⟨1, by simp, fun s => ?_⟩
    unfold charLFactor
    rw [ite_eq_right hunr]
    simp

end Matrix

section Reduction

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The zeta integrals of the principal series as integrals of its functions** (Godement and Jacquet, LNM 260, Section 3; Bushnell and Henniart, Chapter 1, Section 3.5, and Chapter 6, Section 26; Jacquet and Langlands, LNM 114, Section 3). Let $\Phi$ be a Schwartz-Bruhat function on $M_2(K)$, $v$ a function in the principal series of $(\chi_1, \chi_2)$ and $\lambda$ a smooth linear form. Then for $\mathrm{Re}(s)$ large the zeta integral $Z(\Phi, s, \lambda(\pi(\cdot) v))$ is a finite sum $\sum_i c_i \int \Psi_i(x) v(x) |\det x|^{s - 3/2} \, dx$ with Schwartz-Bruhat functions $\Psi_i$. Proof: by the duality of induced representations, $\lambda(w) = \int_{GL_2(\mathcal{O}_K)} \varphi(k) w(k) \, dk$ for a function $\varphi$ in the principal series of $(\chi_1^{-1}, \chi_2^{-1})$. Then $Z = \int \varphi(k) \int \Phi(k^{-1} x) v(x) |\det x|^{s - 3/2} \, dx \, dk$, and the integral over $k$ is a finite sum since $\varphi$ and $k \mapsto \Phi(k^{-1} \cdot)$ are locally constant. -/
def PSZetaCoeffSpan : Prop :=
  ∀ (χ₁ χ₂ : Kˣ →* ℂˣ), IsSmoothChar K χ₁ → IsSmoothChar K χ₂ →
    ∀ (Φ : Matrix (Fin 2) (Fin 2) K → ℂ) (v : (principalSeries K χ₁ χ₂).V)
      (l : smoothVectors (principalSeries K χ₁ χ₂).ρ.dual), IsSchwartzBruhat K Φ →
      ∃ (j : ℕ) (c : Fin j → ℂ) (Ψ : Fin j → Matrix (Fin 2) (Fin 2) K → ℂ) (s₀ : ℝ),
        (∀ i, IsSchwartzBruhat K (Ψ i)) ∧ ∀ s : ℂ, s₀ < s.re →
          gjZeta K (principalSeries K χ₁ χ₂) Φ v l s = ∑ i, c i *
            (letI := matrixBorel K 2
              ∫ x, Ψ i x * psiMat v.1 s x ∂(matrixHaar K 2))

/-- **The integrals of the functions of the principal series are zeta integrals** (Godement and Jacquet, LNM 260, Section 3; Bushnell and Henniart, Chapter 6, Section 26). Let $\Phi$ be a Schwartz-Bruhat function on $M_2(K)$ and $v$ a function in the principal series of $(\chi_1, \chi_2)$. Then there is a smooth linear form $\lambda$ such that $Z(\Phi, s, \lambda(\pi(\cdot) v)) = \int \Phi(x) v(x) |\det x|^{s - 3/2} \, dx$ for $\mathrm{Re}(s)$ large. Proof: take an open compact subgroup $U$ of $GL_2(\mathcal{O}_K)$ with $\Phi(u x) = \Phi(x)$ for $u \in U$, and let $\lambda(w)$ be the mean of $w$ over $U$. -/
def PSZetaRealize : Prop :=
  ∀ (χ₁ χ₂ : Kˣ →* ℂˣ), IsSmoothChar K χ₁ → IsSmoothChar K χ₂ →
    ∀ (Φ : Matrix (Fin 2) (Fin 2) K → ℂ) (v : (principalSeries K χ₁ χ₂).V), IsSchwartzBruhat K Φ →
      ∃ (l : smoothVectors (principalSeries K χ₁ χ₂).ρ.dual) (s₀ : ℝ), ∀ s : ℂ, s₀ < s.re →
        gjZeta K (principalSeries K χ₁ χ₂) Φ v l s =
          (letI := matrixBorel K 2
            ∫ x, Φ x * psiMat v.1 s x ∂(matrixHaar K 2))

/-- **The integrals of the principal series give $L(s, \chi_1) L(s, \chi_2)$** (Godement and Jacquet, LNM 260, Section 3; Jacquet and Langlands, LNM 114, Section 3). There are Schwartz-Bruhat functions $\Phi_i$, functions $v_i$ in the principal series of $(\chi_1, \chi_2)$ and Laurent polynomials $A_i(X) X^{-k}$ in $X = q^{-s}$ such that $L(s, \chi_1) L(s, \chi_2) = \sum_i A_i(X) X^{-k} \int \Phi_i(x) v_i(x) |\det x|^{s - 3/2} \, dx$ for $\mathrm{Re}(s)$ large. Proof: take $v$ supported on $B \cdot n^-(\varpi^n \mathcal{O}_K)$ with $v(n^-(t)) = 1$ there, and $\Phi$ a product of ball indicators in the coordinates of `Langlands.LocalGL2.psi_fn_eq`. Then the integral is a product of two Tate zeta integrals, which give $L(s, \chi_1)$ and $L(s, \chi_2)$ up to a nonzero constant. -/
def PSZetaGenerates : Prop :=
  ∀ (χ₁ χ₂ : Kˣ →* ℂˣ), IsSmoothChar K χ₁ → IsSmoothChar K χ₂ →
    ∃ (j : ℕ) (Φ : Fin j → Matrix (Fin 2) (Fin 2) K → ℂ) (v : Fin j → (principalSeries K χ₁ χ₂).V)
      (A : Fin j → Polynomial ℂ) (k : ℕ) (s₀ : ℝ), (∀ i, IsSchwartzBruhat K (Φ i)) ∧
        ∀ s : ℂ, s₀ < s.re →
          charLFactor K (unif K) χ₁ s * charLFactor K (unif K) χ₂ s =
            ∑ i, (A i).eval ((residueCard K : ℂ) ^ (-s)) / ((residueCard K : ℂ) ^ (-s)) ^ k *
              (letI := matrixBorel K 2
                ∫ x, Φ i x * psiMat (v i).1 s x
                  ∂(matrixHaar K 2))

variable {K}

/-- **The L-factor of the principal series.** For all smooth characters $\chi_1, \chi_2$, the function $L(s, \chi_1) L(s, \chi_2)$ is the Godement-Jacquet L-factor of the principal series of $(\chi_1, \chi_2)$, if `PSZetaCoeffSpan`, `PSZetaRealize` and `PSZetaGenerates` hold. -/
theorem psi_isGJLFactor (h₁ : PSZetaCoeffSpan K) (h₂ : PSZetaRealize K) (h₃ : PSZetaGenerates K)
    {χ₁ χ₂ : Kˣ →* ℂˣ} (hχ₁ : IsSmoothChar K χ₁) (hχ₂ : IsSmoothChar K χ₂) :
    IsGJLFactor K (principalSeries K χ₁ χ₂) fun s =>
      charLFactor K (unif K) χ₁ s * charLFactor K (unif K) χ₂ s := by
  refine ⟨?_, fun Φ v l hΦ => ?_, ?_⟩
  · obtain ⟨P₁, hP₁, e₁⟩ := psi_exists_poly χ₁
    obtain ⟨P₂, hP₂, e₂⟩ := psi_exists_poly χ₂
    refine ⟨P₁ * P₂, by rw [Polynomial.mul_coeff_zero, hP₁, hP₂, one_mul], fun s => ?_⟩
    beta_reduce
    rw [e₁, e₂, Polynomial.eval_mul, mul_inv]
  · obtain ⟨j, c, Ψ, s₀, hΨ, hZ⟩ := h₁ χ₁ χ₂ hχ₁ hχ₂ Φ v l hΦ
    exact pl_good_of_eq (pl_good_sum Finset.univ fun i _ =>
      pl_good_const_mul (c i) (psi_good_mat hχ₁ hχ₂ v.2 (hΨ i)))
        s₀ fun s hs => hZ s hs
  · obtain ⟨j, Φ, v, A, k, s₀, hΦ, hL⟩ := h₃ χ₁ χ₂ hχ₁ hχ₂
    choose l s₁ hl using fun i => h₂ χ₁ χ₂ hχ₁ hχ₂ (Φ i) (v i) (hΦ i)
    refine ⟨j, Φ, v, l, A, k, max s₀ (∑ i, |s₁ i|), hΦ, fun s hs => ?_⟩
    beta_reduce
    rw [hL s (lt_of_le_of_lt (le_max_left _ _) hs)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : s₁ i < s.re := by
      have h1 : |s₁ i| ≤ ∑ i, |s₁ i| :=
        Finset.single_le_sum (fun i _ => abs_nonneg (s₁ i)) (Finset.mem_univ i)
      have h2 := le_abs_self (s₁ i)
      have h3 := le_max_right s₀ (∑ i, |s₁ i|)
      linarith
    rw [hl i s hi]

/-- **The L-factor of an irreducible principal series**, `Langlands.LocalGL2.PSLFactorIrreducible`, from `PSZetaCoeffSpan`, `PSZetaRealize` and `PSZetaGenerates`. -/
theorem psLFactorIrreducible_of (h₁ : PSZetaCoeffSpan K) (h₂ : PSZetaRealize K)
    (h₃ : PSZetaGenerates K) : PSLFactorIrreducible K :=
  fun _ _ hχ₁ hχ₂ _ _ => psi_isGJLFactor h₁ h₂ h₃ hχ₁ hχ₂

end Reduction

end LocalGL2

end Langlands
