/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.PSInputPropsProof
import Langlands.Local.PSZetaProps

/-!
# The L-factor of a twisted Steinberg representation of GL(2)

Let $K$ be a nonarchimedean local field with residue field of $q$ elements and let $\chi_1, \chi_2$ be smooth characters of $K^\times$ with $\chi_1 = \chi_2 |\cdot|$. Then the normalized principal series of $(\chi_1, \chi_2)$ has the irreducible subrepresentation `Langlands.steinbergSub` on the subspace $W_0$ = `Langlands.normSteinbergSub`, and the quotient by $W_0$ is the character $\chi \circ \det$ with $\chi = \chi_2 |\cdot|^{1/2}$. This file reduces the input `Langlands.LocalGL2.PSLFactorSteinberg` of `Langlands/Local/GL2PrincipalSeriesInputs.lean` to the statements `Langlands.LocalGL2.PSZetaCoeffSpan` and `Langlands.LocalGL2.PSZetaRealize` of `Langlands/Local/PSLFactorInduced.lean` and to one new statement on the pole of $L(s, \chi_2)$.

## Main definitions

* `Langlands.LocalGL2.psstFun`: the function $GL_2(K) \to \mathbb{C}$ of a vector of the normalized principal series.
* `Langlands.LocalGL2.psstMap`: the injective map of representations from the normalized principal series to `Langlands.principalSeries K χ₁ χ₂`.
* `Langlands.LocalGL2.psstOfFun`: the vector of the normalized principal series with a given function in `Langlands.principalSeriesSpace K χ₁ χ₂`.
* `Langlands.LocalGL2.psstIncl`: the injective map of representations from `Langlands.steinbergSub` to `Langlands.principalSeries K χ₁ χ₂`.
* `Langlands.LocalGL2.PSStZetaGood`: for unramified $\chi_1$, the integral $\int \Phi(x) f(x) |\det x|^{s - 3/2} \, dx$ of a function $f$ of $W_0$ is $A(q^{-s}) q^{ks} L(s, \chi_1)$.

## Main results

* `Langlands.LocalGL2.psst_gjZeta_comp`: the zeta integrals do not change along a map of representations.
* `Langlands.LocalGL2.psst_good`: the integrals of the functions of $W_0$ are good for $L(s, \chi_1)$, for ramified $\chi_1$ with no hypothesis and for unramified $\chi_1$ from `PSStZetaGood`.
* `Langlands.LocalGL2.psst_test_mem`: the test vector $\pi(w) v - \chi(\det w) v$ is in $W_0$.
* `Langlands.LocalGL2.psst_exists_test`: there are a Schwartz-Bruhat function $\Phi$, a function $f$ of $W_0$ and a constant $C \ne 0$ with $\int \Phi(x) f(x) |\det x|^{s - 3/2} \, dx = C L(s, \chi_1)$ for $\mathrm{Re}(s)$ large.
* `Langlands.LocalGL2.psst_isGJLFactor`: the L-factor of `Langlands.steinbergSub` is $L(s, \chi_1)$, from `PSZetaCoeffSpan`, `PSZetaRealize` and `PSStZetaGood`.
* `Langlands.LocalGL2.psLFactorSteinberg_of`: the input `Langlands.LocalGL2.PSLFactorSteinberg`.

## Proof

Let $\iota$ be the inclusion of $W_0$ in the principal series. By `Langlands.LocalGL2.smoothDualExtends_holds`, a smooth linear form on $W_0$ is $\lambda \circ \iota$ for a smooth linear form $\lambda$ on the principal series, so each zeta integral of $W_0$ is a zeta integral of the principal series for a vector of $W_0$. By `PSZetaCoeffSpan`, it is a finite sum of integrals $\int \Psi(x) f(x) |\det x|^{s - 3/2} \, dx$ with $f$ in $W_0$. If $\chi_1$ is ramified, then $\chi_2 = \chi_1 |\cdot|^{-1}$ is ramified, so $L(s, \chi_2) = 1$ and `Langlands.LocalGL2.psi_good_mat` gives the result. If $\chi_1$ is unramified, then `PSStZetaGood` gives the result.

For the generation, let $v$ = `Langlands.LocalGL2.pszVec` for a small congruence subgroup, and let $w = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. The test vector $f = \pi(w) v - \chi(\det w) v$ is in $W_0$, because $G$ acts on the quotient by $W_0$ by $\chi \circ \det$. Take $\Phi(x) = \varphi_2(x_{11}) 1_{\mathcal{O}_K}(x_{01}) 1_{\mathcal{O}_K}(x_{10}) \varphi_1(x_{00})$, where $\varphi_1$ is the Tate test function of $\chi_1$ and $\varphi_2 = 1_{\mathcal{O}_K^\times} \chi_2^{-1}$. If $v(x w) \ne 0$, then $v(x_{11} / x_{10}) < 1$, so $\Phi(x) = 0$. Hence the integral of $\Phi$ against $f$ is $-\chi(\det w)$ times the integral of $\Phi$ against $v$. The computation of `Langlands.LocalGL2.psz_integral` gives $Z(\varphi_2, \chi_2, s) = \mathrm{vol}(\mathcal{O}_K^\times)$ and $Z(\varphi_1, \chi_1, s) = \mathrm{vol}(\mathcal{O}_K^\times) L(s, \chi_1)$, so the integral is $C L(s, \chi_1)$ with $C \ne 0$. By `PSZetaRealize`, it is a zeta integral of $W_0$.

## Still open

* `Langlands.LocalGL2.PSStZetaGood`: for unramified $\chi_1$, the functions of $W_0$ do not give the pole of $L(s, \chi_2)$. The residue at this pole is a multiple of the linear form $f \mapsto \int_N f(w n) \, dn$, which is zero on $W_0$.
* `Langlands.LocalGL2.PSZetaCoeffSpan` and `Langlands.LocalGL2.PSZetaRealize` stay open in their files.

## References

* C. J. Bushnell and G. Henniart, The local Langlands conjecture for GL(2), Grundlehren 335, chapter 6, section 26.
* R. Godement and H. Jacquet, Zeta functions of simple algebras, Lecture Notes in Math. 260, section 3.
* H. Jacquet and R. P. Langlands, Automorphic forms on GL(2), Lecture Notes in Math. 114, section 3.
-/

namespace Langlands.LocalGL2

universe u

open LocalGL1 GL2 SmoothRep MeasureTheory Topology Filter ValuativeRel

section Model

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

variable {χ₁ χ₂ : Kˣ →* ℂˣ} {hχ₁ : IsSmoothChar K χ₁} {hχ₂ : IsSmoothChar K χ₂}

/-- The function $GL_2(K) \to \mathbb{C}$ of a vector of the normalized principal series. -/
noncomputable def psstFun (f : (normPrincipalSeries χ₁ χ₂ hχ₁ hχ₂).V) (g : GL (Fin 2) K) : ℂ :=
  (SmoothRep.ind.toFun f g).down

/-- The function of a vector of the normalized principal series is in `Langlands.principalSeriesSpace K χ₁ χ₂`. -/
theorem psst_fun_mem (f : (normPrincipalSeries χ₁ χ₂ hχ₁ hχ₂).V) :
    psstFun f ∈ principalSeriesSpace K χ₁ χ₂ := by
  refine ⟨fun b g a d h1 h2 h3 => ?_, ?_⟩
  · have := normPrincipalSeries_mul_left f ⟨b, h1⟩ g
    have ha : diagFst (⟨b, h1⟩ : borel K) = a := Units.ext h2
    have hd : diagSnd (⟨b, h1⟩ : borel K) = d := Units.ext h3
    rw [ha, hd] at this
    change (SmoothRep.ind.toFun f (b * g)).down = _
    rw [this]
    change _ * _ = _
    simp only [h2, h3]
    rfl
  · obtain ⟨U, hU, hfU⟩ := (show indSpace _ _ from f).2.2
    exact ⟨U, hU, fun g u hu => by
      change (SmoothRep.ind.toFun f (g * u)).down = (SmoothRep.ind.toFun f g).down
      rw [show SmoothRep.ind.toFun f (g * u) = SmoothRep.ind.toFun f g from hfU g u hu]⟩

variable (χ₁ χ₂ hχ₁ hχ₂) in
/-- The map $f \mapsto$ `psstFun f` from the normalized principal series to `Langlands.principalSeries K χ₁ χ₂`. -/
noncomputable def psstMap :
    (normPrincipalSeries χ₁ χ₂ hχ₁ hχ₂).V →ₗ[ℂ] (principalSeries K χ₁ χ₂).V where
  toFun f := ⟨psstFun f, psst_fun_mem f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The map `psstMap` is a map of representations. -/
theorem psst_map_ρ (g : GL (Fin 2) K) (f : (normPrincipalSeries χ₁ χ₂ hχ₁ hχ₂).V) :
    psstMap χ₁ χ₂ hχ₁ hχ₂ ((normPrincipalSeries χ₁ χ₂ hχ₁ hχ₂).ρ g f) =
      (principalSeries K χ₁ χ₂).ρ g (psstMap χ₁ χ₂ hχ₁ hχ₂ f) :=
  rfl

/-- The map `psstMap` is injective. -/
theorem psst_map_injective : Function.Injective (psstMap χ₁ χ₂ hχ₁ hχ₂) := by
  intro f f' h
  refine SmoothRep.ind.toFun_injective (funext fun g => ULift.ext ?_)
  exact congrFun (congrArg Subtype.val h) g

variable (hχ₁ hχ₂) in
/-- The vector of the normalized principal series with the function $\varphi$ of `Langlands.principalSeriesSpace K χ₁ χ₂`. -/
noncomputable def psstOfFun (φ : principalSeriesSpace K χ₁ χ₂) :
    (normPrincipalSeries χ₁ χ₂ hχ₁ hχ₂).V :=
  show indSpace _ _ from
    ⟨fun g => ULift.up (φ.1 g), fun b g => by
        apply ULift.ext
        change φ.1 (b * g) = ((borelChar χ₁ χ₂ * sqrtModulus K) b : ℂ) * φ.1 g
        rw [φ.2.1 b g (diagFst b) (diagSnd b) b.2 rfl rfl, MonoidHom.mul_apply, Units.val_mul,
          borelChar_apply, Units.val_mul, sqrtModulus_apply, val_diagFst, val_diagSnd],
      by
        obtain ⟨U, hU, hφU⟩ := φ.2.2
        exact ⟨U, hU, fun g u hu => by
          change ULift.up (φ.1 (g * u)) = ULift.up (φ.1 g)
          rw [hφU g u hu]⟩⟩

/-- The function of `psstOfFun φ` is $\varphi$. -/
theorem psst_fun_ofFun (φ : principalSeriesSpace K χ₁ χ₂) :
    psstFun (psstOfFun hχ₁ hχ₂ φ) = φ.1 :=
  rfl

variable (χ₁ χ₂ hχ₁ hχ₂) in
/-- The inclusion of the twisted Steinberg representation in `Langlands.principalSeries K χ₁ χ₂`. -/
noncomputable def psstIncl (h : χ₁ = χ₂ * absChar K) :
    (steinbergSub χ₁ χ₂ hχ₁ hχ₂ h).V →ₗ[ℂ] (principalSeries K χ₁ χ₂).V :=
  psstMap χ₁ χ₂ hχ₁ hχ₂ ∘ₗ (normSteinbergSub χ₁ χ₂ hχ₁ hχ₂).subtype

/-- The inclusion `psstIncl` is a map of representations. -/
theorem psst_incl_ρ (h : χ₁ = χ₂ * absChar K) (g : GL (Fin 2) K)
    (f : (steinbergSub χ₁ χ₂ hχ₁ hχ₂ h).V) :
    psstIncl χ₁ χ₂ hχ₁ hχ₂ h ((steinbergSub χ₁ χ₂ hχ₁ hχ₂ h).ρ g f) =
      (principalSeries K χ₁ χ₂).ρ g (psstIncl χ₁ χ₂ hχ₁ hχ₂ h f) :=
  rfl

/-- The inclusion `psstIncl` is injective. -/
theorem psst_incl_injective (h : χ₁ = χ₂ * absChar K) :
    Function.Injective (psstIncl χ₁ χ₂ hχ₁ hχ₂ h) :=
  psst_map_injective.comp Subtype.val_injective

end Model

section Zeta

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The zeta integrals along a map of representations.** If $F : \sigma \to \pi$ is a map of representations, then the zeta integral of $\sigma$ for $v$ and $\lambda \circ F$ is the zeta integral of $\pi$ for $F(v)$ and $\lambda$. -/
theorem psst_gjZeta_comp {n : ℕ} {σ π : SmoothRep (GL (Fin n) K)} (F : σ.V →ₗ[ℂ] π.V)
    (hF : ∀ g v, F (σ.ρ g v) = π.ρ g (F v)) (Φ : Matrix (Fin n) (Fin n) K → ℂ) (v : σ.V)
    (l : Module.Dual ℂ π.V) (s : ℂ) :
    gjZeta K σ Φ v (l ∘ₗ F) s = gjZeta K π Φ (F v) l s := by
  simp only [gjZeta, SmoothRep.coeff, LinearMap.comp_apply, hF]

/-- If $\chi_1 = \chi_2 |\cdot|$ and $\chi_1$ is ramified, then $L(s, \chi_2) = 1$. -/
theorem psst_charLFactor_eq_one {χ₁ χ₂ : Kˣ →* ℂˣ} (h : χ₁ = χ₂ * absChar K)
    (hram : ¬∀ x : Kˣ, normAbs K x = 1 → χ₁ x = 1) (s : ℂ) :
    charLFactor K (unif K) χ₂ s = 1 := by
  classical
  have hram₂ : ¬∀ x : Kˣ, normAbs K x = 1 → χ₂ x = 1 := fun h₂ => hram fun x hx => by
    rw [h, MonoidHom.mul_apply, h₂ x hx, one_mul]
    exact Units.ext (by rw [absChar_apply, hx, Complex.ofReal_one, Units.val_one])
  unfold charLFactor
  rw [ite_eq_right hram₂]

end Zeta

section Good

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The functions of the Steinberg subspace and the pole of $L(s, \chi_2)$** (Godement and Jacquet, LNM 260, Section 3; Jacquet and Langlands, LNM 114, Section 3; Bushnell and Henniart, Chapter 6, Section 26). Let $\chi_1 = \chi_2 |\cdot|$ with $\chi_1$ unramified, let $f$ be a vector of the subspace $W_0$ = `Langlands.normSteinbergSub` of the normalized principal series, and let $\Phi$ be a Schwartz-Bruhat function on $M_2(K)$. Then $\int \Phi(x) f(x) |\det x|^{s - 3/2} \, dx = A(X) X^{-k} L(s, \chi_1)$ with $X = q^{-s}$ for $\mathrm{Re}(s)$ large. By `Langlands.LocalGL2.psi_good_mat`, the integral is $A(X) X^{-k} L(s, \chi_1) L(s, \chi_2)$ for each $f$ of the principal series. The residue at the pole of $L(s, \chi_2)$ is a multiple of $\int_N f(w n) \, dn$, and this linear form is zero on $W_0$. -/
def PSStZetaGood : Prop :=
  ∀ (χ₁ χ₂ : Kˣ →* ℂˣ) (hχ₁ : IsSmoothChar K χ₁) (hχ₂ : IsSmoothChar K χ₂),
    χ₁ = χ₂ * absChar K → (∀ x : Kˣ, normAbs K x = 1 → χ₁ x = 1) →
      ∀ f ∈ normSteinbergSub χ₁ χ₂ hχ₁ hχ₂, ∀ Φ : Matrix (Fin 2) (Fin 2) K → ℂ,
        IsSchwartzBruhat K Φ → ∃ (A : Polynomial ℂ) (k : ℕ) (s₀ : ℝ), ∀ s : ℂ, s₀ < s.re →
          (letI := matrixBorel K 2
            ∫ x, Φ x * psiMat (psstFun f) s x ∂(matrixHaar K 2)) =
            A.eval ((residueCard K : ℂ) ^ (-s)) / ((residueCard K : ℂ) ^ (-s)) ^ k *
              charLFactor K (unif K) χ₁ s

variable {K}

/-- **The integrals of the Steinberg subspace are good for $L(s, \chi_1)$.** Let $\chi_1 = \chi_2 |\cdot|$, let $f$ be in $W_0$ and let $\Phi$ be a Schwartz-Bruhat function. Then $\int \Phi(x) f(x) |\det x|^{s - 3/2} \, dx$ is good for $L(s, \chi_1)$. For ramified $\chi_1$ this needs no hypothesis, since $L(s, \chi_2) = 1$. For unramified $\chi_1$ it is `PSStZetaGood`. -/
theorem psst_good (hG : PSStZetaGood K) {χ₁ χ₂ : Kˣ →* ℂˣ} (hχ₁ : IsSmoothChar K χ₁)
    (hχ₂ : IsSmoothChar K χ₂) (h : χ₁ = χ₂ * absChar K) {f : (normPrincipalSeries χ₁ χ₂ hχ₁ hχ₂).V}
    (hf : f ∈ normSteinbergSub χ₁ χ₂ hχ₁ hχ₂) {Φ : Matrix (Fin 2) (Fin 2) K → ℂ}
    (hΦ : IsSchwartzBruhat K Φ) :
    PlGood K (charLFactor K (unif K) χ₁)
      fun s => letI := matrixBorel K 2; ∫ x, Φ x * psiMat (psstFun f) s x ∂(matrixHaar K 2) := by
  by_cases hunr : ∀ x : Kˣ, normAbs K x = 1 → χ₁ x = 1
  · exact hG χ₁ χ₂ hχ₁ hχ₂ h hunr f hf Φ hΦ
  · exact pl_good_congr (psi_good_mat hχ₁ hχ₂ (psst_fun_mem f) hΦ) fun s => by
      rw [psst_charLFactor_eq_one h hunr s, mul_one]

end Good

section Test

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The test vector is in $W_0$.** Let $\chi_1 = \chi_2 |\cdot|$ and $\chi = \chi_2 |\cdot|^{1/2}$. For each vector $v$ of the normalized principal series, $\pi(w) v - \chi(\det w) v$ is in $W_0$. -/
theorem psst_test_mem {χ₁ χ₂ : Kˣ →* ℂˣ} {hχ₁ : IsSmoothChar K χ₁} {hχ₂ : IsSmoothChar K χ₂}
    (h : χ₁ = χ₂ * absChar K) (v : (normPrincipalSeries χ₁ χ₂ hχ₁ hχ₂).V) :
    (normPrincipalSeries χ₁ χ₂ hχ₁ hχ₂).ρ psiW v -
      (detChar K 2 (χ₂ * sqrtAbsChar K) psiW : ℂ) • v ∈ normSteinbergSub χ₁ χ₂ hχ₁ hχ₂ :=
  normPrincipalSeries_ρ_sub_detChar_mem_normSteinbergSub h psiW v

/-- The test function $\varphi_2 = 1_{\mathcal{O}_K^\times} \chi^{-1}$. -/
noncomputable def psstShell (χ : Kˣ →* ℂˣ) : K → ℂ :=
  (ordShell K 0).indicator fun y => (LocalGL1.extChar χ y)⁻¹

/-- The function `psstShell χ` is locally constant. -/
theorem psst_isLocallyConstant_shell {χ : Kˣ →* ℂˣ} (hχ : IsSmoothChar K χ) :
    IsLocallyConstant (psstShell (K := K) χ) :=
  isLocallyConstant_indicator (isOpen_ordShell 0) (isClosed_ordShell 0)
    (fun y hy => (eventually_extChar_eq χ hχ hy.1).mono fun z hz => by rw [hz])

/-- The function `psstShell χ` has compact support. -/
theorem psst_hasCompactSupport_shell (χ : Kˣ →* ℂˣ) : HasCompactSupport (psstShell (K := K) χ) :=
  HasCompactSupport.intro (isCompact_ordShell 0) (fun _ hy => Set.indicator_of_notMem hy _)

/-- **The vanishing on the translate.** Let $v$ be `pszVec` for the congruence subgroup of level $\varpi^M$ with $M \ge 0$, and let $\Phi$ be `pszF φ₁ (psstShell χ)` in the coordinates `psiE`. Then $\Phi(x) v(x w) = 0$ for each $x \in GL_2(K)$. -/
theorem psst_mul_vec_w {χ₁ χ₂ χ : Kˣ →* ℂˣ} {M : ℤ} (hM : 0 ≤ M) (φ₁ : K → ℂ)
    (x : GL (Fin 2) K) :
    pszF φ₁ (psstShell χ) (psiE K x.1) *
      pszVec χ₁ χ₂ (congruence K (valuation K ((unif K : K) ^ M)) (psz_val_ne_zero M)
        (psz_val_le_one hM)) (x * psiW) = 0 := by
  by_contra hne
  have hv := right_ne_zero_of_mul hne
  have hΦ := left_ne_zero_of_mul hne
  obtain ⟨h11, hlt⟩ := psz_vec_support hv
  have e11 : (x * psiW).1 1 1 = x.1 1 0 := by
    change (x.1 * (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K)) 1 1 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have e10 : (x * psiW).1 1 0 = x.1 1 1 := by
    change (x.1 * (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K)) 1 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [e11, e10] at hlt
  rw [e11] at h11
  have hE : psiE K x.1 = (x.1 1 1, x.1 0 1, x.1 1 0, x.1 0 0) := rfl
  rw [hE] at hΦ
  have ht := psz_mem_ordBall M hlt
  have hc : x.1 1 0 ∈ ordBall K 0 := by
    by_contra hc
    apply hΦ
    simp only [pszF, psz_ind_of_notMem hc, zero_mul, mul_zero]
  have hm := mul_mem_ordBall_add ht hc
  rw [add_zero, div_mul_cancel₀ _ h11] at hm
  have hs : x.1 1 1 ∉ ordShell K 0 := fun hs => by
    have h1 := (mem_ordBall_of_ne_zero hs.1).1 hm
    rw [hs.2] at h1
    omega
  apply hΦ
  simp only [pszF, psstShell, Set.indicator_of_notMem hs, zero_mul]

/-- **The test vector computation.** Let $\chi_1 = \chi_2 |\cdot|$. There are a Schwartz-Bruhat function $\Phi$, a vector $f$ of $W_0$, a constant $C \ne 0$ and a bound $s_0$ such that $\int \Phi(x) f(x) |\det x|^{s - 3/2} \, dx = C L(s, \chi_1)$ for $\mathrm{Re}(s) > s_0$. The vector is $f = \pi(w) v - \chi(\det w) v$ for $v$ = `pszVec` of a small congruence subgroup, and $\Phi$ is `pszF φ₁ (psstShell χ₂)` in the coordinates `psiE`. -/
theorem psst_exists_test {χ₁ χ₂ : Kˣ →* ℂˣ} (hχ₁ : IsSmoothChar K χ₁) (hχ₂ : IsSmoothChar K χ₂)
    (h : χ₁ = χ₂ * absChar K) :
    ∃ (Φ : Matrix (Fin 2) (Fin 2) K → ℂ) (f : (normPrincipalSeries χ₁ χ₂ hχ₁ hχ₂).V) (C : ℂ)
      (s₀ : ℝ), f ∈ normSteinbergSub χ₁ χ₂ hχ₁ hχ₂ ∧ C ≠ 0 ∧ IsSchwartzBruhat K Φ ∧
        ∀ s : ℂ, s₀ < s.re →
          (letI := matrixBorel K 2; ∫ x, Φ x * psiMat (psstFun f) s x ∂(matrixHaar K 2)) =
            C * charLFactor K (unif K) χ₁ s := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  obtain ⟨φ₁, hφ₁l, hφ₁s, -, hφ₁⟩ := psz_exists_tate (Measure.addHaar : Measure K) χ₁ hχ₁
  have hφ₂l := psst_isLocallyConstant_shell (K := K) hχ₂
  have hφ₂s := psst_hasCompactSupport_shell (K := K) χ₂
  have hφ₂0 : ∀ a ∉ ordBall K 0, psstShell χ₂ a = 0 := fun a ha =>
    Set.indicator_of_notMem (fun h => ha (ordShell_subset_ordBall 0 h)) _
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
  let V₀ := psstOfFun hχ₁ hχ₂ vv
  set cw : ℂ := (detChar K 2 (χ₂ * sqrtAbsChar K) psiW : ℂ) with hcw_def
  have hcw : cw ≠ 0 := Units.ne_zero _
  obtain ⟨c, hc0, hcJ⟩ := psi_exists_scalar (K := K) (Measure.addHaar : Measure K)
  set vs : ℂ := (((Measure.addHaar : Measure K).real (ordShell K 0) : ℝ) : ℂ) with hvs
  set I₀ : ℂ := (((Measure.addHaar : Measure K).real (ordBall K 0) : ℝ) : ℂ) with hI₀_def
  set I₁ : ℂ := (((Measure.addHaar : Measure K).real (ordBall K (M + 1)) : ℝ) : ℂ) with hI₁_def
  have hV₀ : vs ≠ 0 := Complex.ofReal_ne_zero.2 (measureReal_ordShell_ne_zero _)
  have hI₀ : I₀ ≠ 0 := Complex.ofReal_ne_zero.2 (psz_measureReal_ne_zero _ 0)
  have hI₁ : I₁ ≠ 0 := Complex.ofReal_ne_zero.2 (psz_measureReal_ne_zero _ (M + 1))
  have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc0.ne'
  refine ⟨pszF φ₁ (psstShell χ₂) ∘ psiE K,
    (normPrincipalSeries χ₁ χ₂ hχ₁ hχ₂).ρ psiW V₀ - cw • V₀,
    -cw * ((c : ℂ) * (vs * (I₀ * (I₁ * vs)))), psiBound χ₁ χ₂, psst_test_mem h V₀,
    mul_ne_zero (neg_ne_zero.2 hcw) (mul_ne_zero hc (mul_ne_zero hV₀ (mul_ne_zero hI₀
      (mul_ne_zero hI₁ hV₀)))),
    ⟨hF.comp_continuous (psiE K).continuous, hFs.comp_homeomorph (psiE K)⟩, fun s hs => ?_⟩
  obtain ⟨h1, -, -⟩ := psi_norm_le_of_bound χ₁ χ₂ hs
  have hpt : ∀ x : Matrix (Fin 2) (Fin 2) K,
      (pszF φ₁ (psstShell χ₂) ∘ psiE K) x *
          psiMat (psstFun ((normPrincipalSeries χ₁ χ₂ hχ₁ hχ₂).ρ psiW V₀ - cw • V₀)) s x =
        -cw * ((pszF φ₁ (psstShell χ₂) ∘ psiE K) x * psiMat vv.1 s x) := by
    intro x
    unfold psiMat
    split_ifs with hx
    · have hz := psst_mul_vec_w (χ₁ := χ₁) (χ₂ := χ₂) (χ := χ₂) hM0 φ₁
        (Matrix.nonsingInvUnit x hx)
      have e : psstFun ((normPrincipalSeries χ₁ χ₂ hχ₁ hχ₂).ρ psiW V₀ - cw • V₀)
          (Matrix.nonsingInvUnit x hx) = pszVec χ₁ χ₂ U (Matrix.nonsingInvUnit x hx * psiW) -
            cw * pszVec χ₁ χ₂ U (Matrix.nonsingInvUnit x hx) := rfl
      rw [e]
      change pszF φ₁ (psstShell χ₂) (psiE K (Matrix.nonsingInvUnit x hx).1) * _ =
        -cw * (pszF φ₁ (psstShell χ₂) (psiE K (Matrix.nonsingInvUnit x hx).1) *
          (pszVec χ₁ χ₂ U (Matrix.nonsingInvUnit x hx) * _))
      linear_combination ((normAbs K x.det : ℂ) ^
        (s + (((2 : ℕ) : ℂ) - 1) / 2 - ((2 : ℕ) : ℂ))) * hz
    · ring
  have hJ := hcJ (fun x => (pszF φ₁ (psstShell χ₂) ∘ psiE K) x * psiMat vv.1 s x)
  beta_reduce at hJ
  have hpsi : ∫ p, (pszF φ₁ (psstShell χ₂) ∘ psiE K) ((psiE K).symm p) *
      psiMat vv.1 s ((psiE K).symm p) ∂(plProd (Measure.addHaar : Measure K)) =
        ∫ p, pszF φ₁ (psstShell χ₂) p * psiFn (pszVec χ₁ χ₂ U) s p
          ∂(plProd (Measure.addHaar : Measure K)) :=
    integral_congr_ae (Eventually.of_forall fun p => by
      beta_reduce
      rw [Function.comp_apply, Homeomorph.apply_symm_apply]
      rfl)
  have hsupp : ∀ p ∉ plRegion (M + 1), psiFn (pszVec χ₁ χ₂ U) s p = 0 :=
    fun p hp => psz_fn_eq_zero (fun t ht => psz_mem_ordBall M ht) hv s hp
  have hsub := psz_sub_eq hφ₂0 (by omega : N ≤ M + 1) (by omega : (0 : ℤ) ≤ M + 1) hN
    (f := pszVec χ₁ χ₂ U) (fun t ht => psz_vec_lower hθU (psz_val_lt M ht))
  have hz₂ : zeta χ₂ (Measure.addHaar : Measure K) (psstShell χ₂) s = vs :=
    zeta_indicator_ordShell (χ := χ₂) (μ := (Measure.addHaar : Measure K)) s
  let := matrixBorel K 2
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul, hJ, hpsi,
    psz_integral (Measure.addHaar : Measure K) hχ₁ hχ₂ hs hv hF hFs (by omega) hsupp hsub,
    psz_integral_ind, psz_integral_ind, hφ₁ s h1, hz₂]
  ring

end Test

section Main

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The L-factor of a twisted Steinberg representation.** Let $\chi_1 = \chi_2 |\cdot|$. If `PSZetaCoeffSpan`, `PSZetaRealize` and `PSStZetaGood` hold, then $L(s, \chi_1)$ is the Godement-Jacquet L-factor of `Langlands.steinbergSub`. -/
theorem psst_isGJLFactor (h₁ : PSZetaCoeffSpan K) (h₂ : PSZetaRealize K) (hG : PSStZetaGood K)
    {χ₁ χ₂ : Kˣ →* ℂˣ} (hχ₁ : IsSmoothChar K χ₁) (hχ₂ : IsSmoothChar K χ₂)
    (h : χ₁ = χ₂ * absChar K) :
    IsGJLFactor K (steinbergSub χ₁ χ₂ hχ₁ hχ₂ h) fun s => charLFactor K (unif K) χ₁ s := by
  have hι := psst_incl_ρ (hχ₁ := hχ₁) (hχ₂ := hχ₂) h
  have hinj := psst_incl_injective (hχ₁ := hχ₁) (hχ₂ := hχ₂) h
  refine ⟨psi_exists_poly χ₁, fun Φ v l hΦ => ?_, ?_⟩
  · obtain ⟨l', hl', e⟩ := smoothDualExtends_holds K _ _ _ hinj hι l.1 l.2
    obtain ⟨j, c, Ψ, s₀, hΨ, hZ⟩ :=
      h₁ χ₁ χ₂ hχ₁ hχ₂ Φ (psstIncl χ₁ χ₂ hχ₁ hχ₂ h v) ⟨l', hl'⟩ hΦ
    refine pl_good_of_eq (pl_good_sum Finset.univ fun i _ =>
      pl_good_const_mul (c i) (psst_good hG hχ₁ hχ₂ h v.2 (hΨ i))) s₀ fun s hs => ?_
    have e' : gjZeta K (steinbergSub χ₁ χ₂ hχ₁ hχ₂ h) Φ v l s =
        gjZeta K (principalSeries K χ₁ χ₂) Φ (psstIncl χ₁ χ₂ hχ₁ hχ₂ h v) l' s := by
      rw [← e]
      exact psst_gjZeta_comp _ hι Φ v l' s
    exact e'.trans (hZ s hs)
  · obtain ⟨Φ, f, C, s₀, hf, hC, hΦ, hT⟩ := psst_exists_test hχ₁ hχ₂ h
    let f' : (steinbergSub χ₁ χ₂ hχ₁ hχ₂ h).V := ⟨f, hf⟩
    obtain ⟨l', s₁, hl'⟩ := h₂ χ₁ χ₂ hχ₁ hχ₂ Φ (psstIncl χ₁ χ₂ hχ₁ hχ₂ h f') hΦ
    let l : smoothVectors (steinbergSub χ₁ χ₂ hχ₁ hχ₂ h).ρ.dual :=
      ⟨l'.1 ∘ₗ psstIncl χ₁ χ₂ hχ₁ hχ₂ h, psComp_mem_smoothVectors hι l'.2⟩
    refine ⟨1, fun _ => Φ, fun _ => f', fun _ => l, fun _ => Polynomial.C C⁻¹, 0, max s₀ s₁,
      fun _ => hΦ, fun s hs => ?_⟩
    have hs₀ : s₀ < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have hs₁ : s₁ < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    have e' : gjZeta K (steinbergSub χ₁ χ₂ hχ₁ hχ₂ h) Φ f' l s =
        gjZeta K (principalSeries K χ₁ χ₂) Φ (psstIncl χ₁ χ₂ hχ₁ hχ₂ h f') l' s :=
      psst_gjZeta_comp _ hι Φ f' l'.1 s
    rw [Fin.sum_univ_one, Polynomial.eval_C, pow_zero, div_one, e', hl' s hs₁]
    change _ = C⁻¹ * (letI := matrixBorel K 2
      ∫ x, Φ x * psiMat (psstFun f) s x ∂(matrixHaar K 2))
    rw [hT s hs₀, ← mul_assoc, inv_mul_cancel₀ hC, one_mul]

/-- **The input `Langlands.LocalGL2.PSLFactorSteinberg`**, from `PSZetaCoeffSpan`, `PSZetaRealize` and `PSStZetaGood`. The extension of smooth linear forms is `Langlands.LocalGL2.smoothDualExtends_holds`. -/
theorem psLFactorSteinberg_of (h₁ : PSZetaCoeffSpan K) (h₂ : PSZetaRealize K)
    (hG : PSStZetaGood K) : PSLFactorSteinberg K :=
  fun _ _ hχ₁ hχ₂ h => psst_isGJLFactor h₁ h₂ hG hχ₁ hχ₂ h

end Main

end Langlands.LocalGL2
