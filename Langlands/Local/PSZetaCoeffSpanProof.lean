/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.PSZetaRealizeProof

/-!
# The zeta integrals of the principal series are sums of integrals of its functions

Let $K$ be a nonarchimedean local field and let $\chi_1, \chi_2$ be smooth characters of $K^\times$. This file proves `Langlands.LocalGL2.PSZetaCoeffSpan K` of `Langlands/Local/PSLFactorInduced.lean`: for a Schwartz-Bruhat function $\Phi$ on $M_2(K)$, a function $v$ in the principal series of $(\chi_1, \chi_2)$ and a smooth linear form $\lambda$, the zeta integral $Z(\Phi, s, \lambda(\pi(\cdot) v))$ is a finite sum $\sum_i c_i \int \Psi_i(x) v(x) |\det x|^{s - 3/2} \, dx$ with Schwartz-Bruhat functions $\Psi_i$, for $\mathrm{Re}(s)$ large.

## Main definitions

* `Langlands.LocalGL2.pzcEval`: the linear form $\lambda_k(w) = \int_U w(k u) \, du$ on the principal series, for a compact subgroup $U$ with the Haar measure of mass $1$.

## Main results

* `Langlands.LocalGL2.pzc_eval_fixed`: for a vector $w$ fixed by $U$, $\lambda_k(w) = w(k)$.
* `Langlands.LocalGL2.pzc_ext`: a vector fixed by a subgroup $U$ is zero if it is zero at the representatives of $GL_2(\mathcal{O}_K) / (U \cap GL_2(\mathcal{O}_K))$.
* `Langlands.LocalGL2.pzc_exists_coeff`: a linear form that is invariant under a compact open subgroup $U$ is a finite combination of the forms $\lambda_k$ with $k \in GL_2(\mathcal{O}_K)$.
* `Langlands.LocalGL2.pzc_exists_subgroup`: there is a compact open subgroup $U$ of $GL_2(\mathcal{O}_K)$ that fixes $\Phi$ and $\lambda$.
* `Langlands.LocalGL2.pzc_integral_eq`: for $k \in GL_2(\mathcal{O}_K)$, $\int_{M_2(K)} \int_U H(k u x) \, du \, dx = \int_{M_2(K)} H$.
* `Langlands.LocalGL2.psZetaCoeffSpan_holds`: the statement `Langlands.LocalGL2.PSZetaCoeffSpan K` holds.

## Proof

Take a compact open subgroup $U$ of $GL_2(\mathcal{O}_K)$ that fixes $\Phi$ on the left and fixes $\lambda$. The quotient $GL_2(\mathcal{O}_K) / U$ is finite. By the Iwasawa decomposition $G = B \, GL_2(\mathcal{O}_K)$, a vector of the principal series that is fixed by $U$ is determined by its values at the representatives $k_i$ of this quotient. Thus on the space of vectors fixed by $U$, $\lambda = \sum_i a_i \, \mathrm{ev}_{k_i}$. Each vector $w$ has the same values as a vector fixed by $U$ under the linear forms that are invariant under $U$ (`Langlands.LocalGL2.pcExists_fixed_avg`). Both $\lambda$ and $\lambda_{k_i}$ are such forms, and $\lambda_{k_i} = \mathrm{ev}_{k_i}$ on the vectors fixed by $U$. Thus $\lambda = \sum_i a_i \lambda_{k_i}$. Then $\lambda(\pi(x) v) = \sum_i a_i \int_U v(k_i u x) \, du$. With $\Psi_i(y) = \Phi(k_i^{-1} y)$ and $H_i(y) = \Psi_i(y) v(y) |\det y|^{s - 3/2}$, the integrand of the zeta integral at $x$ is $\sum_i a_i \int_U H_i(k_i u x) \, du$. The map $(x, u) \mapsto k_i u x$ preserves the measures, so Fubini's theorem gives $\int_{M_2(K)} \int_U H_i(k_i u x) \, du \, dx = \int H_i$.

## References

* R. Godement, H. Jacquet, Zeta functions of simple algebras, LNM 260, Springer, 1972, section 3.
* C. J. Bushnell, G. Henniart, The local Langlands conjecture for GL(2), Grundlehren 335, Springer, 2006, chapter 1, section 3, and chapter 6, section 26.
-/

namespace Langlands

universe u

namespace LocalGL2

open LocalGL1 GL2 MeasureTheory Topology Filter ValuativeRel SmoothRep
open scoped NNReal ENNReal

section Eval

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (χ₁ χ₂ : Kˣ →* ℂˣ) (U : Subgroup (GL (Fin 2) K)) [CompactSpace U] [MeasurableSpace U]
  [BorelSpace U]

/-- A function of the principal series is integrable on the coset $k U$. -/
theorem pzc_integrable_eval (k : GL (Fin 2) K) (w : (principalSeries K χ₁ χ₂).V) :
    Integrable (fun u : U => w.1 (k * u)) (pcHaar U) :=
  ((pcContinuous_ps (α₁ := χ₁) (α₂ := χ₂) w).comp
    (continuous_const.mul continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The linear form $\lambda_k(w) = \int_U w(k u) \, du$ on the principal series, for the Haar measure of mass $1$ on the compact subgroup $U$. -/
noncomputable def pzcEval (k : GL (Fin 2) K) : Module.Dual ℂ (principalSeries K χ₁ χ₂).V where
  toFun w := ∫ u : U, w.1 (k * u) ∂pcHaar U
  map_add' w w' := integral_add (pzc_integrable_eval χ₁ χ₂ U k w)
    (pzc_integrable_eval χ₁ χ₂ U k w')
  map_smul' c _ := integral_const_mul c _

/-- The value of `pzcEval χ₁ χ₂ U k` at $w$ is $\int_U w(k u) \, du$. -/
theorem pzc_eval_apply (k : GL (Fin 2) K) (w : (principalSeries K χ₁ χ₂).V) :
    pzcEval χ₁ χ₂ U k w = ∫ u : U, w.1 (k * u) ∂pcHaar U :=
  rfl

/-- The value of `pzcEval χ₁ χ₂ U k` at the translate $\pi(g) w$ is $\int_U w(k u g) \, du$. -/
theorem pzc_eval_rho (k g : GL (Fin 2) K) (w : (principalSeries K χ₁ χ₂).V) :
    pzcEval χ₁ χ₂ U k ((principalSeries K χ₁ χ₂).ρ g w) = ∫ u : U, w.1 (k * u * g) ∂pcHaar U :=
  rfl

/-- **The form $\lambda_k$ is invariant under $U$.** For $u \in U$, $\lambda_k(\pi(u) w) = \lambda_k(w)$. -/
theorem pzc_eval_smul (k : GL (Fin 2) K) {u : GL (Fin 2) K} (hu : u ∈ U)
    (w : (principalSeries K χ₁ χ₂).V) :
    pzcEval χ₁ χ₂ U k ((principalSeries K χ₁ χ₂).ρ u w) = pzcEval χ₁ χ₂ U k w := by
  rw [pzc_eval_rho, pzc_eval_apply,
    ← integral_pcHaar_mul_right (fun x : U => w.1 (k * x)) ⟨u, hu⟩]
  simp only [Subgroup.coe_mul, mul_assoc]

/-- **The form $\lambda_k$ on the vectors fixed by $U$.** If $w$ is fixed by $U$, then $\lambda_k(w) = w(k)$. -/
theorem pzc_eval_fixed {w : (principalSeries K χ₁ χ₂).V}
    (hw : w ∈ fixedVectors (principalSeries K χ₁ χ₂).ρ U) (k : GL (Fin 2) K) :
    pzcEval χ₁ χ₂ U k w = w.1 k := by
  have e : ∀ x : U, w.1 (k * x) = w.1 k := fun x =>
    congrArg (fun y : (principalSeries K χ₁ χ₂).V => y.1 k) (hw x x.2)
  rw [pzc_eval_apply]
  simp [e]

end Eval

section Coeff

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (χ₁ χ₂ : Kˣ →* ℂˣ) (U : Subgroup (GL (Fin 2) K))

/-- **A vector fixed by $U$ is determined by finitely many values.** Let $U$ be a subgroup of $GL_2(K)$ and let $w$ be a vector of the principal series fixed by $U$. If $w$ is zero at the chosen representatives of $GL_2(\mathcal{O}_K) / (U \cap GL_2(\mathcal{O}_K))$, then $w = 0$. The proof uses the Iwasawa decomposition $G = B \, GL_2(\mathcal{O}_K)$. -/
theorem pzc_ext {w : (principalSeries K χ₁ χ₂).V}
    (hw : w ∈ fixedVectors (principalSeries K χ₁ χ₂).ρ U)
    (h0 : ∀ q : maxCompact K ⧸ U.subgroupOf (maxCompact K),
      w.1 ((q.out : maxCompact K) : GL (Fin 2) K) = 0) : w = 0 := by
  have hK : ∀ k ∈ maxCompact K, w.1 k = 0 := by
    intro k hk
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf (maxCompact K)) ⟨k, hk⟩
    have e := h0 (QuotientGroup.mk ⟨k, hk⟩)
    have hv : (((QuotientGroup.mk ⟨k, hk⟩ : maxCompact K ⧸ U.subgroupOf (maxCompact K)).out :
        maxCompact K) : GL (Fin 2) K) = k * ((h : maxCompact K) : GL (Fin 2) K) := by
      rw [hh, Subgroup.coe_mul]
    rw [hv] at e
    have hU' : ((h : maxCompact K) : GL (Fin 2) K) ∈ U := Subgroup.mem_subgroupOf.1 h.2
    have := congrArg (fun y : (principalSeries K χ₁ χ₂).V => y.1 k) (hw _ hU')
    exact this.symm.trans e
  refine Subtype.ext (funext fun g => ?_)
  obtain ⟨b, hb, k, hk, rfl⟩ := iwasawa g
  have hb' : b.1 1 0 = 0 := (mem_borel b).1 hb
  have ha := val_zero_zero_ne_zero hb
  have hd := val_one_one_ne_zero hb
  change w.1 (b * k) = 0
  rw [w.2.1 b k (Units.mk0 _ ha) (Units.mk0 _ hd) hb' rfl rfl, hK k hk, mul_zero]

variable [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

/-- **The linear forms invariant under $U$.** Let $U$ be a compact open subgroup of $GL_2(K)$ and let $\lambda$ be a linear form on the principal series with $\lambda(\pi(u) w) = \lambda(w)$ for $u \in U$. Then there are $a_i \in \mathbb{C}$ and $k_i \in GL_2(\mathcal{O}_K)$ with $\lambda = \sum_i a_i \lambda_{k_i}$, where $\lambda_k$ is `pzcEval χ₁ χ₂ U k`. -/
theorem pzc_exists_coeff (hUo : IsOpen (U : Set (GL (Fin 2) K)))
    (hUc : IsCompact (U : Set (GL (Fin 2) K))) (l : Module.Dual ℂ (principalSeries K χ₁ χ₂).V)
    (hl : ∀ u ∈ U, ∀ w, l ((principalSeries K χ₁ χ₂).ρ u w) = l w) :
    ∃ (n : ℕ) (a : Fin n → ℂ) (k : Fin n → GL (Fin 2) K), (∀ i, k i ∈ maxCompact K) ∧
      ∀ w, l w = ∑ i, a i * pzcEval χ₁ χ₂ U (k i) w := by
  classical
  let Q := maxCompact K ⧸ U.subgroupOf (maxCompact K)
  have : Finite Q := (U.subgroupOf (maxCompact K)).quotient_finite_of_isOpen
    (Subgroup.subgroupOf_isOpen _ _ hUo)
  have : Fintype Q := Fintype.ofFinite _
  let W := fixedVectors (principalSeries K χ₁ χ₂).ρ U
  let E : W →ₗ[ℂ] (Q → ℂ) :=
    { toFun := fun w q => w.1.1 ((q.out : maxCompact K) : GL (Fin 2) K)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hE : LinearMap.ker E = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    exact Subtype.ext (pzc_ext χ₁ χ₂ U w.2 fun q => congrFun hw q)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective E hE
  let f : (Q → ℂ) →ₗ[ℂ] ℂ := (l ∘ₗ W.subtype) ∘ₗ g
  let a : Q → ℂ := fun q => f fun j => if q = j then 1 else 0
  have key : ∀ w : W, l w.1 = ∑ q, a q * w.1.1 ((q.out : maxCompact K) : GL (Fin 2) K) := by
    intro w
    have h1 : l w.1 = f (E w) := by
      change l w.1 = l (g (E w)).1
      rw [← LinearMap.comp_apply g E, hg, LinearMap.id_apply]
    rw [h1, LinearMap.pi_apply_eq_sum_univ f (E w)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_eq_mul, mul_comm]
    rfl
  let e := Fintype.equivFin Q
  refine ⟨Fintype.card Q, fun i => a (e.symm i),
    fun i => (((e.symm i).out : maxCompact K) : GL (Fin 2) K), fun i => ((e.symm i).out).2,
    fun w => ?_⟩
  obtain ⟨w', hw', hD⟩ := pcExists_fixed_avg (principalSeries K χ₁ χ₂) hUc w
  rw [← hD l hl, key ⟨w', hw'⟩,
    ← e.symm.sum_comp (fun q => a q * w'.1 ((q.out : maxCompact K) : GL (Fin 2) K))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hD _ fun u hu x => pzc_eval_smul χ₁ χ₂ U _ hu x, pzc_eval_fixed χ₁ χ₂ U hw']

end Coeff

section Subgroup

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **A compact open subgroup that fixes $\Phi$ and $\lambda$.** For a Schwartz-Bruhat function $\Phi$ on $M_2(K)$ and a smooth linear form $\lambda$ on the principal series, there is a compact open subgroup $U$ of $GL_2(\mathcal{O}_K)$ with $\Phi(u x) = \Phi(x)$ and $\lambda(\pi(u) w) = \lambda(w)$ for each $u \in U$. -/
theorem pzc_exists_subgroup {χ₁ χ₂ : Kˣ →* ℂˣ} {Φ : Matrix (Fin 2) (Fin 2) K → ℂ}
    (hΦ : IsSchwartzBruhat K Φ) {l : Module.Dual ℂ (principalSeries K χ₁ χ₂).V}
    (hl : l ∈ smoothVectors (principalSeries K χ₁ χ₂).ρ.dual) :
    ∃ U : Subgroup (GL (Fin 2) K), U ≤ maxCompact K ∧ IsOpen (U : Set (GL (Fin 2) K)) ∧
      IsCompact (U : Set (GL (Fin 2) K)) ∧ (∀ u ∈ U, ∀ x, Φ (u.1 * x) = Φ x) ∧
        ∀ u ∈ U, ∀ w, l ((principalSeries K χ₁ χ₂).ρ u w) = l w := by
  obtain ⟨U₀, hU₀K, hU₀o, hU₀c, hΦU₀⟩ := prz_exists_subgroup hΦ
  let U := U₀ ⊓ vecStabilizer (principalSeries K χ₁ χ₂).ρ.dual l
  have hO : IsOpen (U : Set (GL (Fin 2) K)) := by
    rw [Subgroup.coe_inf]
    exact hU₀o.inter hl
  refine ⟨U, inf_le_left.trans hU₀K, hO,
    hU₀c.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ hO) fun g hg => (Subgroup.mem_inf.1 hg).1,
    fun u hu => hΦU₀ u (Subgroup.mem_inf.1 hu).1, fun u hu w => ?_⟩
  have hu' : u⁻¹ ∈ vecStabilizer (principalSeries K χ₁ χ₂).ρ.dual l :=
    Subgroup.inv_mem _ (Subgroup.mem_inf.1 hu).2
  have h := congrArg (fun m : Module.Dual ℂ (principalSeries K χ₁ χ₂).V => m w)
    ((mem_vecStabilizer _ _ _).1 hu')
  simpa [Representation.dual_apply, Module.Dual.transpose_apply] using h

end Subgroup

section Integral

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The integral over a translated orbit.** Let $U$ be a compact subgroup of $GL_2(\mathcal{O}_K)$, let $k \in GL_2(\mathcal{O}_K)$ and let $H$ be integrable on $M_2(K)$. Then $x \mapsto \int_U H(k u x) \, du$ is integrable and $\int_{M_2(K)} \int_U H(k u x) \, du \, dx = \int_{M_2(K)} H$. -/
theorem pzc_integral_eq {U : Subgroup (GL (Fin 2) K)} [CompactSpace U] [MeasurableSpace U]
    [BorelSpace U] (hU : U ≤ maxCompact K) {k : GL (Fin 2) K} (hk : k ∈ maxCompact K)
    {H : Matrix (Fin 2) (Fin 2) K → ℂ}
    (hint : letI := matrixBorel K 2; Integrable H (matrixHaar K 2)) :
    letI := matrixBorel K 2
    Integrable (fun x => ∫ u : U, H ((k * (u : GL (Fin 2) K)).1 * x) ∂pcHaar U)
      (matrixHaar K 2) ∧
      ∫ x, ∫ u : U, H ((k * (u : GL (Fin 2) K)).1 * x) ∂pcHaar U ∂(matrixHaar K 2) =
        ∫ x, H x ∂(matrixHaar K 2) := by
  let := matrixBorel K 2
  have : BorelSpace (Matrix (Fin 2) (Fin 2) K) := ⟨rfl⟩
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → K))
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → K))
  have : (matrixHaar K 2).IsAddHaarMeasure := by unfold matrixHaar; infer_instance
  have hL : MeasurePreserving (fun y : Matrix (Fin 2) (Fin 2) K => k.1 * y)
      (matrixHaar K 2) (matrixHaar K 2) :=
    ⟨(continuous_const.matrix_mul continuous_id).measurable, prz_map_left hk⟩
  have e : (fun p : Matrix (Fin 2) (Fin 2) K × U => (k * (p.2 : GL (Fin 2) K)).1 * p.1) =
      (fun y : Matrix (Fin 2) (Fin 2) K => k.1 * y) ∘
        fun p : Matrix (Fin 2) (Fin 2) K × U => (p.2 : GL (Fin 2) K).1 * p.1 := by
    funext p
    simp only [Function.comp_apply, Units.val_mul, Matrix.mul_assoc]
  have hmp : MeasurePreserving
      (fun p : Matrix (Fin 2) (Fin 2) K × U => (k * (p.2 : GL (Fin 2) K)).1 * p.1)
      ((matrixHaar K 2).prod (pcHaar U)) (matrixHaar K 2) := by
    rw [e]
    exact hL.comp (prz_measurePreserving_act hU)
  have hI : Integrable (Function.uncurry fun x (u : U) => H ((k * (u : GL (Fin 2) K)).1 * x))
      ((matrixHaar K 2).prod (pcHaar U)) :=
    (hmp.integrable_comp hint.aestronglyMeasurable).2 hint
  refine ⟨hI.integral_prod_left, ?_⟩
  rw [integral_integral_swap hI]
  have e2 : ∀ u : U, ∫ x, H ((k * (u : GL (Fin 2) K)).1 * x) ∂(matrixHaar K 2) =
      ∫ x, H x ∂(matrixHaar K 2) := fun u =>
    prz_integral_left ((maxCompact K).mul_mem hk (hU u.2)) H
  simp only [e2]
  simp

end Integral

section Main

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The left translate $y \mapsto \Phi(k y)$ of a Schwartz-Bruhat function is a Schwartz-Bruhat function. -/
theorem pzc_isSchwartzBruhat_left {Φ : Matrix (Fin 2) (Fin 2) K → ℂ} (hΦ : IsSchwartzBruhat K Φ)
    (k : GL (Fin 2) K) : IsSchwartzBruhat K fun y => Φ (k.1 * y) := by
  have hc : Continuous fun x : Matrix (Fin 2) (Fin 2) K => k.1 * x :=
    continuous_const.matrix_mul continuous_id
  have hc' : Continuous fun x : Matrix (Fin 2) (Fin 2) K => (k⁻¹).1 * x :=
    continuous_const.matrix_mul continuous_id
  let e : Matrix (Fin 2) (Fin 2) K ≃ₜ Matrix (Fin 2) (Fin 2) K := ⟨(przLeft k).toEquiv, hc, hc'⟩
  exact ⟨hΦ.1.comp_continuous hc, hΦ.2.comp_homeomorph e⟩

/-- **The zeta integrals of the principal series as integrals of its functions.** The statement `Langlands.LocalGL2.PSZetaCoeffSpan K` holds: for a Schwartz-Bruhat function $\Phi$, a function $v$ of the principal series and a smooth linear form $\lambda$, there are $a_i \in \mathbb{C}$ and $k_i \in GL_2(\mathcal{O}_K)$ with $Z(\Phi, s, \lambda(\pi(\cdot) v)) = \sum_i a_i \int \Phi(k_i^{-1} x) v(x) |\det x|^{s - 3/2} \, dx$ for $\mathrm{Re}(s)$ large. -/
theorem psZetaCoeffSpan_holds : PSZetaCoeffSpan K := by
  classical
  intro χ₁ χ₂ hχ₁ hχ₂ Φ v l hΦ
  obtain ⟨U, hUK, hUo, hUc, hΦU, hlU⟩ := pzc_exists_subgroup hΦ l.2
  let : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  have : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  obtain ⟨n, a, k, hk, hl⟩ := pzc_exists_coeff χ₁ χ₂ U hUo hUc l.1 hlU
  let Ψ : Fin n → Matrix (Fin 2) (Fin 2) K → ℂ := fun i y => Φ ((k i)⁻¹.1 * y)
  have hΨ : ∀ i, IsSchwartzBruhat K (Ψ i) := fun i => pzc_isSchwartzBruhat_left hΦ (k i)⁻¹
  refine ⟨n, a, Ψ, psiBound χ₁ χ₂, hΨ, fun s hs => ?_⟩
  let := matrixBorel K 2
  let H : Fin n → Matrix (Fin 2) (Fin 2) K → ℂ := fun i x => Ψ i x * psiMat v.1 s x
  have hint : ∀ i, Integrable (H i) (matrixHaar K 2) := fun i =>
    prz_integrable hχ₁ hχ₂ v.2 (hΨ i) hs
  have hpt : ∀ x : Matrix (Fin 2) (Fin 2) K,
      (if h : IsUnit x.det then
        Φ x * (principalSeries K χ₁ χ₂).coeff v l (Matrix.nonsingInvUnit x h) *
          ((normAbs K x.det : ℂ) ^ (s + (((2 : ℕ) : ℂ) - 1) / 2 - ((2 : ℕ) : ℂ)))
      else 0) = ∑ i, a i * ∫ u : U, H i ((k i * (u : GL (Fin 2) K)).1 * x) ∂pcHaar U := by
    intro x
    by_cases h : IsUnit x.det
    · rw [dite_eq_left h]
      have e : ∀ i (u : U), H i ((k i * (u : GL (Fin 2) K)).1 * x) = Φ x *
          v.1 (k i * (u : GL (Fin 2) K) * Matrix.nonsingInvUnit x h) *
            (normAbs K x.det : ℂ) ^ (s + (((2 : ℕ) : ℂ) - 1) / 2 - ((2 : ℕ) : ℂ)) := by
        intro i u
        have hku : k i * (u : GL (Fin 2) K) ∈ maxCompact K := (maxCompact K).mul_mem (hk i) (hUK u.2)
        have hu : IsUnit (k i * (u : GL (Fin 2) K)).1.det :=
          (Matrix.isUnit_iff_isUnit_det _).1 (k i * (u : GL (Fin 2) K)).isUnit
        have hd : IsUnit ((k i * (u : GL (Fin 2) K)).1 * x).det := by
          rw [Matrix.det_mul]
          exact hu.mul h
        have hX : Matrix.nonsingInvUnit ((k i * (u : GL (Fin 2) K)).1 * x) hd =
            (k i * (u : GL (Fin 2) K)) * Matrix.nonsingInvUnit x h := Units.ext rfl
        have hΦx : Ψ i ((k i * (u : GL (Fin 2) K)).1 * x) = Φ x := by
          change Φ ((k i)⁻¹.1 * ((k i * (u : GL (Fin 2) K)).1 * x)) = Φ x
          rw [Units.val_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul,
            inv_mul_cancel, Units.val_one, Matrix.one_mul, hΦU u u.2 x]
        simp only [H, hΦx, psiMat, dite_eq_left hd, hX]
        rw [Matrix.det_mul, normAbs_mul, normAbs_eq_one (pcV_det hku), one_mul]
        ring
      simp only [e]
      rw [SmoothRep.coeff, hl, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_mul_const, integral_const_mul, pzc_eval_rho]
      ring
    · rw [dite_eq_right h]
      have e : ∀ i (u : U), H i ((k i * (u : GL (Fin 2) K)).1 * x) = 0 := by
        intro i u
        have hd : ¬IsUnit ((k i * (u : GL (Fin 2) K)).1 * x).det := fun hd => by
          rw [Matrix.det_mul] at hd
          exact h (isUnit_of_mul_isUnit_right hd)
        simp only [H, psiMat, dite_eq_right hd, mul_zero]
      simp only [e, integral_zero, mul_zero, Finset.sum_const_zero]
  unfold gjZeta
  calc _ = ∫ x, ∑ i, a i * ∫ u : U, H i ((k i * (u : GL (Fin 2) K)).1 * x) ∂pcHaar U
        ∂(matrixHaar K 2) := by
        congr 1
        funext x
        exact hpt x
    _ = ∑ i, ∫ x, a i * ∫ u : U, H i ((k i * (u : GL (Fin 2) K)).1 * x) ∂pcHaar U
        ∂(matrixHaar K 2) :=
        integral_finsetSum _ fun i _ => (pzc_integral_eq hUK (hk i) (hint i)).1.const_mul (a i)
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul, (pzc_integral_eq hUK (hk i) (hint i)).2]

end Main

end LocalGL2

end Langlands
