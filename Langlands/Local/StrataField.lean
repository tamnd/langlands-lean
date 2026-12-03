/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.StrataIntertwining
import Langlands.Local.AdaptedUnramified
import Langlands.WeilGroup.Restrict
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# The field of a simple stratum

This file builds the quadratic field of a stratum (BH §13). Let $\beta \in M_2(K)$ be one of the strata of `Langlands.LocalGL2.exists_reduced_stratum_of_supercuspidal`: either $\beta \in \mathfrak{P}^{-n}_{\mathfrak{M}}$ with discriminant not a square modulo $\mathfrak{p}^{1-2n}_K$, or $\beta \in \mathfrak{P}^{-(2m+1)}_{\mathfrak{J}}$ with $\mathrm{ord}(\beta_{01}) = -m-1$ and $\mathrm{ord}(\beta_{10}) = -m$. Then there is a quadratic extension $L \subseteq \bar K$, an element $\gamma \in L$ minimal of level $n$ and a basis of $L$ adapted to the order, in which multiplication by $\gamma$ has the matrix $\beta$. In the first case $L/K$ is unramified, and in the second case it is totally ramified.

## Main definitions

* `Langlands.LocalGL2.matDisc`: the discriminant of the characteristic polynomial of a matrix.
* `Langlands.LocalGL2.pairBasis`: the basis $(1, w)$ of $E$ over $F$ for $w \notin F$.

## Main results

* `Langlands.LocalGL2.leftMulMatrix_pairBasis`: the matrix of $\gamma$ in the basis $(1, (\gamma - \beta_{00}) / \beta_{10})$ is $\beta$.
* `Langlands.LocalGL2.isAdapted_pairBasis`: the basis $(1, w)$ is adapted when $w$ is minimal.
* `Langlands.LocalGL2.isMinimalElt_of_sq`: $(t + \delta) / 2$ is minimal when $\delta^2 \in F$.
* `Langlands.LocalGL2.exists_field_of_maximal`: the field of a stratum on the maximal order.
* `Langlands.LocalGL2.exists_field_of_maximal_root`: the field $K(\gamma)$ of a root $\gamma$ of the characteristic polynomial of a stratum on the maximal order, for each $p$.
* `Langlands.LocalGL2.exists_field_of_iwahori`: the field of a stratum on the Iwahori order.

## Proof notes

Let $D$ be the discriminant of $\beta$ and $\delta^2 = D$. The root $\gamma = (\mathrm{tr}\,\beta + \delta) / 2$ satisfies $\gamma - a = (\delta - (2a - t)) / 2$, and $\mathrm{ord}(\delta - c) \le \mathrm{ord}(\delta - \sigma(\delta)) = \mathrm{ord}(\delta)$ for $c \in F$. So $\gamma$ is minimal of level $-\mathrm{ord}(\delta)$.

On the maximal order, $D$ has order $-2n$. If $L/K$ were ramified, then $\varpi^n \delta$ would be congruent to some $c \in \mathcal{O}_K$, since the residue fields agree. Then $r = \varpi^{-n} c$ gives $r^2 - D \in \mathfrak{p}^{1-2n}_K$, which is excluded. On the Iwahori order, $D$ has odd order $-2m-1$, so $L/K$ is ramified.

The vector $w = (\gamma - \beta_{00}) / \beta_{10}$ is minimal of level $w_1$, the second weight of the order. Minimality of $w$ gives the orthogonality of the basis $(1, w)$.

## Still open

* Nothing in this file.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, §12, §13 and §15.
-/

namespace Langlands.LocalGL2

open LocalGL1 ValuativeRel ChainOrder

universe u v

section PairBasis

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Valuation.HasExtension (valuation F) (valuation E)] in
/-- **Shifting a minimal element.** If $\gamma$ is minimal of level $n$, $c \in F$ with $c \in \mathfrak{p}^{-n}_E$, and $b \in F$ with $\mathrm{ord}_E(b) = k - n$, then $(\gamma - c) / b$ is minimal of level $k$. -/
theorem IsMinimalElt.div_sub {n k : ℕ} {γ : E} (hγ : IsMinimalElt F n γ) {b c : F} (hb : b ≠ 0)
    (hbord : ord E (algebraMap F E b) = k - n) (hc : algebraMap F E c ∈ ordBall E (-n)) :
    IsMinimalElt F k ((γ - algebraMap F E c) / algebraMap F E b) := by
  have hb' : algebraMap F E b ≠ 0 := (map_ne_zero _).2 hb
  have hbi : (algebraMap F E b)⁻¹ ≠ 0 := inv_ne_zero hb'
  refine ⟨?_, fun a h => ?_⟩
  · have h1 : γ - algebraMap F E c ∈ ordBall E (-n) := by
      rw [sub_eq_add_neg]
      exact add_mem_ordBall hγ.1 (neg_mem_ordBall hc)
    by_cases h0 : γ - algebraMap F E c = 0
    · rw [h0, zero_div]
      exact zero_mem_ordBall _
    rw [mem_ordBall_of_ne_zero h0] at h1
    refine mem_ordBall_of_le (div_ne_zero h0 hb') ?_
    rw [div_eq_mul_inv, ord_mul h0 hbi, ord_inv hb', hbord]
    omega
  · have e : (γ - algebraMap F E c) / algebraMap F E b - algebraMap F E a =
        (γ - algebraMap F E (c + a * b)) * (algebraMap F E b)⁻¹ := by
      rw [map_add, map_mul]
      field_simp
      ring
    obtain ⟨h0, hle⟩ := hγ.sub_ne_zero_and (c + a * b)
    rw [e, mem_ordBall_of_ne_zero (mul_ne_zero h0 hbi), ord_mul h0 hbi, ord_inv hb', hbord] at h
    omega

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Valuation.HasExtension (valuation F) (valuation E)] in
/-- **Orthogonality of $(1, w)$ for a minimal $w$.** If $w$ is minimal of some level, then $c_0 + c_1 w \in \mathfrak{p}^N_E$ exactly when $c_0 \in \mathfrak{p}^N_E$ and $c_1 w \in \mathfrak{p}^N_E$. -/
theorem IsMinimalElt.add_smul_mem_ordBall_iff {k : ℕ} {w : E} (hw : IsMinimalElt F k w) (a b : F)
    (N : ℤ) : a • (1 : E) + b • w ∈ ordBall E N ↔ a • (1 : E) ∈ ordBall E N ∧ b • w ∈ ordBall E N := by
  refine ⟨fun h => ?_, fun h => add_mem_ordBall h.1 h.2⟩
  have hb := hw.smul_mem_ordBall a b h
  refine ⟨?_, hb⟩
  have := add_mem_ordBall h (neg_mem_ordBall hb)
  rwa [add_neg_cancel_right] at this

variable [Algebra.IsQuadraticExtension F E]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Valuation.HasExtension (valuation F) (valuation E)] [Algebra.IsQuadraticExtension F E] in
/-- If $w \notin F$, then $1$ and $w$ are linearly independent over $F$. -/
theorem linearIndependent_one_of_not_mem {w : E} (hw : w ∉ Set.range (algebraMap F E)) :
    LinearIndependent F ![(1 : E), w] := by
  rw [LinearIndependent.pair_iff' one_ne_zero]
  intro a ha
  apply hw
  rw [Algebra.smul_def, mul_one] at ha
  exact ⟨a, ha⟩

variable (F) in
/-- The basis $(1, w)$ of $E$ over $F$, for $w \notin F$. -/
noncomputable def pairBasis {w : E} (hw : w ∉ Set.range (algebraMap F E)) :
    Module.Basis (Fin 2) F E :=
  basisOfLinearIndependentOfCardEqFinrank' ![(1 : E), w] (linearIndependent_one_of_not_mem hw)
    (by rw [Fintype.card_fin, Algebra.IsQuadraticExtension.finrank_eq_two])

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Valuation.HasExtension (valuation F) (valuation E)] in
/-- The vectors of the basis $(1, w)$. -/
theorem pairBasis_apply {w : E} (hw : w ∉ Set.range (algebraMap F E)) (i : Fin 2) :
    pairBasis F hw i = ![(1 : E), w] i := by
  simp only [pairBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Valuation.HasExtension (valuation F) (valuation E)] in
/-- **The matrix of $\gamma$ in the basis $(1, w)$.** Let $\beta \in M_2(F)$ with $\beta_{10} \ne 0$, and let $\gamma \in E$ be a root of the characteristic polynomial of $\beta$. Put $w = (\gamma - \beta_{00}) / \beta_{10}$. Then the matrix of multiplication by $\gamma$ in the basis $(1, w)$ is $\beta$. -/
theorem leftMulMatrix_pairBasis {β : Matrix (Fin 2) (Fin 2) F} (h10 : β 1 0 ≠ 0) {γ : E}
    (hroot : γ ^ 2 - algebraMap F E (β 0 0 + β 1 1) * γ +
      algebraMap F E (β 0 0 * β 1 1 - β 0 1 * β 1 0) = 0)
    (hw : (γ - algebraMap F E (β 0 0)) / algebraMap F E (β 1 0) ∉ Set.range (algebraMap F E)) :
    Algebra.leftMulMatrix (pairBasis F hw) γ = β := by
  set v := pairBasis F hw
  set w := (γ - algebraMap F E (β 0 0)) / algebraMap F E (β 1 0)
  have hb : algebraMap F E (β 1 0) ≠ 0 := (map_ne_zero _).2 h10
  have hcol : ∀ j, γ * v j = v.equivFun.symm (fun i => β i j) := by
    intro j
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
    simp only [v, pairBasis_apply]
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Algebra.smul_def, mul_one]
      field_simp
      ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Algebra.smul_def, mul_one]
      rw [map_sub, map_mul, map_mul, map_add] at hroot
      field_simp
      linear_combination hroot
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, ← Module.Basis.equivFun_apply, hcol,
    LinearEquiv.apply_symm_apply]

omit [Valuation.HasExtension (valuation F) (valuation E)] in
/-- **The basis $(1, w)$ is adapted.** Let $w$ be minimal of level $k$ with $k$ the weight $w_1$ of $\mathfrak{A}$, and let $e(E|F) = e_{\mathfrak{A}}$. Then $(1, w)$ is adapted to $\mathfrak{A}$. -/
theorem isAdapted_pairBasis {A : ChainOrder} {k : ℕ} {w : E}
    (hw : IsMinimalElt F k w) (hk : (k : ℤ) = A.wt 1) (he : ramIdx F E = A.e) :
    IsAdapted A (pairBasis F hw.not_mem_range) where
  ramIdx_eq := he
  ord_basis := ⟨0, fun i => by
    have h0 : A.wt 0 = 0 := by cases A <;> rfl
    fin_cases i
    · simp [pairBasis_apply, ord_one, h0]
    · simp only [Fin.mk_one, pairBasis_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hw.ne_zero_and_ord.2, hk]
      ring⟩
  orth := by
    intro c N
    simp only [pairBasis_apply, Fin.sum_univ_two, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact hw.add_smul_mem_ordBall_iff (c 0) (c 1) N

end PairBasis

section Discriminant

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]

variable (F) in
/-- The discriminant $(\beta_{00} - \beta_{11})^2 + 4 \beta_{01} \beta_{10}$ of the characteristic polynomial of $\beta \in M_2(F)$. -/
def matDisc (β : Matrix (Fin 2) (Fin 2) F) : F :=
  (β 0 0 - β 1 1) ^ 2 + 4 * β 0 1 * β 1 0

/-- An element of $\mathfrak{p}^N_F$ lies in $\mathfrak{p}^{eN}_E$, with $e = e(E|F)$. -/
theorem algebraMap_mem_ordBall {x : F} {N : ℤ} (hx : x ∈ ordBall F N) :
    algebraMap F E x ∈ ordBall E (ramIdx F E * N) := by
  by_cases h0 : x = 0
  · rw [h0, map_zero]
    exact zero_mem_ordBall _
  refine mem_ordBall_of_le ((map_ne_zero _).2 h0) ?_
  rw [ord_algebraMap_eq]
  exact Int.mul_le_mul_of_nonneg_left ((mem_ordBall_of_ne_zero h0).1 hx) ramIdx_pos.le

/-- If the residue characteristic is not $2$, then $\mathrm{ord}_E(2) = 0$. -/
theorem ord_two_eq_zero_ext (h2 : (2 : 𝓀[F]) ≠ 0) : ord E (2 : E) = 0 := by
  have h := ord_algebraMap_eq (E := E) (2 : F)
  rw [map_ofNat, ord_two_eq_zero h2, mul_zero] at h
  exact h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Valuation.HasExtension (valuation F) (valuation E)] in
/-- **The root of the characteristic polynomial.** If $\delta^2$ is the discriminant of $\beta$, then $\gamma = (\mathrm{tr}\,\beta + \delta) / 2$ is a root of the characteristic polynomial of $\beta$. -/
theorem root_of_sq_eq_matDisc (h2 : (2 : E) ≠ 0) {β : Matrix (Fin 2) (Fin 2) F} {δ : E}
    (hδ : δ ^ 2 = algebraMap F E (matDisc F β)) :
    ((algebraMap F E (β 0 0 + β 1 1) + δ) / 2) ^ 2 -
      algebraMap F E (β 0 0 + β 1 1) * ((algebraMap F E (β 0 0 + β 1 1) + δ) / 2) +
      algebraMap F E (β 0 0 * β 1 1 - β 0 1 * β 1 0) = 0 := by
  simp only [matDisc, map_add, map_sub, map_mul, map_pow, map_ofNat] at hδ ⊢
  field_simp
  linear_combination hδ

variable [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Valuation.HasExtension (valuation F) (valuation E)] in
/-- A square root $\delta \notin F$ of an element of $F$ has $\sigma(\delta) = -\delta$. -/
theorem galConj_eq_neg_of_sq {δ : E} {D : F} (hδ : δ ^ 2 = algebraMap F E D)
    (hδF : δ ∉ Set.range (algebraMap F E)) : galConj F E δ = -δ := by
  have h1 : galConj F E δ ^ 2 = δ ^ 2 := by rw [← map_pow, hδ, AlgEquiv.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
  · exact absurd h (galConj_ne_of_not_mem hδF)
  · exact h

/-- **Minimality from a square root.** Let $\delta \notin F$ with $\delta^2 \in F$ and $\mathrm{ord}_E(\delta) = -n$, and let $t \in F$ with $t \in \mathfrak{p}^{-n}_E$. If the residue characteristic is not $2$, then $(t + \delta) / 2$ is minimal of level $n$. -/
theorem isMinimalElt_of_sq (h2 : (2 : 𝓀[F]) ≠ 0) {δ : E} {D : F} (hδ : δ ^ 2 = algebraMap F E D)
    (hδF : δ ∉ Set.range (algebraMap F E)) {n : ℕ} (hord : ord E δ = -n) {t : F}
    (ht : algebraMap F E t ∈ ordBall E (-n)) :
    IsMinimalElt F n ((algebraMap F E t + δ) / 2) := by
  have h20 : (2 : E) ≠ 0 := by
    rw [← map_ofNat (algebraMap F E) 2]
    exact (map_ne_zero _).2 (two_ne_zero_of_residue h2)
  have h2o := ord_two_eq_zero_ext (E := E) h2
  have h2i : (2 : E)⁻¹ ∈ ordBall E 0 :=
    mem_ordBall_of_le (inv_ne_zero h20) (by rw [ord_inv h20, h2o]; rfl)
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    exact hδF ⟨0, (map_zero _)⟩
  refine ⟨?_, fun a h => ?_⟩
  · rw [div_eq_mul_inv]
    have := mul_mem_ordBall_add (add_mem_ordBall ht (mem_ordBall_of_le hδ0 hord.ge)) h2i
    rwa [add_zero] at this
  · obtain ⟨h0, hle⟩ := ord_sub_le_ord_sub_galConj hδF (2 * a - t)
    have e : (algebraMap F E t + δ) / 2 - algebraMap F E a =
        (δ - algebraMap F E (2 * a - t)) * (2 : E)⁻¹ := by
      rw [map_sub, map_mul, map_ofNat]
      field_simp
      ring
    have hd : δ - galConj F E δ = 2 * δ := by
      rw [galConj_eq_neg_of_sq hδ hδF]
      ring
    rw [hd, ord_mul h20 hδ0, h2o, zero_add, hord] at hle
    rw [e, mem_ordBall_of_ne_zero (mul_ne_zero h0 (inv_ne_zero h20)),
      ord_mul h0 (inv_ne_zero h20), ord_inv h20, h2o] at h
    omega

end Discriminant

section RootOrd

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **The order of a root.** Let $x^2 = t x - d$ with $t \in \mathfrak{p}^N_F$ and $d \in \mathfrak{p}^{2N}_F$. Then $x \in \mathfrak{p}^N_F$. If $\mathrm{ord}(x) < N$, then $t x - d$ has order greater than $2 \, \mathrm{ord}(x)$, which is the order of $x^2$. -/
theorem mem_ordBall_of_root {N : ℤ} {x t d : F} (ht : t ∈ ordBall F N) (hd : d ∈ ordBall F (2 * N))
    (hx : x ^ 2 - t * x + d = 0) : x ∈ ordBall F N := by
  by_cases hx0 : x = 0
  · rw [hx0]
    exact zero_mem_ordBall _
  by_contra hN
  have hlt : ord F x < N := by
    by_contra hle
    exact hN (mem_ordBall_of_le hx0 (not_lt.1 hle))
  have hxx : x * x ∈ ordBall F (2 * (ord F x + 1) - 1) := by
    have e : x * x = t * x - d := by linear_combination hx
    rw [e, sub_eq_add_neg (t * x) d]
    refine add_mem_ordBall (ordBall_anti ?_ (mul_mem_ordBall_add ht
      (mem_ordBall_of_le hx0 le_rfl))) (neg_mem_ordBall
      (ordBall_anti (show 2 * (ord F x + 1) - 1 ≤ 2 * N by omega) hd))
    omega
  have h1 := (mem_ordBall_of_ne_zero hx0).1 (mem_ordBall_of_mul_self hxx)
  omega

/-- **The order of a root, when the constant term is large.** Let $x^2 - t x + d = 0$ with $t \in \mathfrak{p}^N_F$, $d \ne 0$ and $\mathrm{ord}(d) < 2N$. Then $2 \, \mathrm{ord}(x) = \mathrm{ord}(d)$. Write $x (x - t) = -d$. If $\mathrm{ord}(x) \ge N$, then $x(x - t) \in \mathfrak{p}^{2N}_F$, which is false. So $\mathrm{ord}(x) < N$, and then $x - t$ has the order of $x$. -/
theorem two_mul_ord_root {N : ℤ} {x t d : F} (ht : t ∈ ordBall F N) (hd0 : d ≠ 0)
    (hd : ord F d < 2 * N) (hx : x ^ 2 - t * x + d = 0) : 2 * ord F x = ord F d := by
  have hprod : x * (x - t) = -d := by linear_combination hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hd0 (by simpa using hprod.symm)
  have hxt0 : x - t ≠ 0 := by
    intro h
    rw [h, mul_zero, eq_comm, neg_eq_zero] at hprod
    exact hd0 hprod
  have hlt : ord F x < N := by
    by_contra hle
    have hxN : x ∈ ordBall F N := mem_ordBall_of_le hx0 (not_lt.1 hle)
    have hxtN : x - t ∈ ordBall F N := by
      rw [sub_eq_add_neg]
      exact add_mem_ordBall hxN (neg_mem_ordBall ht)
    have h := mul_mem_ordBall_add hxN hxtN
    rw [hprod] at h
    have h' := (mem_ordBall_of_ne_zero (neg_ne_zero.2 hd0)).1 h
    rw [ord_neg] at h'
    omega
  have hxt : ord F (x - t) = ord F x := by
    by_cases ht0 : t = 0
    · rw [ht0, sub_zero]
    have hto := (mem_ordBall_of_ne_zero ht0).1 ht
    rw [sub_eq_add_neg]
    exact (ord_add_of_lt hx0 (neg_ne_zero.2 ht0) (by rw [ord_neg]; omega)).2
  have h := congrArg (ord F) hprod
  rw [ord_mul hx0 hxt0, ord_neg, hxt] at h
  omega

end RootOrd

section Cases

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
/-- If the residue characteristic is not $2$, then $4 \in \mathcal{O}_F$ is a unit. -/
theorem ord_four_eq_zero (h2 : (2 : 𝓀[F]) ≠ 0) : ord F (4 : F) = 0 := by
  have h20 := two_ne_zero_of_residue h2
  rw [show (4 : F) = 2 * 2 by norm_num, ord_mul h20 h20, ord_two_eq_zero h2]
  rfl

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
/-- The entries of an element of $\mathfrak{P}^{-n}_{\mathfrak{M}}$ lie in $\mathfrak{p}^{-n}_F$. -/
theorem entry_mem_of_mem_radPow_maximal {n : ℕ} {β : Matrix (Fin 2) (Fin 2) F}
    (hβ : β ∈ radPow F maximal (-(n : ℤ))) (i j : Fin 2) : β i j ∈ ordBall F (-(n : ℤ)) := by
  have h := hβ i j
  have hb : maximal.bd (-(n : ℤ)) i j = -(n : ℤ) := by
    simp only [bd, wt, e]
    fin_cases i <;> fin_cases j <;> simp
  rwa [hb] at h

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
/-- The discriminant of $\beta \in \mathfrak{P}^{-n}_{\mathfrak{M}}$ lies in $\mathfrak{p}^{-2n}_F$. -/
theorem matDisc_mem_of_maximal (h2 : (2 : 𝓀[F]) ≠ 0) {n : ℕ} {β : Matrix (Fin 2) (Fin 2) F}
    (hβ : β ∈ radPow F maximal (-(n : ℤ))) : matDisc F β ∈ ordBall F (-2 * n) := by
  have hent := entry_mem_of_mem_radPow_maximal hβ
  have h4 : (4 : F) ∈ ordBall F 0 := by
    have h20 := two_ne_zero_of_residue h2
    have h40 : (4 : F) ≠ 0 := by
      rw [show (4 : F) = 2 * 2 by norm_num]
      exact mul_ne_zero h20 h20
    exact mem_ordBall_of_le h40 (ord_four_eq_zero h2).ge
  have hsub : β 0 0 - β 1 1 ∈ ordBall F (-(n : ℤ)) := by
    rw [sub_eq_add_neg]
    exact add_mem_ordBall (hent 0 0) (neg_mem_ordBall (hent 1 1))
  have h1 : (β 0 0 - β 1 1) ^ 2 ∈ ordBall F (-2 * n) := by
    rw [pow_two]
    exact ordBall_anti (by omega) (mul_mem_ordBall_add hsub hsub)
  have h3 : 4 * β 0 1 * β 1 0 ∈ ordBall F (-2 * n) :=
    ordBall_anti (by omega) (mul_mem_ordBall_add (mul_mem_ordBall_add h4 (hent 0 1)) (hent 1 0))
  exact add_mem_ordBall h1 h3

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
/-- **The discriminant is not a square (maximal order).** Under the hypothesis of `exists_adapted_of_maximal`, the discriminant of $\beta$ is not a square in $F$. -/
theorem matDisc_ne_sq_of_maximal (h2 : (2 : 𝓀[F]) ≠ 0) {n : ℕ} {β : Matrix (Fin 2) (Fin 2) F}
    (hβ : β ∈ radPow F maximal (-(n : ℤ)))
    (hD : ∀ r ∈ ordBall F (-(n : ℤ)), r ^ 2 - matDisc F β ∉ ordBall F (1 - 2 * n)) (r : F) :
    r ^ 2 ≠ matDisc F β := by
  intro hr
  have hm := matDisc_mem_of_maximal h2 hβ
  rw [← hr, pow_two] at hm
  have hr' : r ∈ ordBall F (-(n : ℤ)) := mem_ordBall_of_mul_self (ordBall_anti (by omega) hm)
  apply hD r hr'
  rw [hr, sub_self]
  exact zero_mem_ordBall _

/-- **The field of a stratum on the maximal order.** Let $\beta \in \mathfrak{P}^{-n}_{\mathfrak{M}}$ be such that $r^2 - D \notin \mathfrak{p}^{1-2n}_F$ for each $r \in \mathfrak{p}^{-n}_F$, where $D$ is the discriminant of $\beta$. Let $\delta \in E$ with $\delta^2 = D$ and $\gamma = (\mathrm{tr}\,\beta + \delta) / 2$. Then $E/F$ is unramified, $\gamma$ is minimal of level $n$, and there is a basis adapted to $\mathfrak{M}$ in which $\gamma$ has the matrix $\beta$. -/
theorem exists_adapted_of_maximal (h2 : (2 : 𝓀[F]) ≠ 0) {n : ℕ} {β : Matrix (Fin 2) (Fin 2) F}
    (hβ : β ∈ radPow F maximal (-(n : ℤ)))
    (hD : ∀ r ∈ ordBall F (-(n : ℤ)), r ^ 2 - matDisc F β ∉ ordBall F (1 - 2 * n)) {δ : E}
    (hδ : δ ^ 2 = algebraMap F E (matDisc F β)) {γ : E}
    (hγ : γ = (algebraMap F E (β 0 0 + β 1 1) + δ) / 2) :
    ∃ v : Module.Basis (Fin 2) F E, IsAdapted maximal v ∧ Algebra.leftMulMatrix v γ = β ∧
      IsMinimalElt F n γ := by
  have hent := entry_mem_of_mem_radPow_maximal hβ
  have h4 : (4 : F) ∈ ordBall F 0 := by
    have h20 := two_ne_zero_of_residue h2
    have h40 : (4 : F) ≠ 0 := by
      rw [show (4 : F) = 2 * 2 by norm_num]
      exact mul_ne_zero h20 h20
    exact mem_ordBall_of_le h40 (ord_four_eq_zero h2).ge
  have hsub : β 0 0 - β 1 1 ∈ ordBall F (-(n : ℤ)) := by
    rw [sub_eq_add_neg]
    exact add_mem_ordBall (hent 0 0) (neg_mem_ordBall (hent 1 1))
  have hDmem := matDisc_mem_of_maximal h2 hβ
  have hDn : matDisc F β ∉ ordBall F (1 - 2 * n) := by
    intro h
    apply hD 0 (zero_mem_ordBall _)
    rw [zero_pow two_ne_zero, zero_sub]
    exact neg_mem_ordBall h
  have hD0 : matDisc F β ≠ 0 := fun h => hDn (h ▸ zero_mem_ordBall _)
  have hDord : ord F (matDisc F β) = -2 * n := by
    have h1 := (mem_ordBall_of_ne_zero hD0).1 hDmem
    have h2' : ¬ (1 - 2 * (n : ℤ) ≤ ord F (matDisc F β)) := fun h => hDn (mem_ordBall_of_le hD0 h)
    omega
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, map_eq_zero] at hδ
    exact hD0 hδ
  have hδord : 2 * ord E δ = ramIdx F E * (-2 * n) := by
    rw [← hDord, ← ord_algebraMap_eq, ← hδ, pow_two, ord_mul hδ0 hδ0]
    ring
  -- The extension is unramified.
  have he : ramIdx F E = 1 := by
    rcases ramIdx_eq_one_or_two (F := F) (E := E) with he | he
    · exact he
    exfalso
    have hr : IsTotallyRamifiedExt F E := isTotallyRamifiedExt_iff_ramIdx.2 he
    have hδo : ord E δ = -(2 * n) := by rw [he] at hδord; omega
    set p : F := (unif F : F) ^ n with hp
    have hp0 : p ≠ 0 := pow_ne_zero _ (unif F).ne_zero
    have hpE : algebraMap F E p ≠ 0 := (map_ne_zero _).2 hp0
    have hpo : ord E (algebraMap F E p) = 2 * n := by
      rw [ord_algebraMap_eq, he, hp, ← zpow_natCast, ord_zpow, ord_unif]
      ring
    have hw : algebraMap F E p * δ ∈ ordBall E 0 :=
      mem_ordBall_of_le (mul_ne_zero hpE hδ0) (by rw [ord_mul hpE hδ0, hpo, hδo]; omega)
    obtain ⟨c, hc, hwc⟩ := exists_sub_mem_ordBall_one hr hw
    have hpi : p⁻¹ ∈ ordBall F (-(n : ℤ)) :=
      mem_ordBall_of_le (inv_ne_zero hp0) (by
        rw [ord_inv hp0, hp, ← zpow_natCast, ord_zpow, ord_unif]
        omega)
    have hr' : p⁻¹ * c ∈ ordBall F (-(n : ℤ)) := by
      have := mul_mem_ordBall_add hpi hc
      rwa [add_zero] at this
    apply hD _ hr'
    by_cases hx : (p⁻¹ * c) ^ 2 - matDisc F β = 0
    · rw [hx]
      exact zero_mem_ordBall _
    refine mem_ordBall_of_le hx ?_
    have hxE : algebraMap F E ((p⁻¹ * c) ^ 2 - matDisc F β) ∈ ordBall E (1 - 4 * n) := by
      have hfac : algebraMap F E ((p⁻¹ * c) ^ 2 - matDisc F β) =
          ((algebraMap F E p)⁻¹ * -(algebraMap F E p * δ - algebraMap F E c)) *
            (algebraMap F E (p⁻¹ * c) + δ) := by
        rw [map_sub, ← hδ, map_pow, map_mul, map_inv₀]
        field_simp
        ring
      rw [hfac]
      have hA : (algebraMap F E p)⁻¹ ∈ ordBall E (-(2 * n : ℤ)) :=
        mem_ordBall_of_le (inv_ne_zero hpE) (by rw [ord_inv hpE, hpo])
      have hB : algebraMap F E (p⁻¹ * c) ∈ ordBall E (-(2 * n : ℤ)) := by
        have := algebraMap_mem_ordBall (E := E) hr'
        rw [he] at this
        exact ordBall_anti (by omega) this
      have hC : algebraMap F E (p⁻¹ * c) + δ ∈ ordBall E (-(2 * n : ℤ)) :=
        add_mem_ordBall hB (mem_ordBall_of_le hδ0 hδo.ge)
      exact ordBall_anti (by omega)
        (mul_mem_ordBall_add (mul_mem_ordBall_add hA (neg_mem_ordBall hwc)) hC)
    have hxE0 : algebraMap F E ((p⁻¹ * c) ^ 2 - matDisc F β) ≠ 0 := (map_ne_zero _).2 hx
    have := (mem_ordBall_of_ne_zero hxE0).1 hxE
    rw [ord_algebraMap_eq, he] at this
    omega
  have hδo : ord E δ = -n := by rw [he] at hδord; omega
  -- The square root is not in `F`.
  have hδF : δ ∉ Set.range (algebraMap F E) := by
    rintro ⟨r, rfl⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact hδ0 (map_zero _)
    rw [← map_pow] at hδ
    have hrD := (algebraMap F E).injective hδ
    apply hD r (mem_ordBall_of_le hr0 (by rw [ord_algebraMap_eq, he, one_mul] at hδo; omega))
    rw [hrD, sub_self]
    exact zero_mem_ordBall _
  have hlift : ∀ x : F, x ∈ ordBall F (-(n : ℤ)) → algebraMap F E x ∈ ordBall E (-(n : ℤ)) := by
    intro x hx
    have := algebraMap_mem_ordBall (E := E) hx
    rwa [he, one_mul] at this
  have hγm : IsMinimalElt F n γ := by
    rw [hγ]
    exact isMinimalElt_of_sq h2 hδ hδF hδo (hlift _ (add_mem_ordBall (hent 0 0) (hent 1 1)))
  -- The entry `β 1 0` has order exactly `-n`.
  have h10 : β 1 0 ∉ ordBall F (1 - n) := by
    intro h
    apply hD _ hsub
    have e : (β 0 0 - β 1 1) ^ 2 - matDisc F β = -(4 * β 0 1 * β 1 0) := by
      rw [matDisc]
      ring
    rw [e]
    exact neg_mem_ordBall (ordBall_anti (by omega)
      (mul_mem_ordBall_add (mul_mem_ordBall_add h4 (hent 0 1)) h))
  have h100 : β 1 0 ≠ 0 := fun h => h10 (h ▸ zero_mem_ordBall _)
  have h10o : ord E (algebraMap F E (β 1 0)) = (0 : ℕ) - n := by
    have h1 := (mem_ordBall_of_ne_zero h100).1 (hent 1 0)
    have h2' : ¬ (1 - (n : ℤ) ≤ ord F (β 1 0)) := fun h => h10 (mem_ordBall_of_le h100 h)
    rw [ord_algebraMap_eq, he]
    push_cast
    omega
  have hwm : IsMinimalElt F 0 ((γ - algebraMap F E (β 0 0)) / algebraMap F E (β 1 0)) :=
    hγm.div_sub h100 h10o (hlift _ (hent 0 0))
  refine ⟨pairBasis F hwm.not_mem_range, isAdapted_pairBasis hwm rfl he, ?_, hγm⟩
  have h2E : (2 : E) ≠ 0 := by
    rw [← map_ofNat (algebraMap F E) 2]
    exact (map_ne_zero _).2 (two_ne_zero_of_residue h2)
  exact leftMulMatrix_pairBasis h100 (hγ ▸ root_of_sq_eq_matDisc h2E hδ) _

omit [Algebra.IsSeparable F E] in
/-- **The field of a stratum on the maximal order, from a root.** Let $\beta \in \mathfrak{P}^{-n}_{\mathfrak{M}}$ be such that the characteristic polynomial $f$ of $\beta$ has no root in $\mathfrak{p}^{-n}_F$ modulo $\mathfrak{p}^{1-2n}_F$, and let $\gamma \in E$ be a root of $f$. Then $E/F$ is unramified, $\gamma$ is minimal of level $n$, and there is a basis adapted to $\mathfrak{M}$ in which $\gamma$ has the matrix $\beta$. There is no condition on $p$, and the proof uses no square root. -/
theorem exists_adapted_of_maximal_root {n : ℕ} {β : Matrix (Fin 2) (Fin 2) F}
    (hβ : β ∈ radPow F maximal (-(n : ℤ)))
    (hD : ∀ r ∈ ordBall F (-(n : ℤ)), r ^ 2 - (β 0 0 + β 1 1) * r +
      (β 0 0 * β 1 1 - β 0 1 * β 1 0) ∉ ordBall F (1 - 2 * n)) {γ : E}
    (hγ : γ ^ 2 - algebraMap F E (β 0 0 + β 1 1) * γ +
      algebraMap F E (β 0 0 * β 1 1 - β 0 1 * β 1 0) = 0) :
    IsUnramifiedExt F E ∧ ∃ v : Module.Basis (Fin 2) F E, IsAdapted maximal v ∧
      Algebra.leftMulMatrix v γ = β ∧ IsMinimalElt F n γ := by
  have hent := entry_mem_of_mem_radPow_maximal hβ
  have htm : β 0 0 + β 1 1 ∈ ordBall F (-(n : ℤ)) := add_mem_ordBall (hent 0 0) (hent 1 1)
  have hdm : β 0 0 * β 1 1 - β 0 1 * β 1 0 ∈ ordBall F (2 * -(n : ℤ)) := by
    rw [sub_eq_add_neg]
    exact add_mem_ordBall (mem_ordBall_congr (by ring) (mul_mem_ordBall_add (hent 0 0) (hent 1 1)))
      (neg_mem_ordBall (mem_ordBall_congr (by ring) (mul_mem_ordBall_add (hent 0 1) (hent 1 0))))
  have hmap : ∀ r : F, algebraMap F E (r ^ 2 - (β 0 0 + β 1 1) * r +
      (β 0 0 * β 1 1 - β 0 1 * β 1 0)) = (algebraMap F E r - γ) *
        (algebraMap F E r - (algebraMap F E (β 0 0 + β 1 1) - γ)) := by
    intro r
    have h := hγ
    simp only [map_add, map_sub, map_mul, map_pow] at h ⊢
    linear_combination h
  have hγo : γ ∈ ordBall E (ramIdx F E * -(n : ℤ)) := by
    refine mem_ordBall_of_root (algebraMap_mem_ordBall htm) ?_ hγ
    have := algebraMap_mem_ordBall (E := E) hdm
    rwa [mul_left_comm] at this
  -- The extension is unramified.
  have he : ramIdx F E = 1 := by
    rcases ramIdx_eq_one_or_two (F := F) (E := E) with he | he
    · exact he
    exfalso
    have hr : IsTotallyRamifiedExt F E := isTotallyRamifiedExt_iff_ramIdx.2 he
    rw [he] at hγo
    set p : F := (unif F : F) ^ n with hp
    have hp0 : p ≠ 0 := pow_ne_zero _ (unif F).ne_zero
    have hpE : algebraMap F E p ≠ 0 := (map_ne_zero _).2 hp0
    have hpo : ord E (algebraMap F E p) = 2 * n := by
      rw [ord_algebraMap_eq, he, hp, ← zpow_natCast, ord_zpow, ord_unif]
      ring
    have hw : algebraMap F E p * γ ∈ ordBall E 0 :=
      mem_ordBall_congr (by ring) (mul_mem_ordBall_add (mem_ordBall_of_le hpE hpo.ge) hγo)
    obtain ⟨c, hc, hwc⟩ := exists_sub_mem_ordBall_one hr hw
    have hpi : p⁻¹ ∈ ordBall F (-(n : ℤ)) :=
      mem_ordBall_of_le (inv_ne_zero hp0) (by
        rw [ord_inv hp0, hp, ← zpow_natCast, ord_zpow, ord_unif]
        omega)
    have hr' : p⁻¹ * c ∈ ordBall F (-(n : ℤ)) := by
      have := mul_mem_ordBall_add hpi hc
      rwa [add_zero] at this
    apply hD _ hr'
    set x := (p⁻¹ * c) ^ 2 - (β 0 0 + β 1 1) * (p⁻¹ * c) + (β 0 0 * β 1 1 - β 0 1 * β 1 0)
      with hx
    by_cases hx0 : x = 0
    · rw [hx0]
      exact zero_mem_ordBall _
    refine mem_ordBall_of_le hx0 ?_
    have hxE : algebraMap F E x ∈ ordBall E (1 - 4 * n) := by
      rw [hx, hmap]
      have hA : algebraMap F E (p⁻¹ * c) - γ =
          -((algebraMap F E p)⁻¹ * (algebraMap F E p * γ - algebraMap F E c)) := by
        rw [map_mul, map_inv₀]
        field_simp
        ring
      have hA' : algebraMap F E (p⁻¹ * c) - γ ∈ ordBall E (1 - 2 * n) := by
        have hpinv : (algebraMap F E p)⁻¹ ∈ ordBall E (-(2 * n : ℤ)) :=
          mem_ordBall_of_le (inv_ne_zero hpE) (by rw [ord_inv hpE, hpo])
        rw [hA]
        exact neg_mem_ordBall (mem_ordBall_congr (by ring) (mul_mem_ordBall_add hpinv hwc))
      have hB : algebraMap F E (p⁻¹ * c) ∈ ordBall E (-(2 * n : ℤ)) := by
        have := algebraMap_mem_ordBall (E := E) hr'
        rw [he] at this
        exact ordBall_anti (by omega) this
      have hT : algebraMap F E (β 0 0 + β 1 1) ∈ ordBall E (-(2 * n : ℤ)) := by
        have := algebraMap_mem_ordBall (E := E) htm
        rw [he] at this
        exact ordBall_anti (by omega) this
      have hC : algebraMap F E (p⁻¹ * c) - (algebraMap F E (β 0 0 + β 1 1) - γ) ∈
          ordBall E (-(2 * n : ℤ)) := by
        have e : algebraMap F E (p⁻¹ * c) - (algebraMap F E (β 0 0 + β 1 1) - γ) =
            algebraMap F E (p⁻¹ * c) + (γ + -algebraMap F E (β 0 0 + β 1 1)) := by ring
        rw [e]
        exact add_mem_ordBall hB (add_mem_ordBall (ordBall_anti (by omega) hγo)
          (neg_mem_ordBall hT))
      exact mem_ordBall_congr (by ring) (mul_mem_ordBall_add hA' hC)
    have hxE0 : algebraMap F E x ≠ 0 := (map_ne_zero _).2 hx0
    have := (mem_ordBall_of_ne_zero hxE0).1 hxE
    rw [ord_algebraMap_eq, he] at this
    omega
  have hu : IsUnramifiedExt F E := isUnramifiedExt_iff_ramIdx.2 he
  have hlift : ∀ (x : F) (N : ℤ), algebraMap F E x ∈ ordBall E N ↔ x ∈ ordBall F N :=
    fun x N => algebraMap_mem_ordBall_iff hu x N
  rw [he, one_mul] at hγo
  -- The root is minimal.
  have hγm : IsMinimalElt F n γ := by
    refine ⟨hγo, fun a h => ?_⟩
    have ha : a ∈ ordBall F (-(n : ℤ)) := by
      rw [← hlift]
      have e : algebraMap F E a = γ + -(γ - algebraMap F E a) := by ring
      rw [e]
      exact add_mem_ordBall hγo (neg_mem_ordBall (ordBall_anti (by omega) h))
    apply hD a ha
    rw [← hlift, hmap]
    have hT : algebraMap F E (β 0 0 + β 1 1) ∈ ordBall E (-(n : ℤ)) := (hlift _ _).2 htm
    have hC : algebraMap F E a - (algebraMap F E (β 0 0 + β 1 1) - γ) ∈ ordBall E (-(n : ℤ)) := by
      have e : algebraMap F E a - (algebraMap F E (β 0 0 + β 1 1) - γ) =
          algebraMap F E a + (γ + -algebraMap F E (β 0 0 + β 1 1)) := by ring
      rw [e]
      exact add_mem_ordBall ((hlift _ _).2 ha) (add_mem_ordBall hγo (neg_mem_ordBall hT))
    have hA : algebraMap F E a - γ = -(γ - algebraMap F E a) := by ring
    rw [hA]
    exact mem_ordBall_congr (by ring) (mul_mem_ordBall_add (neg_mem_ordBall h) hC)
  -- The entry `β 1 0` has order exactly `-n`.
  have h10 : β 1 0 ∉ ordBall F (1 - n) := by
    intro h
    apply hD _ (hent 0 0)
    have e : β 0 0 ^ 2 - (β 0 0 + β 1 1) * β 0 0 + (β 0 0 * β 1 1 - β 0 1 * β 1 0) =
        -(β 0 1 * β 1 0) := by ring
    rw [e]
    exact neg_mem_ordBall (mem_ordBall_congr (by ring) (mul_mem_ordBall_add (hent 0 1) h))
  have h100 : β 1 0 ≠ 0 := fun h => h10 (h ▸ zero_mem_ordBall _)
  have h10o : ord E (algebraMap F E (β 1 0)) = (0 : ℕ) - n := by
    have h1 := (mem_ordBall_of_ne_zero h100).1 (hent 1 0)
    have h2' : ¬ (1 - (n : ℤ) ≤ ord F (β 1 0)) := fun h => h10 (mem_ordBall_of_le h100 h)
    rw [ord_algebraMap_eq, he]
    push_cast
    omega
  have hwm : IsMinimalElt F 0 ((γ - algebraMap F E (β 0 0)) / algebraMap F E (β 1 0)) :=
    hγm.div_sub h100 h10o ((hlift _ _).2 (hent 0 0))
  exact ⟨hu, pairBasis F hwm.not_mem_range, isAdapted_pairBasis hwm rfl he,
    leftMulMatrix_pairBasis h100 hγ _, hγm⟩

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
/-- The entries of an element of $\mathfrak{P}^{-(2m+1)}_{\mathfrak{J}}$: the entries $\beta_{00}, \beta_{10}, \beta_{11}$ lie in $\mathfrak{p}^{-m}_F$ and $\beta_{01}$ lies in $\mathfrak{p}^{-m-1}_F$. -/
theorem entry_mem_of_mem_radPow_iwahori {m : ℕ} {β : Matrix (Fin 2) (Fin 2) F}
    (hβ : β ∈ radPow F iwahori (-((2 * m + 1 : ℕ) : ℤ))) :
    β 0 0 ∈ ordBall F (-(m : ℤ)) ∧ β 0 1 ∈ ordBall F (-(m : ℤ) - 1) ∧
      β 1 0 ∈ ordBall F (-(m : ℤ)) ∧ β 1 1 ∈ ordBall F (-(m : ℤ)) := by
  have b00 : iwahori.bd (-((2 * m + 1 : ℕ) : ℤ)) 0 0 = -(m : ℤ) := by
    simp [bd, wt, e]
    omega
  have b01 : iwahori.bd (-((2 * m + 1 : ℕ) : ℤ)) 0 1 = -(m : ℤ) - 1 := by
    simp [bd, wt, e]
    omega
  have b10 : iwahori.bd (-((2 * m + 1 : ℕ) : ℤ)) 1 0 = -(m : ℤ) := by
    simp [bd, wt, e]
  have b11 : iwahori.bd (-((2 * m + 1 : ℕ) : ℤ)) 1 1 = -(m : ℤ) := by
    simp [bd, wt, e]
    omega
  have h00 := hβ 0 0
  have h01 := hβ 0 1
  have h10 := hβ 1 0
  have h11 := hβ 1 1
  rw [b00] at h00
  rw [b01] at h01
  rw [b10] at h10
  rw [b11] at h11
  exact ⟨h00, h01, h10, h11⟩

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
/-- **The discriminant on the Iwahori order.** Let $\beta \in \mathfrak{P}^{-(2m+1)}_{\mathfrak{J}}$ with $\beta_{01} \notin \mathfrak{p}^{-m}_F$ and $\beta_{10} \notin \mathfrak{p}^{1-m}_F$. Then the discriminant of $\beta$ has order $-2m-1$. -/
theorem matDisc_ord_of_iwahori (h2 : (2 : 𝓀[F]) ≠ 0) {m : ℕ} {β : Matrix (Fin 2) (Fin 2) F}
    (hβ : β ∈ radPow F iwahori (-((2 * m + 1 : ℕ) : ℤ))) (h01 : β 0 1 ∉ ordBall F (-(m : ℤ)))
    (h10 : β 1 0 ∉ ordBall F (1 - m)) :
    matDisc F β ≠ 0 ∧ ord F (matDisc F β) = -2 * m - 1 := by
  obtain ⟨e00, e01, e10, e11⟩ := entry_mem_of_mem_radPow_iwahori hβ
  have h20 := two_ne_zero_of_residue h2
  have h40 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h20 h20
  have h010 : β 0 1 ≠ 0 := fun h => h01 (h ▸ zero_mem_ordBall _)
  have h100 : β 1 0 ≠ 0 := fun h => h10 (h ▸ zero_mem_ordBall _)
  have o01 : ord F (β 0 1) = -(m : ℤ) - 1 := by
    have h1 := (mem_ordBall_of_ne_zero h010).1 e01
    have h2' : ¬ (-(m : ℤ) ≤ ord F (β 0 1)) := fun h => h01 (mem_ordBall_of_le h010 h)
    omega
  have o10 : ord F (β 1 0) = -(m : ℤ) := by
    have h1 := (mem_ordBall_of_ne_zero h100).1 e10
    have h2' : ¬ (1 - (m : ℤ) ≤ ord F (β 1 0)) := fun h => h10 (mem_ordBall_of_le h100 h)
    omega
  -- The discriminant has order exactly `-2m-1`.
  have hx0 : 4 * β 0 1 * β 1 0 ≠ 0 := mul_ne_zero (mul_ne_zero h40 h010) h100
  have hxo : ord F (4 * β 0 1 * β 1 0) = -2 * m - 1 := by
    rw [ord_mul (mul_ne_zero h40 h010) h100, ord_mul h40 h010, ord_four_eq_zero h2, o01, o10]
    ring
  have hsub : β 0 0 - β 1 1 ∈ ordBall F (-(m : ℤ)) := by
    rw [sub_eq_add_neg]
    exact add_mem_ordBall e00 (neg_mem_ordBall e11)
  have hy : (β 0 0 - β 1 1) ^ 2 ∈ ordBall F (-2 * m) := by
    rw [pow_two]
    exact ordBall_anti (by omega) (mul_mem_ordBall_add hsub hsub)
  have hDe : matDisc F β = 4 * β 0 1 * β 1 0 + (β 0 0 - β 1 1) ^ 2 := by
    rw [matDisc]
    ring
  rw [hDe]
  by_cases hy0 : (β 0 0 - β 1 1) ^ 2 = 0
  · rw [hy0, add_zero]
    exact ⟨hx0, hxo⟩
  have := (mem_ordBall_of_ne_zero hy0).1 hy
  exact ord_add_of_lt hx0 hy0 (by omega) |>.imp id (fun h => h.trans hxo)

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
/-- **The determinant on the Iwahori order.** Let $\beta \in \mathfrak{P}^{-(2m+1)}_{\mathfrak{J}}$ with $\beta_{01} \notin \mathfrak{p}^{-m}_F$ and $\beta_{10} \notin \mathfrak{p}^{1-m}_F$. Then $\det \beta$ has order $-2m-1$. There is no condition on $p$. -/
theorem det_ord_of_iwahori {m : ℕ} {β : Matrix (Fin 2) (Fin 2) F}
    (hβ : β ∈ radPow F iwahori (-((2 * m + 1 : ℕ) : ℤ))) (h01 : β 0 1 ∉ ordBall F (-(m : ℤ)))
    (h10 : β 1 0 ∉ ordBall F (1 - m)) :
    β 0 0 * β 1 1 - β 0 1 * β 1 0 ≠ 0 ∧ ord F (β 0 0 * β 1 1 - β 0 1 * β 1 0) = -2 * m - 1 := by
  obtain ⟨e00, e01, e10, e11⟩ := entry_mem_of_mem_radPow_iwahori hβ
  have h010 : β 0 1 ≠ 0 := fun h => h01 (h ▸ zero_mem_ordBall _)
  have h100 : β 1 0 ≠ 0 := fun h => h10 (h ▸ zero_mem_ordBall _)
  have o01 : ord F (β 0 1) = -(m : ℤ) - 1 := by
    have h1 := (mem_ordBall_of_ne_zero h010).1 e01
    have h2' : ¬ (-(m : ℤ) ≤ ord F (β 0 1)) := fun h => h01 (mem_ordBall_of_le h010 h)
    omega
  have o10 : ord F (β 1 0) = -(m : ℤ) := by
    have h1 := (mem_ordBall_of_ne_zero h100).1 e10
    have h2' : ¬ (1 - (m : ℤ) ≤ ord F (β 1 0)) := fun h => h10 (mem_ordBall_of_le h100 h)
    omega
  have hx0 : -(β 0 1 * β 1 0) ≠ 0 := neg_ne_zero.2 (mul_ne_zero h010 h100)
  have hxo : ord F (-(β 0 1 * β 1 0)) = -2 * m - 1 := by
    rw [ord_neg, ord_mul h010 h100, o01, o10]
    ring
  have hy : β 0 0 * β 1 1 ∈ ordBall F (-2 * m) :=
    ordBall_anti (by omega) (mul_mem_ordBall_add e00 e11)
  have e : β 0 0 * β 1 1 - β 0 1 * β 1 0 = -(β 0 1 * β 1 0) + β 0 0 * β 1 1 := by ring
  rw [e]
  by_cases hy0 : β 0 0 * β 1 1 = 0
  · rw [hy0, add_zero]
    exact ⟨hx0, hxo⟩
  have := (mem_ordBall_of_ne_zero hy0).1 hy
  exact ord_add_of_lt hx0 hy0 (by omega) |>.imp id (fun h => h.trans hxo)

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
/-- An element of $F$ of odd order is not a square. -/
theorem ne_sq_of_ord_odd {D : F} {k : ℤ} (hD : ord F D = 2 * k + 1) (r : F) : r ^ 2 ≠ D := by
  intro hr
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hr
    rw [← hr, ord_zero'] at hD
    omega
  rw [← hr, pow_two, ord_mul hr0 hr0] at hD
  omega

/-- **The field of a stratum on the Iwahori order.** Let $\beta \in \mathfrak{P}^{-(2m+1)}_{\mathfrak{J}}$ with $\beta_{01} \notin \mathfrak{p}^{-m}_F$ and $\beta_{10} \notin \mathfrak{p}^{1-m}_F$. Let $\delta \in E$ with $\delta^2 = D$, the discriminant of $\beta$, and $\gamma = (\mathrm{tr}\,\beta + \delta) / 2$. Then $E/F$ is totally ramified, $\gamma$ is minimal of level $2m+1$, and there is a basis adapted to $\mathfrak{J}$ in which $\gamma$ has the matrix $\beta$. -/
theorem exists_adapted_of_iwahori (h2 : (2 : 𝓀[F]) ≠ 0) {m : ℕ} {β : Matrix (Fin 2) (Fin 2) F}
    (hβ : β ∈ radPow F iwahori (-((2 * m + 1 : ℕ) : ℤ))) (h01 : β 0 1 ∉ ordBall F (-(m : ℤ)))
    (h10 : β 1 0 ∉ ordBall F (1 - m)) {δ : E} (hδ : δ ^ 2 = algebraMap F E (matDisc F β))
    {γ : E} (hγ : γ = (algebraMap F E (β 0 0 + β 1 1) + δ) / 2) :
    ∃ v : Module.Basis (Fin 2) F E, IsAdapted iwahori v ∧ Algebra.leftMulMatrix v γ = β ∧
      IsMinimalElt F (2 * m + 1) γ := by
  obtain ⟨e00, -, e10, e11⟩ := entry_mem_of_mem_radPow_iwahori hβ
  have h20 := two_ne_zero_of_residue h2
  have h100 : β 1 0 ≠ 0 := fun h => h10 (h ▸ zero_mem_ordBall _)
  have o10 : ord F (β 1 0) = -(m : ℤ) := by
    have h1 := (mem_ordBall_of_ne_zero h100).1 e10
    have h2' : ¬ (1 - (m : ℤ) ≤ ord F (β 1 0)) := fun h => h10 (mem_ordBall_of_le h100 h)
    omega
  have hD := matDisc_ord_of_iwahori h2 hβ h01 h10
  have hδ0 : δ ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, map_eq_zero] at hδ
    exact hD.1 hδ
  have hδord : 2 * ord E δ = ramIdx F E * (-2 * m - 1) := by
    rw [← hD.2, ← ord_algebraMap_eq, ← hδ, pow_two, ord_mul hδ0 hδ0]
    ring
  -- The extension is totally ramified.
  have he : ramIdx F E = 2 := by
    rcases ramIdx_eq_one_or_two (F := F) (E := E) with he | he
    · rw [he] at hδord
      omega
    · exact he
  have hδo : ord E δ = -((2 * m + 1 : ℕ) : ℤ) := by
    rw [he] at hδord
    push_cast
    omega
  have hδF : δ ∉ Set.range (algebraMap F E) := by
    rintro ⟨r, rfl⟩
    rw [ord_algebraMap_eq, he] at hδo
    omega
  have hlift : ∀ x : F, x ∈ ordBall F (-(m : ℤ)) →
      algebraMap F E x ∈ ordBall E (-((2 * m + 1 : ℕ) : ℤ)) := by
    intro x hx
    have := algebraMap_mem_ordBall (E := E) hx
    rw [he] at this
    exact ordBall_anti (by push_cast; omega) this
  have hγm : IsMinimalElt F (2 * m + 1) γ := by
    rw [hγ]
    exact isMinimalElt_of_sq h2 hδ hδF hδo (hlift _ (add_mem_ordBall e00 e11))
  have h10o : ord E (algebraMap F E (β 1 0)) = (1 : ℕ) - ((2 * m + 1 : ℕ) : ℤ) := by
    rw [ord_algebraMap_eq, he, o10]
    push_cast
    ring
  have hwm : IsMinimalElt F 1 ((γ - algebraMap F E (β 0 0)) / algebraMap F E (β 1 0)) :=
    hγm.div_sub h100 h10o (hlift _ e00)
  refine ⟨pairBasis F hwm.not_mem_range, isAdapted_pairBasis hwm rfl he, ?_, hγm⟩
  have h2E : (2 : E) ≠ 0 := by
    rw [← map_ofNat (algebraMap F E) 2]
    exact (map_ne_zero _).2 h20
  exact leftMulMatrix_pairBasis h100 (hγ ▸ root_of_sq_eq_matDisc h2E hδ) _

omit [Algebra.IsSeparable F E] in
/-- **The field of a stratum on the Iwahori order, from a root.** Let $\beta \in \mathfrak{P}^{-(2m+1)}_{\mathfrak{J}}$ with $\beta_{01} \notin \mathfrak{p}^{-m}_F$ and $\beta_{10} \notin \mathfrak{p}^{1-m}_F$, and let $\gamma \in E$ be a root of the characteristic polynomial of $\beta$. Then $E/F$ is totally ramified, $\gamma$ is minimal of level $2m+1$, and there is a basis adapted to $\mathfrak{J}$ in which $\gamma$ has the matrix $\beta$. There is no condition on $p$: the order of $\det \beta$ is $-2m-1$, so `two_mul_ord_root` gives $2 \, \mathrm{ord}_E(\gamma) = e(E|F)(-2m-1)$, which forces $e(E|F) = 2$. -/
theorem exists_adapted_of_iwahori_root {m : ℕ} {β : Matrix (Fin 2) (Fin 2) F}
    (hβ : β ∈ radPow F iwahori (-((2 * m + 1 : ℕ) : ℤ))) (h01 : β 0 1 ∉ ordBall F (-(m : ℤ)))
    (h10 : β 1 0 ∉ ordBall F (1 - m)) {γ : E}
    (hγ : γ ^ 2 - algebraMap F E (β 0 0 + β 1 1) * γ +
      algebraMap F E (β 0 0 * β 1 1 - β 0 1 * β 1 0) = 0) :
    IsTotallyRamifiedExt F E ∧ ∃ v : Module.Basis (Fin 2) F E, IsAdapted iwahori v ∧
      Algebra.leftMulMatrix v γ = β ∧ IsMinimalElt F (2 * m + 1) γ := by
  obtain ⟨e00, -, e10, e11⟩ := entry_mem_of_mem_radPow_iwahori hβ
  have h100 : β 1 0 ≠ 0 := fun h => h10 (h ▸ zero_mem_ordBall _)
  have o10 : ord F (β 1 0) = -(m : ℤ) := by
    have h1 := (mem_ordBall_of_ne_zero h100).1 e10
    have h2' : ¬ (1 - (m : ℤ) ≤ ord F (β 1 0)) := fun h => h10 (mem_ordBall_of_le h100 h)
    omega
  have hD := det_ord_of_iwahori hβ h01 h10
  have htE := algebraMap_mem_ordBall (E := E) (add_mem_ordBall e00 e11)
  have hdE0 : algebraMap F E (β 0 0 * β 1 1 - β 0 1 * β 1 0) ≠ 0 := (map_ne_zero _).2 hD.1
  have hdEo : ord E (algebraMap F E (β 0 0 * β 1 1 - β 0 1 * β 1 0)) =
      ramIdx F E * (-2 * m - 1) := by
    rw [ord_algebraMap_eq, hD.2]
  -- The extension is totally ramified.
  have he : ramIdx F E = 2 := by
    rcases ramIdx_eq_one_or_two (F := F) (E := E) with he | he
    · exfalso
      rw [he] at htE hdEo
      have h := two_mul_ord_root htE hdE0 (by rw [hdEo]; omega) hγ
      rw [hdEo] at h
      omega
    · exact he
  rw [he] at htE hdEo
  have hγ2 := two_mul_ord_root htE hdE0 (by rw [hdEo]; omega) hγ
  rw [hdEo] at hγ2
  have hγo : ord E γ = -((2 * m + 1 : ℕ) : ℤ) := by
    push_cast at hγ2 ⊢
    omega
  have hγ0 : γ ≠ 0 := by
    rintro rfl
    apply hdE0
    simpa using hγ
  have hr : IsTotallyRamifiedExt F E := isTotallyRamifiedExt_iff_ramIdx.2 he
  have hγm : IsMinimalElt F (2 * m + 1) γ := isMinimalElt_of_ramified hr ⟨m, rfl⟩ hγ0 hγo
  have hlift : ∀ x : F, x ∈ ordBall F (-(m : ℤ)) →
      algebraMap F E x ∈ ordBall E (-((2 * m + 1 : ℕ) : ℤ)) := by
    intro x hx
    have := algebraMap_mem_ordBall (E := E) hx
    rw [he] at this
    exact ordBall_anti (by push_cast; omega) this
  have h10o : ord E (algebraMap F E (β 1 0)) = (1 : ℕ) - ((2 * m + 1 : ℕ) : ℤ) := by
    rw [ord_algebraMap_eq, he, o10]
    push_cast
    ring
  have hwm : IsMinimalElt F 1 ((γ - algebraMap F E (β 0 0)) / algebraMap F E (β 1 0)) :=
    hγm.div_sub h100 h10o (hlift _ e00)
  exact ⟨hr, pairBasis F hwm.not_mem_range, isAdapted_pairBasis hwm rfl he,
    leftMulMatrix_pairBasis h100 hγ _, hγm⟩

end Cases

section Field

open Polynomial IntermediateField Langlands.WeilGroup Langlands.WeilGroup.FiniteExt

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- **A quadratic field with a square root.** If $D \in K$ is not a square, then there is a quadratic extension $L \subseteq \bar K$ of $K$ and $\delta \in L$ with $\delta^2 = D$. -/
theorem exists_quadratic_sq_eq {D : K} (hD : ∀ r : K, r ^ 2 ≠ D) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (_ : Algebra.IsQuadraticExtension K L)
      (δ : L), δ ^ 2 = algebraMap K L D := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) D) two_pos
  have hirr : Irreducible (X ^ 2 - C D) := irreducible_X_pow_sub_C_of_prime Nat.prime_two hD
  have hmon : (X ^ 2 - C D : K[X]).Monic := monic_X_pow_sub_C D two_ne_zero
  have hev : aeval z (X ^ 2 - C D) = 0 := by simp [hz]
  have hmin : X ^ 2 - C D = minpoly K z := minpoly.eq_of_irreducible_of_monic hirr hev hmon
  have hint : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  have hfin : Module.finrank K K⟮z⟯ = 2 := by
    rw [IntermediateField.adjoin.finrank hint, ← hmin, natDegree_X_pow_sub_C]
  refine ⟨K⟮z⟯, { toFree := Module.Free.of_divisionRing K _, finrank_eq_two' := hfin },
    ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩, ?_⟩
  apply Subtype.ext
  simp [hz]

/-- **The field of a stratum on the maximal order, inside $\bar K$.** Let $\beta \in \mathfrak{P}^{-n}_{\mathfrak{M}}$ be such that $r^2 - D \notin \mathfrak{p}^{1-2n}_K$ for each $r \in \mathfrak{p}^{-n}_K$, where $D$ is the discriminant of $\beta$. Then there are a quadratic extension $L \subseteq \bar K$, a basis of $L$ adapted to $\mathfrak{M}$ and $\gamma \in L$ minimal of level $n$ whose matrix is $\beta$. -/
theorem exists_field_of_maximal (h2 : (2 : 𝓀[K]) ≠ 0) {n : ℕ} {β : Matrix (Fin 2) (Fin 2) K}
    (hβ : β ∈ radPow K maximal (-(n : ℤ)))
    (hD : ∀ r ∈ ordBall K (-(n : ℤ)), r ^ 2 - matDisc K β ∉ ordBall K (1 - 2 * n)) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (_ : Algebra.IsQuadraticExtension K L)
      (v : Module.Basis (Fin 2) K L) (γ : L), IsAdapted maximal v ∧
        Algebra.leftMulMatrix v γ = β ∧ IsMinimalElt K n γ := by
  obtain ⟨L, _, δ, hδ⟩ := exists_quadratic_sq_eq (matDisc_ne_sq_of_maximal h2 hβ hD)
  have := isSeparable_of_two_ne_zero K L (two_ne_zero_of_residue h2)
  obtain ⟨v, hv, hmat, hmin⟩ := exists_adapted_of_maximal h2 hβ hD hδ rfl
  exact ⟨L, inferInstance, v, _, hv, hmat, hmin⟩

/-- **The field of a stratum on the maximal order, from a root, inside $\bar K$.** Let $\beta \in \mathfrak{P}^{-n}_{\mathfrak{M}}$ be such that the characteristic polynomial $f$ of $\beta$ has no root in $\mathfrak{p}^{-n}_K$ modulo $\mathfrak{p}^{1-2n}_K$. Let $\gamma \in \bar K$ be a root of $f$ and put $L = K(\gamma)$. Then $L/K$ is quadratic, separable and unramified, $\gamma$ is minimal of level $n$, and $L$ has a basis adapted to $\mathfrak{M}$ in which $\gamma$ has the matrix $\beta$. There is no condition on $p$.

A root of $f$ in $K$ is in $\mathfrak{p}^{-n}_K$, so $f$ has no root in $K$ and is irreducible. If $f$ is not separable, then $2 = 0$ in $K$ and $\mathrm{tr}\, \beta = 0$. Then a square root of $-\det \beta$ modulo $\mathfrak{p}^{1-2n}_K$, which exists because squaring is onto on $k_K$, is a root of $f$ modulo $\mathfrak{p}^{1-2n}_K$. -/
theorem exists_field_of_maximal_root {n : ℕ} {β : Matrix (Fin 2) (Fin 2) K}
    (hβ : β ∈ radPow K maximal (-(n : ℤ)))
    (hD : ∀ r ∈ ordBall K (-(n : ℤ)), r ^ 2 - (β 0 0 + β 1 1) * r +
      (β 0 0 * β 1 1 - β 0 1 * β 1 0) ∉ ordBall K (1 - 2 * n)) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (_ : Algebra.IsQuadraticExtension K L)
      (_ : Algebra.IsSeparable K L) (v : Module.Basis (Fin 2) K L) (γ : L),
      IsUnramifiedExt K L ∧ IsAdapted maximal v ∧ Algebra.leftMulMatrix v γ = β ∧
        IsMinimalElt K n γ := by
  have hent := entry_mem_of_mem_radPow_maximal hβ
  have htm : β 0 0 + β 1 1 ∈ ordBall K (-(n : ℤ)) := add_mem_ordBall (hent 0 0) (hent 1 1)
  have hdm : β 0 0 * β 1 1 - β 0 1 * β 1 0 ∈ ordBall K (2 * -(n : ℤ)) := by
    rw [sub_eq_add_neg]
    exact add_mem_ordBall (mem_ordBall_congr (by ring) (mul_mem_ordBall_add (hent 0 0) (hent 1 1)))
      (neg_mem_ordBall (mem_ordBall_congr (by ring) (mul_mem_ordBall_add (hent 0 1) (hent 1 0))))
  set t := β 0 0 + β 1 1 with ht
  set d := β 0 0 * β 1 1 - β 0 1 * β 1 0 with hd
  set f : K[X] := X ^ 2 - C t * X + C d with hf
  have hfdeg : f.natDegree = 2 := by
    rw [hf]
    compute_degree!
  have hfmon : f.Monic := by
    rw [hf]
    monicity!
  have hnoroot : ∀ r : K, ¬ f.IsRoot r := by
    intro r hr
    have hr' : r ^ 2 - t * r + d = 0 := by simpa [hf] using hr
    exact hD r (mem_ordBall_of_root htm hdm hr') (by rw [hr']; exact zero_mem_ordBall _)
  have hirr : Irreducible f :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hfdeg]; decide) hnoroot
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) f
    (degree_pos_of_irreducible hirr).ne'
  have hzroot : z ^ 2 - algebraMap K (AlgebraicClosure K) t * z +
      algebraMap K (AlgebraicClosure K) d = 0 := by
    simpa [hf] using hz
  have hmin : f = minpoly K z := minpoly.eq_of_irreducible_of_monic hirr hz hfmon
  have hint : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  have hfin : Module.finrank K K⟮z⟯ = 2 := by
    rw [IntermediateField.adjoin.finrank hint, ← hmin, hfdeg]
  have : Algebra.IsQuadraticExtension K K⟮z⟯ :=
    { toFree := Module.Free.of_divisionRing K _, finrank_eq_two' := hfin }
  have hsep : Algebra.IsSeparable K K⟮z⟯ := by
    rw [IntermediateField.isSeparable_adjoin_simple_iff_isSeparable, IsSeparable, ← hmin,
      separable_iff_derivative_ne_zero hirr]
    intro hder
    have h0 := congrArg (fun q => q.coeff 0) hder
    have h1 := congrArg (fun q => q.coeff 1) hder
    simp only [hf, coeff_derivative, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X,
      coeff_C, coeff_zero] at h0 h1
    norm_num at h0 h1
    have h2K : (2 : 𝓀[K]) = 0 := by
      by_contra h
      exact two_ne_zero_of_residue h h1
    set p : K := (unif K : K) ^ n with hp
    have hp0 : p ≠ 0 := pow_ne_zero _ (unif K).ne_zero
    have hpo : ord K p = n := by
      rw [hp, ← zpow_natCast, ord_zpow, ord_unif]
      ring
    have hb : -(p * p * d) ∈ ordBall K 0 := by
      refine neg_mem_ordBall (mem_ordBall_congr (by ring) (mul_mem_ordBall_add
        (mul_mem_ordBall_add (mem_ordBall_of_le hp0 hpo.ge) (mem_ordBall_of_le hp0 hpo.ge)) hdm))
    obtain ⟨a, ha, hab⟩ := exists_sq_sub_mem_ordBall_one h2K hb
    have hpi : p⁻¹ ∈ ordBall K (-(n : ℤ)) :=
      mem_ordBall_of_le (inv_ne_zero hp0) (by rw [ord_inv hp0, hpo])
    have hr : p⁻¹ * a ∈ ordBall K (-(n : ℤ)) :=
      mem_ordBall_congr (by ring) (mul_mem_ordBall_add hpi ha)
    apply hD _ hr
    have e : (p⁻¹ * a) ^ 2 - t * (p⁻¹ * a) + d = p⁻¹ * p⁻¹ * (a ^ 2 - -(p * p * d)) := by
      rw [show t = 0 by simpa using h0]
      field_simp
      ring
    rw [e]
    exact mem_ordBall_congr (by ring) (mul_mem_ordBall_add (mul_mem_ordBall_add hpi hpi) hab)
  let γ : K⟮z⟯ := ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩
  have hγ : γ ^ 2 - algebraMap K K⟮z⟯ t * γ + algebraMap K K⟮z⟯ d = 0 := by
    apply Subtype.ext
    simpa using hzroot
  obtain ⟨hu, v, hv, hmat, hγm⟩ := exists_adapted_of_maximal_root hβ hD hγ
  exact ⟨K⟮z⟯, inferInstance, hsep, v, γ, hu, hv, hmat, hγm⟩

/-- **The field of a stratum on the Iwahori order, inside $\bar K$.** Let $\beta \in \mathfrak{P}^{-(2m+1)}_{\mathfrak{J}}$ with $\beta_{01} \notin \mathfrak{p}^{-m}_K$ and $\beta_{10} \notin \mathfrak{p}^{1-m}_K$. Then there are a quadratic extension $L \subseteq \bar K$, a basis of $L$ adapted to $\mathfrak{J}$ and $\gamma \in L$ minimal of level $2m+1$ whose matrix is $\beta$. -/
theorem exists_field_of_iwahori (h2 : (2 : 𝓀[K]) ≠ 0) {m : ℕ} {β : Matrix (Fin 2) (Fin 2) K}
    (hβ : β ∈ radPow K iwahori (-((2 * m + 1 : ℕ) : ℤ))) (h01 : β 0 1 ∉ ordBall K (-(m : ℤ)))
    (h10 : β 1 0 ∉ ordBall K (1 - m)) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (_ : Algebra.IsQuadraticExtension K L)
      (v : Module.Basis (Fin 2) K L) (γ : L), IsAdapted iwahori v ∧
        Algebra.leftMulMatrix v γ = β ∧ IsMinimalElt K (2 * m + 1) γ := by
  have hD := matDisc_ord_of_iwahori h2 hβ h01 h10
  obtain ⟨L, _, δ, hδ⟩ := exists_quadratic_sq_eq (ne_sq_of_ord_odd (k := -(m : ℤ) - 1)
    (by rw [hD.2]; ring))
  have := isSeparable_of_two_ne_zero K L (two_ne_zero_of_residue h2)
  obtain ⟨v, hv, hmat, hmin⟩ := exists_adapted_of_iwahori h2 hβ h01 h10 hδ rfl
  exact ⟨L, inferInstance, v, _, hv, hmat, hmin⟩

/-- **The field of a stratum on the Iwahori order, from a root, inside $\bar K$.** Let $\beta \in \mathfrak{P}^{-(2m+1)}_{\mathfrak{J}}$ with $\beta_{01} \notin \mathfrak{p}^{-m}_K$ and $\beta_{10} \notin \mathfrak{p}^{1-m}_K$. Let $\gamma \in \bar K$ be a root of the characteristic polynomial $f$ of $\beta$ and put $L = K(\gamma)$. Then $L/K$ is quadratic and totally ramified, $\gamma$ is minimal of level $2m+1$, and $L$ has a basis adapted to $\mathfrak{J}$ in which $\gamma$ has the matrix $\beta$. There is no condition on $p$, and $L/K$ need not be separable. The polynomial $f$ has no root in $K$: by `two_mul_ord_root`, a root $r$ has $2 \, \mathrm{ord}(r) = \mathrm{ord}(\det \beta) = -2m-1$. -/
theorem exists_field_of_iwahori_root {m : ℕ} {β : Matrix (Fin 2) (Fin 2) K}
    (hβ : β ∈ radPow K iwahori (-((2 * m + 1 : ℕ) : ℤ))) (h01 : β 0 1 ∉ ordBall K (-(m : ℤ)))
    (h10 : β 1 0 ∉ ordBall K (1 - m)) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (_ : Algebra.IsQuadraticExtension K L)
      (v : Module.Basis (Fin 2) K L) (γ : L), IsTotallyRamifiedExt K L ∧ IsAdapted iwahori v ∧
        Algebra.leftMulMatrix v γ = β ∧ IsMinimalElt K (2 * m + 1) γ := by
  obtain ⟨e00, -, -, e11⟩ := entry_mem_of_mem_radPow_iwahori hβ
  have htm : β 0 0 + β 1 1 ∈ ordBall K (-(m : ℤ)) := add_mem_ordBall e00 e11
  have hD := det_ord_of_iwahori hβ h01 h10
  set t := β 0 0 + β 1 1 with ht
  set d := β 0 0 * β 1 1 - β 0 1 * β 1 0 with hd
  set f : K[X] := X ^ 2 - C t * X + C d with hf
  have hfdeg : f.natDegree = 2 := by
    rw [hf]
    compute_degree!
  have hfmon : f.Monic := by
    rw [hf]
    monicity!
  have hnoroot : ∀ r : K, ¬ f.IsRoot r := by
    intro r hr
    have hr' : r ^ 2 - t * r + d = 0 := by simpa [hf] using hr
    have h := two_mul_ord_root htm hD.1 (by rw [hD.2]; omega) hr'
    rw [hD.2] at h
    omega
  have hirr : Irreducible f :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hfdeg]; decide) hnoroot
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) f
    (degree_pos_of_irreducible hirr).ne'
  have hzroot : z ^ 2 - algebraMap K (AlgebraicClosure K) t * z +
      algebraMap K (AlgebraicClosure K) d = 0 := by
    simpa [hf] using hz
  have hmin : f = minpoly K z := minpoly.eq_of_irreducible_of_monic hirr hz hfmon
  have hint : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  have hfin : Module.finrank K K⟮z⟯ = 2 := by
    rw [IntermediateField.adjoin.finrank hint, ← hmin, hfdeg]
  have : Algebra.IsQuadraticExtension K K⟮z⟯ :=
    { toFree := Module.Free.of_divisionRing K _, finrank_eq_two' := hfin }
  let γ : K⟮z⟯ := ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩
  have hγ : γ ^ 2 - algebraMap K K⟮z⟯ t * γ + algebraMap K K⟮z⟯ d = 0 := by
    apply Subtype.ext
    simpa using hzroot
  obtain ⟨hr, v, hv, hmat, hγm⟩ := exists_adapted_of_iwahori_root hβ h01 h10 hγ
  exact ⟨K⟮z⟯, inferInstance, v, γ, hr, hv, hmat, hγm⟩

end Field

end Langlands.LocalGL2
