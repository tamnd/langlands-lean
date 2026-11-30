/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.TypeIntertwining

/-!
# Comparison of two minimal strata

Let $(\mathfrak{A}, n, \alpha)$ and $(\mathfrak{A}', n', \alpha')$ be minimal strata, with $\alpha \in E$ and $\alpha' \in E'$ for quadratic extensions $E$ and $E'$ of $F$. Put $m = [n/2] + 1$ and $m' = [n'/2] + 1$. The element $g \in GL_2(F)$ intertwines $\psi_\alpha$ with $\psi_{\alpha'}$ when $\psi_{\alpha'}(g x g^{-1}) = \psi_\alpha(x)$ for each $x \in U^m_{\mathfrak{A}}$ of determinant $1$ with $g x g^{-1} \in U^{m'}_{\mathfrak{A}'}$. Then $\mathfrak{A}' = \mathfrak{A}$, $n' = n$ and $g \in \mathfrak{K}_{\mathfrak{A}}$ (BH 15.7). This is the argument of `Langlands.LocalGL2.TameDatum.A_eq_and_level_eq_of_intertwinesWith` for strata of any parity, so it applies to the types of even level as well.

## Main definitions

* `Langlands.LocalGL2.IntertwinesPsi`: $g$ intertwines $\psi_\alpha$ with $\psi_{\alpha'}$ on the elements of determinant $1$.

## Main results

* `Langlands.LocalGL2.IsMinimalElt.odd_of_ramIdx_eq_two`: over a ramified extension, a minimal element has odd level.
* `Langlands.LocalGL2.IntertwinesPsi.A_eq_and_level_eq`: intertwining strata have the same order and level, and $g \in \mathfrak{K}_{\mathfrak{A}}$.

## Proof notes

A minimal element over a ramified extension has odd level, because $k_E = k_F$ lets one subtract an element of $F$ from $\varpi_F^{n/2} \alpha$. So a stratum for the Iwahori order has odd level, and the border cases are those of `Langlands.LocalGL2.TameDatum.false_of_maximal_iwahori`. The rest is `Langlands.LocalGL2.eq_and_mem_normalizer_of_forall_psiAlphaFun`, with $\psi_\alpha$ trivial on $U^{n+1}_{\mathfrak{A}}$.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, 15.7 and §20.
-/

namespace Langlands.LocalGL2

open LocalGL1 ValuativeRel ChainOrder

universe u v

section Parity

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]
  [Algebra.IsQuadraticExtension F E]

/-- **A minimal element over a ramified extension has odd level.** Write $n = 2k$. Then $\varpi_F^k \alpha$ is integral, so it is congruent to some $c \in \mathcal{O}_F$ modulo $\mathfrak{p}_E$, and $\alpha - c \varpi_F^{-k} \in \mathfrak{p}^{1-n}_E$. -/
theorem IsMinimalElt.odd_of_ramIdx_eq_two {n : ℕ} {α : E} (hα : IsMinimalElt F n α)
    (he : ramIdx F E = 2) : Odd n := by
  by_contra hodd
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.1 hodd
  have hr : IsTotallyRamifiedExt F E := isTotallyRamifiedExt_iff_ramIdx.2 he
  set t : F := (unif F : F) ^ (k : ℤ) with ht
  have ht0 : t ≠ 0 := zpow_ne_zero _ (Units.ne_zero _)
  have hti : algebraMap F E t⁻¹ ∈ ordBall E (-(2 * k : ℤ)) := by
    refine mem_ordBall_of_le ((map_ne_zero _).2 (inv_ne_zero ht0)) ?_
    rw [ord_algebraMap_eq, he, ht, ← zpow_neg, ord_zpow, ord_unif]
    omega
  have hto : algebraMap F E t ∈ ordBall E (2 * k : ℤ) := by
    refine mem_ordBall_of_le ((map_ne_zero _).2 ht0) ?_
    rw [ord_algebraMap_eq, he, ht, ord_zpow, ord_unif]
    omega
  have hβ : α * algebraMap F E t ∈ ordBall E 0 := by
    have := mul_mem_ordBall_add hα.1 hto
    refine mem_ordBall_congr ?_ this
    omega
  obtain ⟨c, -, hc⟩ := exists_sub_mem_ordBall_one hr hβ
  apply hα.2 (c * t⁻¹)
  have h1 := mul_mem_ordBall_add hc hti
  have e : (α * algebraMap F E t - algebraMap F E c) * algebraMap F E t⁻¹ =
      α - algebraMap F E (c * t⁻¹) := by
    rw [map_mul, sub_mul, mul_assoc, ← map_mul, mul_inv_cancel₀ ht0, map_one, mul_one]
  rw [e] at h1
  refine mem_ordBall_congr ?_ h1
  omega

/-- **A stratum for the Iwahori order has odd level.** -/
theorem IsMinimalElt.odd_of_iwahori {n : ℕ} {α : E} {v : Module.Basis (Fin 2) F E}
    (hv : IsAdapted iwahori v) (hα : IsMinimalElt F n α) : Odd n :=
  hα.odd_of_ramIdx_eq_two (by rw [hv.ramIdx_eq]; rfl)

/-- **A stratum of even level is for the maximal order.** -/
theorem IsMinimalElt.eq_maximal_of_even {n : ℕ} {α : E} {A : ChainOrder}
    {v : Module.Basis (Fin 2) F E} (hv : IsAdapted A v) (hα : IsMinimalElt F n α)
    (hn : 2 * (n / 2) = n) : A = maximal := by
  cases A with
  | maximal => rfl
  | iwahori =>
    obtain ⟨k, hk⟩ := hα.odd_of_iwahori hv
    omega

end Parity

section Compare

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

variable (F) in
/-- **Intertwining of $\psi_\alpha$ with $\psi_{\alpha'}$ on the elements of determinant $1$.** For each $x \in U^m_{\mathfrak{A}}$ of determinant $1$ with $g x g^{-1} \in U^{m'}_{\mathfrak{A}'}$, where $m = [n/2] + 1$ and $m' = [n'/2] + 1$, one has $\psi_{\alpha'}(g x g^{-1}) = \psi_\alpha(x)$. -/
def IntertwinesPsi (ψ ψ' : AddChar F ℂ) (A A' : ChainOrder) (n n' : ℕ)
    (X X' : Matrix (Fin 2) (Fin 2) F) (g : GL (Fin 2) F) : Prop :=
  ∀ x ∈ unitsFilt F A (n / 2 + 1), Matrix.GeneralLinearGroup.det x = 1 →
    g * x * g⁻¹ ∈ unitsFilt F A' (n' / 2 + 1) → psiAlphaFun F ψ' X' (g * x * g⁻¹) = psiAlphaFun F ψ X x

variable {ψ ψ' : AddChar F ℂ} {A A' : ChainOrder} {n n' : ℕ} {X X' : Matrix (Fin 2) (Fin 2) F}
  {g : GL (Fin 2) F}

/-- The intertwining relation is symmetric, with $g^{-1}$ in place of $g$. -/
theorem IntertwinesPsi.symm (h : IntertwinesPsi F ψ ψ' A A' n n' X X' g) :
    IntertwinesPsi F ψ' ψ A' A n' n X' X g⁻¹ := by
  intro x hx hdet hx'
  have e : g * (g⁻¹ * x * g⁻¹⁻¹) * g⁻¹ = x := by group
  have hdet' : Matrix.GeneralLinearGroup.det (g⁻¹ * x * g⁻¹⁻¹) = 1 := by
    rw [map_mul, map_mul, hdet, mul_one, inv_inv, map_inv, inv_mul_cancel]
  have := h _ hx' hdet' (by rw [e]; exact hx)
  rw [e] at this
  exact this.symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The determinant of a conjugate of an element of determinant $1$ is $1$. -/
theorem det_conj_eq_one {x : GL (Fin 2) F} (hdet : Matrix.GeneralLinearGroup.det x = 1)
    (g : GL (Fin 2) F) : Matrix.GeneralLinearGroup.det (g * x * g⁻¹) = 1 := by
  rw [map_mul, map_mul, hdet, mul_one, map_inv, mul_inv_cancel]

/-- The function $\psi_\alpha$ is trivial on $U^{n+1}_{\mathfrak{A}}$. -/
theorem psiAlphaFun_eq_one_of_mem (hψ : IsConductor ψ (-1)) (hX : X ∈ radPow F A (-(n : ℤ)))
    {x : GL (Fin 2) F} (hx : x ∈ unitsFilt F A (n + 1)) : psiAlphaFun F ψ X x = 1 := by
  have h := (mem_unitsFilt_iff (by omega)).1 hx
  exact hψ.trivial _ (by rw [neg_neg]; exact trace_mul_mem_ordBall_one (by push_cast; omega) hX h)

/-- **The intertwining condition on the target.** If $U^{k_0}_{\mathfrak{A}'} \subseteq U^{n+1}_{\mathfrak{A}}$, then $\psi_{\alpha'}(g x g^{-1}) = 1$ for each $x \in U^{k_0}_{\mathfrak{A}'}$ of determinant $1$ with $g x g^{-1} \in U^{m'}_{\mathfrak{A}'}$. -/
theorem IntertwinesPsi.eq_one (h : IntertwinesPsi F ψ ψ' A A' n n' X X' g)
    (hψ : IsConductor ψ (-1)) (hX : X ∈ radPow F A (-(n : ℤ))) {k₀ : ℕ}
    (hk : unitsFilt F A' k₀ ≤ unitsFilt F A (n + 1)) :
    ∀ x ∈ unitsFilt F A' k₀, Matrix.GeneralLinearGroup.det x = 1 →
      g * x * g⁻¹ ∈ unitsFilt F A' (n' / 2 + 1) → psiAlphaFun F ψ' X' (g * x * g⁻¹) = 1 := by
  intro x hx hdet hx'
  rw [h x (unitsFilt_anti (by omega) (hk hx)) hdet hx']
  exact psiAlphaFun_eq_one_of_mem hψ hX (hk hx)

variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]
variable {E' : Type v} [Field E'] [ValuativeRel E'] [TopologicalSpace E']
  [IsNonarchimedeanLocalField E'] [Algebra F E'] [Valuation.HasExtension (valuation F) (valuation E')]
variable {v : Module.Basis (Fin 2) F E} {v' : Module.Basis (Fin 2) F E'} {α : E} {α' : E'}

/-- **Intertwining strata of one order have the same level** (BH 15.7). -/
theorem IntertwinesPsi.level_eq_of_A_eq (hψ : IsConductor ψ (-1)) (hψ' : IsConductor ψ' (-1))
    (hv : IsAdapted A v) (hv' : IsAdapted A v') (hα : IsMinimalElt F n α)
    (hα' : IsMinimalElt F n' α') (hX : Algebra.leftMulMatrix v α ∈ radPow F A (-(n : ℤ)))
    (hX' : Algebra.leftMulMatrix v' α' ∈ radPow F A (-(n' : ℤ))) (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (h : IntertwinesPsi F ψ ψ' A A n n' (Algebra.leftMulMatrix v α)
      (Algebra.leftMulMatrix v' α') g) :
    n' = n ∧ g ∈ normalizer F A := by
  by_cases hle : n ≤ n'
  · obtain ⟨hk, hgN⟩ := eq_and_mem_normalizer_of_forall_psiAlphaFun ψ' hψ' hv' hα'
      (m := n' / 2 + 1) (k₀ := n + 1) (by omega) (by omega) (by omega) (by omega)
      (h.eq_one hψ hX le_rfl)
    exact ⟨by omega, hgN⟩
  · obtain ⟨hk, -⟩ := eq_and_mem_normalizer_of_forall_psiAlphaFun ψ hψ hv hα
      (m := n / 2 + 1) (k₀ := n' + 1) (by omega) (by omega) (by omega) (by omega)
      (h.symm.eq_one hψ' hX' le_rfl)
    omega

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Valuation.HasExtension (valuation F) (valuation E)] in
/-- The first border case: $\mathfrak{A}$ maximal of level $n$, $\mathfrak{A}'$ Iwahori of level $n' = 2n + 1$ and $g \in \mathfrak{K}_{\mathfrak{J}}$. The test elements are $\begin{pmatrix} 1 & 0 \\ c & 1 \end{pmatrix}$ with $c \in \mathfrak{p}^{n+1}_F$. -/
theorem IntertwinesPsi.false_of_eq_two_mul_add_one (hψ : IsConductor ψ (-1))
    (hψ' : IsConductor ψ' (-1)) (hv' : IsAdapted iwahori v') (hα' : IsMinimalElt F n' α')
    (hX : Algebra.leftMulMatrix v α ∈ radPow F maximal (-(n : ℤ))) (hn : 1 ≤ n)
    (h : IntertwinesPsi F ψ ψ' maximal iwahori n n' (Algebra.leftMulMatrix v α)
      (Algebra.leftMulMatrix v' α') g) (hn' : n' = 2 * n + 1)
    (hgN : g ∈ normalizer F iwahori) : False := by
  have hY : Algebra.leftMulMatrix v α 0 1 ∈ ordBall F (-(n : ℤ)) :=
    mem_ordBall_congr (by simp [ChainOrder.bd, ChainOrder.wt, ChainOrder.e]) (hX 0 1)
  have key : (((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
      Algebra.leftMulMatrix v' α' * (g : Matrix (Fin 2) (Fin 2) F)) 0 1 ∈
        ordBall F (-(n : ℤ)) := by
    refine mem_ordBall_of_forall_psi_mul_eq hψ hψ' hY fun c hc => ?_
    have hx : lowerGL F c ∈ unitsFilt F maximal (n / 2 + 1) := by
      refine lowerGL_mem_unitsFilt_of_one_le (by omega) (ordBall_anti ?_ hc)
      simp [ChainOrder.bd, ChainOrder.wt, ChainOrder.e]
      omega
    have hx' : g * lowerGL F c * g⁻¹ ∈ unitsFilt F iwahori (n' / 2 + 1) := by
      rw [hn']
      refine conj_mem_unitsFilt_of_mem_normalizer hgN (by omega)
        (lowerGL_mem_unitsFilt_of_one_le (by omega) (ordBall_anti ?_ hc))
      simp [ChainOrder.bd, ChainOrder.wt, ChainOrder.e]
      omega
    have e := h _ hx (det_lowerGL c) hx'
    rw [psiAlphaFun_conj_eq_conj, psiAlphaFun_lowerGL, psiAlphaFun_lowerGL] at e
    exact e
  refine conj_apply_not_mem_ordBall hv' hα' hgN (by decide : (0 : Fin 2) ≠ 1) ?_
  rw [hn']
  refine mem_ordBall_congr ?_ key
  simp [ChainOrder.bd, ChainOrder.wt, ChainOrder.e]
  omega

omit [ValuativeRel E'] [TopologicalSpace E'] [IsNonarchimedeanLocalField E']
  [Valuation.HasExtension (valuation F) (valuation E')] in
/-- The second border case: $\mathfrak{A}$ maximal of level $n$, $\mathfrak{A}'$ Iwahori of level $n' = 2n - 1$ and $g^{-1} \in \mathfrak{K}_{\mathfrak{M}}$. The test elements are $g^{-1} \begin{pmatrix} 1 & c \\ 0 & 1 \end{pmatrix} g$ with $c \in \mathfrak{p}^n_F$. -/
theorem IntertwinesPsi.false_of_add_one_eq_two_mul (hψ : IsConductor ψ (-1))
    (hψ' : IsConductor ψ' (-1)) (hv : IsAdapted maximal v) (hα : IsMinimalElt F n α)
    (hX' : Algebra.leftMulMatrix v' α' ∈ radPow F iwahori (-(n' : ℤ))) (hn : 1 ≤ n)
    (h : IntertwinesPsi F ψ ψ' maximal iwahori n n' (Algebra.leftMulMatrix v α)
      (Algebra.leftMulMatrix v' α') g) (hn' : n' + 1 = 2 * n)
    (hgN : g⁻¹ ∈ normalizer F maximal) : False := by
  have hY : Algebra.leftMulMatrix v' α' 1 0 ∈ ordBall F (1 - (n : ℤ)) := by
    refine mem_ordBall_congr ?_ (hX' 1 0)
    simp [ChainOrder.bd, ChainOrder.wt, ChainOrder.e]
    omega
  have key : ((((g⁻¹)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
      Algebra.leftMulMatrix v α * ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) 1 0 ∈
        ordBall F (1 - (n : ℤ)) := by
    refine mem_ordBall_of_forall_psi_mul_eq hψ' hψ hY fun c hc => ?_
    have hz : upperGL F c ∈ unitsFilt F iwahori (n' / 2 + 1) := by
      refine upperGL_mem_unitsFilt_of_one_le (by omega) (ordBall_anti ?_ hc)
      simp [ChainOrder.bd, ChainOrder.wt, ChainOrder.e]
      omega
    have hx : g⁻¹ * upperGL F c * g⁻¹⁻¹ ∈ unitsFilt F maximal (n / 2 + 1) := by
      refine conj_mem_unitsFilt_of_mem_normalizer hgN (by omega)
        (upperGL_mem_unitsFilt_of_one_le (by omega) (ordBall_anti ?_ hc))
      simp [ChainOrder.bd, ChainOrder.wt, ChainOrder.e]
      omega
    have hgx : g * (g⁻¹ * upperGL F c * g⁻¹⁻¹) * g⁻¹ = upperGL F c := by group
    have hdet : Matrix.GeneralLinearGroup.det (g⁻¹ * upperGL F c * g⁻¹⁻¹) = 1 :=
      det_conj_eq_one (det_upperGL c) _
    have e := h _ hx hdet (by rw [hgx]; exact hz)
    rw [hgx, psiAlphaFun_conj_eq_conj, psiAlphaFun_upperGL, psiAlphaFun_upperGL] at e
    exact e.symm
  refine conj_apply_not_mem_ordBall hv hα hgN (by decide : (1 : Fin 2) ≠ 0) ?_
  refine mem_ordBall_congr ?_ key
  simp [ChainOrder.bd, ChainOrder.wt, ChainOrder.e]

/-- **No intertwining between the two orders** (BH 15.7). A stratum for the maximal order and a stratum for the Iwahori order do not intertwine. -/
theorem IntertwinesPsi.false_of_maximal_iwahori [Algebra.IsQuadraticExtension F E'] (hψ : IsConductor ψ (-1))
    (hψ' : IsConductor ψ' (-1)) (hv : IsAdapted maximal v) (hv' : IsAdapted iwahori v')
    (hα : IsMinimalElt F n α) (hα' : IsMinimalElt F n' α')
    (hX : Algebra.leftMulMatrix v α ∈ radPow F maximal (-(n : ℤ)))
    (hX' : Algebra.leftMulMatrix v' α' ∈ radPow F iwahori (-(n' : ℤ))) (hn : 1 ≤ n)
    (h : IntertwinesPsi F ψ ψ' maximal iwahori n n' (Algebra.leftMulMatrix v α)
      (Algebra.leftMulMatrix v' α') g) : False := by
  obtain ⟨k', hk'⟩ := hα'.odd_of_iwahori hv'
  by_cases hle : 2 * n + 1 ≤ n'
  · have hinc : unitsFilt F iwahori (2 * (n + 1)) ≤ unitsFilt F maximal (n + 1) :=
      unitsFilt_iwahori_le_maximal (by omega)
    obtain ⟨hk, hgN⟩ := eq_and_mem_normalizer_of_forall_psiAlphaFun ψ' hψ' hv' hα'
      (m := n' / 2 + 1) (by omega) (by omega) (by omega) (by omega) (h.eq_one hψ hX hinc)
    exact h.false_of_eq_two_mul_add_one hψ hψ' hv' hα' hX hn (by omega) hgN
  · have hinc : unitsFilt F maximal (k' + 2) ≤ unitsFilt F iwahori (n' + 1) :=
      (unitsFilt_maximal_le_iwahori (k' + 1)).trans (unitsFilt_anti (by omega))
    obtain ⟨hk, hgN⟩ := eq_and_mem_normalizer_of_forall_psiAlphaFun ψ hψ hv hα
      (m := n / 2 + 1) (by omega) (by omega) (by omega) (by omega) (h.symm.eq_one hψ' hX' hinc)
    exact h.false_of_add_one_eq_two_mul hψ hψ' hv hα hX' hn (by omega) hgN

/-- **Intertwining strata have the same order and level, and the intertwining element normalizes the order** (BH 15.7). -/
theorem IntertwinesPsi.A_eq_and_level_eq [Algebra.IsQuadraticExtension F E]
    [Algebra.IsQuadraticExtension F E'] {A A' : ChainOrder} (hψ : IsConductor ψ (-1))
    (hψ' : IsConductor ψ' (-1)) (hv : IsAdapted A v) (hv' : IsAdapted A' v')
    (hα : IsMinimalElt F n α) (hα' : IsMinimalElt F n' α')
    (hX : Algebra.leftMulMatrix v α ∈ radPow F A (-(n : ℤ)))
    (hX' : Algebra.leftMulMatrix v' α' ∈ radPow F A' (-(n' : ℤ))) (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (h : IntertwinesPsi F ψ ψ' A A' n n' (Algebra.leftMulMatrix v α)
      (Algebra.leftMulMatrix v' α') g) :
    A' = A ∧ n' = n ∧ g ∈ normalizer F A := by
  cases A <;> cases A'
  · exact ⟨rfl, h.level_eq_of_A_eq hψ hψ' hv hv' hα hα' hX hX' hn hn'⟩
  · exact (h.false_of_maximal_iwahori hψ hψ' hv hv' hα hα' hX hX' hn).elim
  · exact (h.symm.false_of_maximal_iwahori hψ' hψ hv' hv hα' hα hX' hX hn').elim
  · exact ⟨rfl, h.level_eq_of_A_eq hψ hψ' hv hv' hα hα' hX hX' hn hn'⟩

end Compare

end Langlands.LocalGL2
