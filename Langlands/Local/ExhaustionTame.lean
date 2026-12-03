/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.StrataRefine
import Langlands.Local.StrataField
import Langlands.Local.ExhaustionOdd

/-!
# Exhaustion by cuspidal type data

This file assembles the exhaustion for the strata that give tame data (BH §15). Let $\pi$ be an irreducible admissible representation of $GL_2(K)$. If $\pi$ contains a nonsplit stratum of odd level for the maximal order, or a ramified stratum for the Iwahori order, then $\pi$ is the representation of a cuspidal type datum.

## Main results

* `Langlands.LocalGL2.matDisc_transfer`: the discriminant condition passes to a congruent matrix.
* `Langlands.LocalGL2.charPoly_transfer`: the condition that the characteristic polynomial has no root passes to a congruent matrix.
* `Langlands.LocalGL2.corner_transfer`: the corner condition passes to a congruent matrix.
* `Langlands.LocalGL2.exists_datum_of_maximal_odd`: exhaustion for a nonsplit stratum of odd level.
* `Langlands.LocalGL2.exists_datum_of_iwahori`: exhaustion for a ramified stratum.
* `Langlands.LocalGL2.exists_datum_of_twist`: if a twist of $\pi$ by $\chi \circ \det$ is the representation of a datum, then so is $\pi$.

## Proof notes

The stratum is first refined, by `Langlands.LocalGL2.exists_refined_stratum`, to a stratum $(\mathfrak{A}, n, \beta)$ with $\beta \equiv \alpha$ modulo $\mathfrak{P}^{1-n}_{\mathfrak{A}}$ that $\pi$ contains on $U^{[n/2]+1}_{\mathfrak{A}}$. The conditions on $\alpha$ only depend on $\alpha$ modulo $\mathfrak{P}^{1-n}_{\mathfrak{A}}$, so they hold for $\beta$. Then $\beta$ is the matrix of a minimal element of a quadratic field $L$, and the exhaustion at odd level applies.

## Still open

* Nothing in this file.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, §15.
-/

universe u

namespace Langlands.LocalGL2

open LocalGL1 ValuativeRel ChainOrder SmoothRep

section Transfer

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- An element of $\mathfrak{P}^N_{\mathfrak{M}}$ has its entries in $\mathfrak{p}^N_F$. -/
theorem entry_mem_of_mem_radPow_maximal' {N : ℤ} {β : Matrix (Fin 2) (Fin 2) F}
    (hβ : β ∈ radPow F maximal N) (i j : Fin 2) : β i j ∈ ordBall F N := by
  have h := hβ i j
  have hb : maximal.bd N i j = N := by
    simp only [bd, wt, e]
    fin_cases i <;> fin_cases j <;> simp
  rwa [hb] at h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The change of the discriminant under a change of $\beta$ by $\varepsilon$. -/
theorem matDisc_sub_sub (α ε : Matrix (Fin 2) (Fin 2) F) :
    matDisc F (α - ε) - matDisc F α =
      (ε 0 0 - ε 1 1) * ((ε 0 0 - ε 1 1) - (α 0 0 - α 1 1) - (α 0 0 - α 1 1)) +
        ((ε 0 1 * ε 1 0 - α 0 1 * ε 1 0 - ε 0 1 * α 1 0) +
          (ε 0 1 * ε 1 0 - α 0 1 * ε 1 0 - ε 0 1 * α 1 0) +
          (ε 0 1 * ε 1 0 - α 0 1 * ε 1 0 - ε 0 1 * α 1 0) +
          (ε 0 1 * ε 1 0 - α 0 1 * ε 1 0 - ε 0 1 * α 1 0)) := by
  simp only [matDisc, Matrix.sub_apply]
  ring

/-- The discriminant moves by an element of $\mathfrak{p}^{1-2n}_F$ when $\beta$ moves by an element of $\mathfrak{P}^{1-n}_{\mathfrak{M}}$. -/
theorem matDisc_sub_mem {n : ℕ} {α β : Matrix (Fin 2) (Fin 2) F}
    (hα : α ∈ radPow F maximal (-(n : ℤ))) (hαβ : α - β ∈ radPow F maximal (1 - n)) :
    matDisc F β - matDisc F α ∈ ordBall F (1 - 2 * n) := by
  have ha := entry_mem_of_mem_radPow_maximal' hα
  have he := entry_mem_of_mem_radPow_maximal' hαβ
  have he' : ∀ i j, (α - β) i j ∈ ordBall F (-(n : ℤ)) := fun i j =>
    ordBall_anti (by omega) (he i j)
  have hsub : ∀ {N : ℤ} {x y : F}, x ∈ ordBall F N → y ∈ ordBall F N → x - y ∈ ordBall F N :=
    fun hx hy => by
      rw [sub_eq_add_neg]
      exact add_mem_ordBall hx (neg_mem_ordBall hy)
  have hβ : β = α - (α - β) := by abel
  rw [hβ, matDisc_sub_sub]
  have hu := hsub (he 0 0) (he 1 1)
  have hs := hsub (ha 0 0) (ha 1 1)
  have hu' := hsub (he' 0 0) (he' 1 1)
  refine add_mem_ordBall (ordBall_anti (by omega)
    (mul_mem_ordBall_add hu (hsub (hsub hu' hs) hs))) ?_
  have hw : (α - β) 0 1 * (α - β) 1 0 - α 0 1 * (α - β) 1 0 - (α - β) 0 1 * α 1 0 ∈
      ordBall F (1 - 2 * n) := by
    refine hsub (hsub (ordBall_anti (by omega) (mul_mem_ordBall_add (he 0 1) (he' 1 0)))
      (ordBall_anti (by omega) (mul_mem_ordBall_add (ha 0 1) (he 1 0))))
      (ordBall_anti (by omega) (mul_mem_ordBall_add (he 0 1) (ha 1 0)))
  exact add_mem_ordBall (add_mem_ordBall (add_mem_ordBall hw hw) hw) hw

/-- **Transfer of a nonsplit stratum (maximal order).** If $\alpha \in \mathfrak{P}^{-n}_{\mathfrak{M}}$ has a discriminant that is not a square modulo $\mathfrak{p}^{1-2n}_F$, then so has each $\beta$ with $\alpha - \beta \in \mathfrak{P}^{1-n}_{\mathfrak{M}}$. -/
theorem matDisc_transfer {n : ℕ} {α β : Matrix (Fin 2) (Fin 2) F}
    (hα : α ∈ radPow F maximal (-(n : ℤ))) (hαβ : α - β ∈ radPow F maximal (1 - n))
    (hD : ∀ r ∈ ordBall F (-(n : ℤ)),
      r ^ 2 - ((α 0 0 - α 1 1) ^ 2 + 4 * α 0 1 * α 1 0) ∉ ordBall F (1 - 2 * n)) :
    ∀ r ∈ ordBall F (-(n : ℤ)), r ^ 2 - matDisc F β ∉ ordBall F (1 - 2 * n) := by
  intro r hr h
  apply hD r hr
  have h' := add_mem_ordBall h (matDisc_sub_mem hα hαβ)
  rwa [sub_add_sub_cancel] at h'

/-- **Transfer of a stratum with no root (maximal order).** If the characteristic polynomial of $\alpha \in \mathfrak{P}^{-n}_{\mathfrak{M}}$ has no root in $\mathfrak{p}^{-n}_F$ modulo $\mathfrak{p}^{1-2n}_F$, then the same holds for each $\beta$ with $\alpha - \beta \in \mathfrak{P}^{1-n}_{\mathfrak{M}}$. The two polynomials differ by $(\mathrm{tr}\, \alpha - \mathrm{tr}\, \beta) r$ and $\det \beta - \det \alpha$, which are in $\mathfrak{p}^{1-2n}_F$ for $r \in \mathfrak{p}^{-n}_F$. -/
theorem charPoly_transfer {n : ℕ} {α β : Matrix (Fin 2) (Fin 2) F}
    (hα : α ∈ radPow F maximal (-(n : ℤ))) (hαβ : α - β ∈ radPow F maximal (1 - n))
    (hD : ∀ r ∈ ordBall F (-(n : ℤ)), r ^ 2 - (α 0 0 + α 1 1) * r +
      (α 0 0 * α 1 1 - α 0 1 * α 1 0) ∉ ordBall F (1 - 2 * n)) :
    ∀ r ∈ ordBall F (-(n : ℤ)), r ^ 2 - (β 0 0 + β 1 1) * r +
      (β 0 0 * β 1 1 - β 0 1 * β 1 0) ∉ ordBall F (1 - 2 * n) := by
  intro r hr h
  apply hD r hr
  have ha := mem_radPow_maximal_iff.1 hα
  have he := mem_radPow_maximal_iff.1 hαβ
  simp only [Matrix.sub_apply] at he
  have hm : ∀ {x y : F} {a b : ℤ}, x ∈ ordBall F a → y ∈ ordBall F b → a + b = 1 - 2 * n →
      x * y ∈ ordBall F (1 - 2 * n) := fun hx hy hab => hab ▸ mul_mem_ordBall_add hx hy
  have hs : ∀ {x y : F} {N : ℤ}, x ∈ ordBall F N → y ∈ ordBall F N → x - y ∈ ordBall F N :=
    fun hx hy => by
      rw [sub_eq_add_neg]
      exact add_mem_ordBall hx (neg_mem_ordBall hy)
  have hβe : ∀ i j, β i j ∈ ordBall F (-(n : ℤ)) := fun i j => by
    have e : β i j = α i j - (α i j - β i j) := by ring
    rw [e]
    exact hs (ha i j) (ordBall_anti (by omega) (he i j))
  have e : r ^ 2 - (α 0 0 + α 1 1) * r + (α 0 0 * α 1 1 - α 0 1 * α 1 0) =
      (r ^ 2 - (β 0 0 + β 1 1) * r + (β 0 0 * β 1 1 - β 0 1 * β 1 0)) -
        ((α 0 0 - β 0 0) + (α 1 1 - β 1 1)) * r +
        ((α 0 0 - β 0 0) * α 1 1 + β 0 0 * (α 1 1 - β 1 1)) -
        ((α 0 1 - β 0 1) * α 1 0 + β 0 1 * (α 1 0 - β 1 0)) := by ring
  rw [e]
  refine hs (add_mem_ordBall (hs h (hm (add_mem_ordBall (he 0 0) (he 1 1)) hr (by ring)))
    (add_mem_ordBall (hm (he 0 0) (ha 1 1) (by ring)) (hm (hβe 0 0) (he 1 1) (by ring))))
    (add_mem_ordBall (hm (he 0 1) (ha 1 0) (by ring)) (hm (hβe 0 1) (he 1 0) (by ring)))

/-- **Transfer of a ramified stratum (Iwahori order).** If $\alpha - \beta \in \mathfrak{P}^{-2m}_{\mathfrak{I}}$ and the corner entries of $\alpha$ have exact valuations $-m-1$ and $-m$, then so have those of $\beta$. -/
theorem corner_transfer {m : ℕ} {α β : Matrix (Fin 2) (Fin 2) F}
    (hαβ : α - β ∈ radPow F iwahori (1 - ((2 * m + 1 : ℕ) : ℤ)))
    (h01 : α 0 1 ∉ ordBall F (-(m : ℤ))) (h10 : α 1 0 ∉ ordBall F (1 - m)) :
    β 0 1 ∉ ordBall F (-(m : ℤ)) ∧ β 1 0 ∉ ordBall F (1 - m) := by
  have e01 : (α - β) 0 1 ∈ ordBall F (-(m : ℤ)) := by
    have h := hαβ 0 1
    have hb : iwahori.bd (1 - ((2 * m + 1 : ℕ) : ℤ)) 0 1 = -(m : ℤ) := by
      simp [bd, wt, e]
      omega
    rwa [hb] at h
  have e10 : (α - β) 1 0 ∈ ordBall F (1 - m) := by
    have h := hαβ 1 0
    have hb : iwahori.bd (1 - ((2 * m + 1 : ℕ) : ℤ)) 1 0 = 1 - (m : ℤ) := by
      simp [bd, wt, e]
      omega
    rwa [hb] at h
  refine ⟨fun h => h01 ?_, fun h => h10 ?_⟩
  · have h' := add_mem_ordBall h e01
    rwa [Matrix.sub_apply, add_sub_cancel] at h'
  · have h' := add_mem_ordBall h e10
    rwa [Matrix.sub_apply, add_sub_cancel] at h'

end Transfer

section Assembly

open Langlands.WeilGroup Langlands.WeilGroup.FiniteExt

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- A datum gives a pair with the same character. -/
theorem exists_pair_of_datum {L : IntermediateField K (AlgebraicClosure K)}
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] {ξ : Lˣ →* ℂˣ}
    (D : TameDatum K L ξ) {π : SmoothRep (GL (Fin 2) K)} (h : D.rep.Iso π) :
    ∃ (Q : TamePair K) (D : TameDatum K Q.L Q.ξ), π.Iso D.rep :=
  ⟨⟨L, ξ, D.eq ▸ D.minimal.admissible.twist D.smooth⟩, D, h.symm⟩

/-- **Exhaustion for a nonsplit stratum of odd level (maximal order).** If $\pi$ contains a stratum $(\mathfrak{M}, n, \alpha)$ of odd level whose characteristic polynomial has no root in $\mathfrak{p}^{-n}_K$ modulo $\mathfrak{p}^{1-2n}_K$, then $\pi$ is the representation of a cuspidal type datum. There is no condition on $p$: the field of the stratum is unramified over $K$. -/
theorem exists_datum_of_maximal_odd {ψ : AddChar K ℂ}
    (hψ : IsConductor ψ (-1)) {π : SmoothRep (GL (Fin 2) K)} (hπ : π.IsIrreducible)
    (hadm : π.IsAdmissible) {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) {α : Matrix (Fin 2) (Fin 2) K}
    (hα : α ∈ radPow K maximal (-(n : ℤ)))
    (hD : ∀ r ∈ ordBall K (-(n : ℤ)), r ^ 2 - (α 0 0 + α 1 1) * r +
      (α 0 0 * α 1 1 - α 0 1 * α 1 0) ∉ ordBall K (1 - 2 * n))
    (hc : ContainsOn π (unitsFilt K maximal n) (psiAlphaFun K ψ α)) :
    ∃ (Q : TamePair K) (D : TameDatum K Q.L Q.ξ), π.Iso D.rep := by
  obtain ⟨β, hβ, hαβ, w₀, hw₀, hw₀U⟩ :=
    exists_refined_stratum hadm hψ maximal (j := n / 2 + 1) (by omega) (by omega) (by omega) hα hc
  obtain ⟨L, _, _, v, γ, hu, hv, hmat, hmin⟩ :=
    exists_field_of_maximal_root hβ (charPoly_transfer hα hαβ hD)
  subst hmat
  obtain ⟨ξ, D, hD⟩ :=
    exists_tameDatum_iso_of_odd (Or.inr hu) hv ψ hψ hodd hβ hmin hπ hadm hw₀ hw₀U
  exact exists_pair_of_datum D hD

/-- **Exhaustion for a ramified stratum (Iwahori order).** -/
theorem exists_datum_of_iwahori (h2 : (2 : 𝓀[K]) ≠ 0) {ψ : AddChar K ℂ}
    (hψ : IsConductor ψ (-1)) {π : SmoothRep (GL (Fin 2) K)} (hπ : π.IsIrreducible)
    (hadm : π.IsAdmissible) {m : ℕ} {α : Matrix (Fin 2) (Fin 2) K}
    (hα : α ∈ radPow K iwahori (-((2 * m + 1 : ℕ) : ℤ)))
    (h01 : α 0 1 ∉ ordBall K (-(m : ℤ))) (h10 : α 1 0 ∉ ordBall K (1 - m))
    (hc : ContainsOn π (unitsFilt K iwahori (2 * m + 1)) (psiAlphaFun K ψ α)) :
    ∃ (Q : TamePair K) (D : TameDatum K Q.L Q.ξ), π.Iso D.rep := by
  obtain ⟨β, hβ, hαβ, w₀, hw₀, hw₀U⟩ :=
    exists_refined_stratum hadm hψ iwahori (j := (2 * m + 1) / 2 + 1) (by omega) (by omega)
      (by omega) hα hc
  obtain ⟨h01', h10'⟩ := corner_transfer hαβ h01 h10
  obtain ⟨L, _, v, γ, hv, hmat, hmin⟩ := exists_field_of_iwahori h2 hβ h01' h10'
  have := isSeparable_of_two_ne_zero K L (two_ne_zero_of_residue h2)
  subst hmat
  obtain ⟨ξ, D, hD⟩ :=
    exists_tameDatum_iso_of_odd (Or.inl h2) hv ψ hψ (by simp) hβ hmin hπ hadm hw₀ hw₀U
  exact exists_pair_of_datum D hD

/-- A representation is isomorphic to the twist back of its twist. -/
theorem iso_twist_inv_of_iso {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {π ρ : SmoothRep G} {θ : G →* ℂˣ} (hθ : IsOpen (θ.ker : Set G))
    (hθ' : IsOpen ((θ⁻¹).ker : Set G)) (h : (π.twist θ hθ).Iso ρ) :
    π.Iso (ρ.twist θ⁻¹ hθ') := by
  have h1eq : θ * θ⁻¹ = 1 := by
    ext g
    simp
  have h1o : IsOpen ((1 : G →* ℂˣ).ker : Set G) := by simp
  have h1 : IsOpen ((θ * θ⁻¹).ker : Set G) := by
    rw [h1eq]
    exact h1o
  exact (((π.twist_twist_iso θ hθ θ⁻¹ hθ' h1).trans ((π.twist_congr_iso _ h1 h1o h1eq).trans
    (π.twist_one_iso h1o))).symm).trans (h.twist θ⁻¹ hθ')

/-- **Untwisting.** If a twist of $\pi$ by $\chi \circ \det$ is the representation of a datum, then so is $\pi$. -/
theorem exists_datum_of_twist {π : SmoothRep (GL (Fin 2) K)} {χ : Kˣ →* ℂˣ}
    (hχ : IsSmoothChar K χ)
    (h : ∃ (Q : TamePair K) (D : TameDatum K Q.L Q.ξ),
      (π.twist (detChar K 2 χ) (isOpen_ker_detChar K 2 χ hχ)).Iso D.rep) :
    ∃ (Q : TamePair K) (D : TameDatum K Q.L Q.ξ), π.Iso D.rep := by
  obtain ⟨Q, D, hD⟩ := h
  have hχ' := isSmoothChar_inv hχ
  have hinv : (detChar K 2 χ)⁻¹ = detChar K 2 χ⁻¹ := by
    refine MonoidHom.ext fun g => ?_
    simp [detChar]
  have ho : IsOpen (((detChar K 2 χ)⁻¹).ker : Set (GL (Fin 2) K)) := by
    rw [hinv]
    exact isOpen_ker_detChar K 2 χ⁻¹ hχ'
  refine ⟨Q.twist χ⁻¹ hχ', D.twist χ⁻¹ hχ', (iso_twist_inv_of_iso _ ho hD).trans ?_⟩
  refine (twist_congr_iso _ _ _ (isOpen_ker_detChar K 2 χ⁻¹ hχ') hinv).trans ?_
  exact D.iso_twist χ⁻¹ hχ'

end Assembly

end Langlands.LocalGL2
