/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.EvenLevelHeisenberg
import Mathlib.GroupTheory.PGroup

/-!
# The degree of the Heisenberg representation of even level

Let $(B, C, \chi)$ be a Heisenberg datum in a group $A$. The space of `Langlands.Heisenberg.indRep` has dimension $[A : C]$. For the datum of even level, $A = J^1$ and $B = H^1$, the quotient $J^1 / H^1$ has exponent $p$, the residue characteristic. So $[J^1 : H^1]$ is a power of $p$, and the degree of the Heisenberg representation is a power of $p$ (BH §15.6, where the degree is $q$).

## Main results

* `Langlands.Heisenberg.IsHeisenbergDatum.finrank_indSpace`: the dimension of the Heisenberg representation is $[A : C]$.
* `Langlands.LocalGL2.pow_ringChar_mem_hOne`: $g^p \in H^1$ for $g \in J^1$.
* `Langlands.LocalGL2.exists_index_hOne_eq_pow`: $[J^1 : H^1]$ is a power of $p$.

## Proof notes

The translates $\eta(y^{-1}) f_0$ for $y \in A / C$ have disjoint supports, so the map from functions on $A / C$ to the Heisenberg space is a bijection. For $J^1 / H^1$ we use the homomorphism $\delta(g) = g^{-1} \alpha g - \alpha$ of `Langlands.LocalGL2.conjSubHom`, with kernel $H^1$ and values in $\mathfrak{P}^{m - n}_{\mathfrak{A}} / \mathfrak{P}^{m + 1 - n}_{\mathfrak{A}}$, which is killed by $p$.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, §15.6 and §16.
-/

namespace Langlands.Heisenberg

variable {A : Type*} [Group A] {B C : Subgroup A} [B.Normal] {χ : C →* ℂˣ}

namespace IsHeisenbergDatum

variable (h : IsHeisenbergDatum B C χ)
include h

/-- **The degree of the Heisenberg representation.** The space of `Langlands.Heisenberg.indRep` has dimension $[A : C]$. -/
theorem finrank_indSpace [B.FiniteIndex] : Module.finrank ℂ (indSpace χ) = C.index := by
  classical
  have : C.FiniteIndex := Subgroup.finiteIndex_of_le h.le
  let : Fintype (A ⧸ C) := Fintype.ofFinite _
  have hC := h.normal_C
  let Φ : (A ⧸ C → ℂ) →ₗ[ℂ] indSpace χ :=
    { toFun := fun g => ∑ y : A ⧸ C, g y • indRep χ (Quotient.out y)⁻¹ (f₀ χ)
      map_add' := fun g g' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r g => by simp [Finset.smul_sum, smul_smul] }
  have hΦs : Function.Surjective Φ := fun f =>
    ⟨fun y => (f : A → ℂ) (Quotient.out y), (h.eq_sum_translate f).symm⟩
  have hΦi : Function.Injective Φ := by
    intro g g' hgg'
    funext y
    have key : ∀ (g : A ⧸ C → ℂ), ((Φ g : indSpace χ) : A → ℂ) (Quotient.out y) = g y := by
      intro g
      change ((∑ y' : A ⧸ C, g y' • indRep χ (Quotient.out y')⁻¹ (f₀ χ) : indSpace χ) : A → ℂ)
        (Quotient.out y) = g y
      rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single y]
      · rw [Submodule.coe_smul, Pi.smul_apply, indRep_apply, mul_inv_cancel,
          f₀_of_mem C.one_mem, smul_eq_mul, show (⟨1, C.one_mem⟩ : C) = 1 from rfl, map_one,
          Units.val_one, mul_one]
      · intro y' _ hy'
        rw [Submodule.coe_smul, Pi.smul_apply, indRep_apply, f₀_of_not_mem, smul_zero]
        intro hc
        apply hy'
        rw [← QuotientGroup.out_eq' y', ← QuotientGroup.out_eq' y, QuotientGroup.eq]
        exact hC.mem_comm hc
      · simp
    rw [← key g, ← key g', hgg']
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective Φ ⟨hΦi, hΦs⟩).symm,
    Module.finrank_fintype_fun_eq_card, Subgroup.index, Nat.card_eq_fintype_card]

end IsHeisenbergDatum

end Langlands.Heisenberg

namespace Langlands.LocalGL2

open LocalGL1 ValuativeRel

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]
variable {A : ChainOrder} {v : Module.Basis (Fin 2) F E}

/-- The residue characteristic $p$ lies in $\mathfrak{p}_F$. -/
theorem ringChar_mem_ordBall_one : ((ringChar 𝓀[F] : ℕ) : F) ∈ ordBall F 1 := by
  have h1 : ((ringChar 𝓀[F] : ℕ) : 𝒪[F]) ∈ 𝓂[F] := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact ringChar.Nat.cast_ringChar
  have := (mem_ordBall_one_iff _).2 h1
  exact_mod_cast this

variable (hv : IsAdapted A v) {n : ℕ} {α : E} [Algebra.IsQuadraticExtension F E]

/-- **$J^1 / H^1$ has exponent $p$.** For $g \in J^1$, $g^p \in H^1$, where $p$ is the residue characteristic. -/
theorem pow_ringChar_mem_hOne (hα : IsMinimalElt F n α) (m : ℕ) (g : jOne hv m) :
    ((g ^ ringChar 𝓀[F] : jOne hv m) : GL (Fin 2) F) ∈ hOne hv m := by
  rw [← conjSubHom_eq_one_iff hv hα, map_pow, conjSubHom_apply, ← ofAdd_nsmul, ofAdd_eq_one,
    ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, ← Nat.cast_smul_eq_nsmul F]
  have hD := hv.conj_sub_mem_of_mem_jGroup hα.1 g.2.1
  have := smul_mem_radPow ringChar_mem_ordBall_one hD
  refine radPow_anti ?_ this
  have := A.e_pos
  omega

/-- **$[J^1 : H^1]$ is a power of $p$.** -/
theorem exists_index_hOne_eq_pow (hα : IsMinimalElt F n α) (m : ℕ) :
    ∃ k : ℕ, ((hOne hv m).subgroupOf (jOne hv m)).index = ringChar 𝓀[F] ^ k := by
  have := normal_hOne hv hα m
  have := finiteIndex_hOne hv m
  have : Fact (ringChar 𝓀[F]).Prime := ⟨CharP.char_is_prime 𝓀[F] (ringChar 𝓀[F])⟩
  have hp : IsPGroup (ringChar 𝓀[F]) (jOne hv m ⧸ (hOne hv m).subgroupOf (jOne hv m)) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      refine ⟨1, ?_⟩
      rw [pow_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      exact pow_ringChar_mem_hOne hv hα m g
  exact IsPGroup.iff_card.1 hp

end Langlands.LocalGL2
