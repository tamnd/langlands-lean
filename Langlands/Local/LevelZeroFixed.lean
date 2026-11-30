/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.LevelZeroInflation

/-!
# The level zero part of a representation of $GL_2(K)$

Let $\pi$ be a smooth representation of $GL_2(K)$ and $K_1$ the principal congruence subgroup, the kernel of the reduction $GL_2(\mathcal{O}_K) \to GL_2(k_K)$. This file shows that $GL_2(k_K)$ acts on the space $V^{K_1}$ of $K_1$-fixed vectors, and that $V^{K_1}$ has finite dimension when $\pi$ is admissible. Then it proves Frobenius reciprocity at level zero: a nonzero map from an irreducible cuspidal representation $\sigma$ of $GL_2(k_K)$ to $\pi$ that is compatible with the actions of $GL_2(\mathcal{O}_K)$ makes $\pi$ isomorphic to the compact induction of `Langlands.LocalGL2.levelZeroRep`. This is the level zero step of exhaustion (Bushnell and Henniart, 14.3 and 15.5).

## Main definitions

* `Langlands.LocalGL2.levelZeroFixed`: the space $V^{K_1}$.
* `Langlands.LocalGL2.levelZeroFixedRep`: the representation of $GL_2(k_K)$ on $V^{K_1}$.

## Main results

* `Langlands.LocalGL2.redGL_eq_one_iff`, `Langlands.LocalGL2.ker_redGL`: the kernel of the reduction is $K_1$.
* `Langlands.LocalGL2.levelZeroFixedRep_redGL`: the action of $\bar k$ on $V^{K_1}$ is the action of $k$.
* `Langlands.LocalGL2.finiteDimensional_levelZeroFixed`: for admissible $\pi$ the space $V^{K_1}$ has finite dimension.
* `Langlands.LocalGL2.cIndRep_levelZeroRep_iso`: **Frobenius reciprocity at level zero.**

## Proof

If the reduction of $g$ is $1$, each entry of $g - 1$ has residue $0$, so it has valuation less than $1$, and the same holds for $g^{-1}$. So the kernel of the reduction is $K_1$, which is then normal in $GL_2(\mathcal{O}_K)$. Thus $GL_2(\mathcal{O}_K)$ preserves $V^{K_1}$ and acts on it through $GL_2(\mathcal{O}_K) / K_1 \cong GL_2(k_K)$. For Frobenius reciprocity, write $j \in K^\times GL_2(\mathcal{O}_K)$ as $z k$. Then $\pi(j) T(w) = \omega(z) T(\sigma(\bar k) w)$, so $T$ is a map of representations of $K^\times GL_2(\mathcal{O}_K)$, and `Langlands.cIndRep_iso_of_hom` applies.

## Still open

* Exhaustion at level zero: for an irreducible supercuspidal $\pi$ with $V^{K_1} \ne 0$, the representation of $GL_2(k_K)$ on $V^{K_1}$ is cuspidal. This needs the vanishing of the Jacquet module of a supercuspidal representation.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Grundlehren 335, Springer, 2006, §14 and §15.
-/

universe u

namespace Langlands.LocalGL2

open GL2 ValuativeRel SmoothRep

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

section Kernel

/-- The residue of an entry of the identity matrix over $\mathcal{O}_K$. -/
theorem residue_one_apply (i j : Fin 2) :
    IsLocalRing.residue 𝒪[K] ((1 : Matrix (Fin 2) (Fin 2) 𝒪[K]) i j) =
      (1 : Matrix (Fin 2) (Fin 2) 𝓀[K]) i j := by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The entries of the identity matrix over $\mathcal{O}_K$, as elements of $K$. -/
theorem coe_one_apply (i j : Fin 2) :
    (((1 : Matrix (Fin 2) (Fin 2) 𝒪[K]) i j : 𝒪[K]) : K) = (1 : Matrix (Fin 2) (Fin 2) K) i j := by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- If the reduction of $g$ is $1$, then $g - 1$ has entries of valuation less than $1$. -/
theorem isSmallMatrix_of_redGL_eq_one {g : maxCompact K} (h : redGL K g = 1) :
    IsSmallMatrix 1 ((g : GL (Fin 2) K).1 - 1) := by
  intro i j
  have hij : (redGL K g).1 i j = (1 : Matrix (Fin 2) (Fin 2) 𝓀[K]) i j := by rw [h, Units.val_one]
  rw [redGL_apply, ← residue_one_apply, ← sub_eq_zero, ← map_sub] at hij
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integer.not_isUnit_iff_valuation_lt_one] at hij
  simpa [Matrix.sub_apply, toIntMat_apply, coe_one_apply] using hij

/-- The reduction of $g$ is $1$ exactly when $g$ is in the principal congruence subgroup. -/
theorem redGL_eq_one_iff (g : maxCompact K) :
    redGL K g = 1 ↔ (g : GL (Fin 2) K) ∈ congruence K 1 one_ne_zero le_rfl := by
  refine ⟨fun h => ⟨isSmallMatrix_of_redGL_eq_one h, ?_⟩, fun h => ?_⟩
  · have h' : redGL K g⁻¹ = 1 := by rw [map_inv, h, inv_one]
    exact isSmallMatrix_of_redGL_eq_one h'
  · have e : g = ⟨g, congruence_one_le_maxCompact h⟩ := rfl
    rw [e]
    exact redGL_eq_one_of_mem_congruence h

/-- The kernel of the reduction is the principal congruence subgroup. -/
theorem ker_redGL :
    (redGL K).ker = (congruence K 1 one_ne_zero le_rfl).subgroupOf (maxCompact K) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, redGL_eq_one_iff]

/-- The principal congruence subgroup is normal in $GL_2(\mathcal{O}_K)$. -/
theorem normal_congruence_subgroupOf :
    ((congruence K 1 one_ne_zero le_rfl).subgroupOf (maxCompact K)).Normal := by
  rw [← ker_redGL]
  exact MonoidHom.normal_ker _

/-- Conjugation by an element of $GL_2(\mathcal{O}_K)$ preserves the principal congruence subgroup. -/
theorem conj_mem_congruence {k g : GL (Fin 2) K} (hk : k ∈ maxCompact K)
    (hg : g ∈ congruence K 1 one_ne_zero le_rfl) :
    k * g * k⁻¹ ∈ congruence K 1 one_ne_zero le_rfl := by
  have := normal_congruence_subgroupOf.conj_mem ⟨g, congruence_one_le_maxCompact hg⟩
    (Subgroup.mem_subgroupOf.2 hg) ⟨k, hk⟩
  exact Subgroup.mem_subgroupOf.1 this

end Kernel

section Fixed

variable (π : SmoothRep (GL (Fin 2) K))

/-- The space $V^{K_1}$ of vectors fixed by the principal congruence subgroup $K_1$. -/
abbrev levelZeroFixed : Submodule ℂ π.V := fixedVectors π.ρ (congruence K 1 one_ne_zero le_rfl)

/-- The space $V^{K_1}$ is stable under $GL_2(\mathcal{O}_K)$. -/
theorem levelZeroFixed_stable (k : maxCompact K) :
    levelZeroFixed π ≤ (levelZeroFixed π).comap (π.ρ k) := by
  intro v hv g hg
  have hc := conj_mem_congruence (k⁻¹).2 hg
  change π.ρ g (π.ρ k v) = π.ρ k v
  have hc' : (k : GL (Fin 2) K)⁻¹ * g * (k : GL (Fin 2) K) ∈ congruence K 1 one_ne_zero le_rfl := by
    simpa using hc
  calc π.ρ g (π.ρ k v) = π.ρ (g * k) v := by rw [map_mul, mul_apply_eq_comp]
    _ = π.ρ (k * ((k : GL (Fin 2) K)⁻¹ * g * k)) v := by
      rw [show g * (k : GL (Fin 2) K) = k * ((k : GL (Fin 2) K)⁻¹ * g * k) by group]
    _ = π.ρ k (π.ρ ((k : GL (Fin 2) K)⁻¹ * g * k) v) := by rw [map_mul, mul_apply_eq_comp]
    _ = π.ρ k v := by rw [hv _ hc']

/-- The action of $GL_2(\mathcal{O}_K)$ on $V^{K_1}$. -/
noncomputable def levelZeroFixedRepK0 : Representation ℂ (maxCompact K) (levelZeroFixed π) :=
  Representation.subrepresentation (π.ρ.comp (maxCompact K).subtype) (levelZeroFixed π)
    (levelZeroFixed_stable π)

/-- The action of $GL_2(\mathcal{O}_K)$ on $V^{K_1}$ is trivial on the kernel of the reduction. -/
theorem ker_redGL_le_ker_levelZeroFixedRepK0 : (redGL K).ker ≤ (levelZeroFixedRepK0 π).ker := by
  intro g hg
  rw [ker_redGL, Subgroup.mem_subgroupOf] at hg
  rw [MonoidHom.mem_ker]
  ext v
  exact v.2 _ hg

/-- **The level zero part.** The representation of $GL_2(k_K)$ on $V^{K_1}$, through the isomorphism $GL_2(\mathcal{O}_K) / K_1 \cong GL_2(k_K)$. -/
noncomputable def levelZeroFixedRep : Representation ℂ (GL (Fin 2) 𝓀[K]) (levelZeroFixed π) :=
  (QuotientGroup.lift _ (levelZeroFixedRepK0 π) (ker_redGL_le_ker_levelZeroFixedRepK0 π)).comp
    (QuotientGroup.quotientKerEquivOfSurjective (redGL K) redGL_surjective).symm.toMonoidHom

/-- The representation `levelZeroFixedRep` at the reduction of $k$ is the action of $k$. -/
theorem levelZeroFixedRep_redGL (k : maxCompact K) (v : levelZeroFixed π) :
    ((levelZeroFixedRep π (redGL K k) v : levelZeroFixed π) : π.V) = π.ρ k v := by
  have e : (QuotientGroup.quotientKerEquivOfSurjective (redGL K) redGL_surjective).symm (redGL K k) =
      (k : maxCompact K ⧸ (redGL K).ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  simp only [levelZeroFixedRep, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e,
    QuotientGroup.lift_mk]
  rfl

/-- For an admissible $\pi$, the space $V^{K_1}$ has finite dimension. -/
theorem finiteDimensional_levelZeroFixed (hπ : π.IsAdmissible) :
    FiniteDimensional ℂ (levelZeroFixed π) :=
  hπ _ (isOpen_congruence _ _ _)

end Fixed

section Frobenius

variable {W : Type u} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (GL (Fin 2) 𝓀[K]) W}
  {ω : Kˣ →* ℂˣ} {hω : ∀ (z : Kˣ) (hz : scalarGL K 2 z ∈ maxCompact K),
    σ (redGL K ⟨scalarGL K 2 z, hz⟩) = (ω z : ℂ) • 1}

/-- The value of `levelZeroRep` at $\iota(z) k$ is $\omega(z) \sigma(\bar k)$. -/
theorem levelZeroRep_apply (j : levelZeroJ K) {z : Kˣ} {k : GL (Fin 2) K} (hk : k ∈ maxCompact K)
    (e : (j : GL (Fin 2) K) = scalarGL K 2 z * k) :
    levelZeroRep σ ω hω j = (ω z : ℂ) • σ (redGL K ⟨k, hk⟩) :=
  centralExt_apply range_scalarGL_le_center hω j hk e

/-- **Frobenius reciprocity at level zero.** Let $\pi$ be irreducible with central character $\omega$, and let $\sigma$ be an irreducible cuspidal representation of $GL_2(k_K)$ of finite dimension. If there is a nonzero linear map $T : \sigma \to \pi$ with $T(\sigma(\bar k) w) = \pi(k) T(w)$ for $k \in GL_2(\mathcal{O}_K)$, then $\pi$ is isomorphic to the compact induction of `levelZeroRep σ ω hω`. -/
theorem cIndRep_levelZeroRep_iso [FiniteDimensional ℂ W] [σ.IsIrreducible]
    (hcusp : ∀ w : W, (∀ c : 𝓀[K], σ (unip c) w = w) → w = 0)
    (π : SmoothRep (GL (Fin 2) K)) (hπ : π.IsIrreducible) (hc : π.HasCentralChar ω)
    (T : W →ₗ[ℂ] π.V) (hT0 : T ≠ 0) (hT : ∀ (k : maxCompact K) w, π.ρ k (T w) = T (σ (redGL K k) w)) :
    (cIndRep (levelZeroJ K) (levelZeroRep σ ω hω)).Iso π := by
  refine cIndRep_iso_of_hom isOpen_levelZeroJ isOpen_ker_levelZeroRep
    (isIrreducible_isSupercuspidal_cIndRep_levelZeroRep hcusp).1 hπ T hT0 fun j w => ?_
  obtain ⟨z, k, hk, e⟩ := exists_mul_of_mem_sup_range (scalarGL K 2) range_scalarGL_le_center j.2
  rw [levelZeroRep_apply j hk e, LinearMap.smul_apply, map_smul, ← hT ⟨k, hk⟩, ← hc z, e, map_mul,
    mul_apply_eq_comp]

end Frobenius

end Langlands.LocalGL2
