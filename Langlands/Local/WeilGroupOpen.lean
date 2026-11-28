/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.WeilGroupFacts

/-!
# The wild inertia subgroup is pro-$p$

Let $K$ be a nonarchimedean local field with residue characteristic $p$. The file `Langlands/Local/WeilGroupFacts.lean` reduces `Langlands.LocalGL2.GaloisTameParametrization` to the five facts in `Langlands.LocalGL2.GaloisTameOpenInputs`. This file proves one of them, `Langlands.LocalGL2.WildInertiaProP`.

The proof does not use ramification groups. Let $R$ be a local ring with maximal ideal $\mathfrak{m}$, and let $g$ be a ring automorphism of $R$ with $g x - x \in \mathfrak{m} x$ for each $x \in R$. If $m$ is a unit in $R$ and $g^m$ fixes $y$, then $g$ fixes $y$: with $d = g y - y$, one has $g^k y - y \in (k + \mathfrak{m}) d$ for each $k$, and $m + \mathfrak{m}$ consists of units. Each element of the wild inertia subgroup $P_K$ acts on the integral closure $\bar{\mathcal{O}}$ of $\mathcal{O}_K$ in $\bar K$ in this way. Let $U$ be an open subgroup of $W_K$ and let $x \in P_K$. Then $U$ contains $W_E \cap I_K$ for a finite extension $E$ of $K$, and $x^n \in W_E$ for some $n \ge 1$. Write $n = p^k m$ with $p \nmid m$. Then $x^{p^k}$ fixes the integral elements of $E$, so it fixes $E$, and $x^{p^k} \in U$.

## Main definitions

* `Langlands.LocalGL2.wgoNearId`: the elements $g$ with $g x - x \in \mathfrak{m} x$ for each $x$, a normal subgroup.
* `Langlands.LocalGL2.GaloisTameRemainingInputs`: the four inputs of `Langlands.LocalGL2.GaloisTameOpenInputs` that are still open.

## Main results

* `Langlands.LocalGL2.wgo_smul_eq_of_pow_smul_eq`: an element close to the identity fixes each element fixed by a power of order prime to $p$.
* `Langlands.LocalGL2.wildInertiaProP_holds`: the fact `Langlands.LocalGL2.WildInertiaProP`.
* `Langlands.LocalGL2.galoisTameParametrization_of_remainingInputs`: the four remaining inputs imply `Langlands.LocalGL2.GaloisTameParametrization`.

## References

* J.-P. Serre, Local fields, Chapter IV, Section 2.
* C. J. Bushnell and G. Henniart, The local Langlands conjecture for GL(2), section 34.1.

## Still open

The facts `Langlands.LocalGL2.ArtinConjCompat`, `Langlands.LocalGL2.TameInertiaProcyclic`, `Langlands.LocalGL2.OpenIndexTwoQuad` and `Langlands.LocalGL2.WildArtinUnits` are not proved here.
-/

namespace Langlands.LocalGL2

universe u

open Langlands.WeilGroup Langlands.LocalField ValuativeRel IsLocalRing

-- The ported instance below gives a second action of $G_K$ on $\bar K$. The action on `integers K` uses the instance of `Langlands/Statements/Basic.lean`.
attribute [-instance]
  RamificationTheory.Field.absoluteGaloisGroup.absoluteGaloisGroupMulSemiringActionAlgebraicClosure

section Algebra

variable {G R : Type*} [Monoid G] [CommRing R] [IsLocalRing R] [MulSemiringAction G R]

/-- Let $g$ act on a local ring $R$ with $g x - x \in \mathfrak{m} x$ for each $x$. Then $g$ maps $\mathfrak{m}$ into $\mathfrak{m}$. -/
theorem wgo_smul_mem_maximalIdeal {g : G}
    (hg : ∀ x : R, ∃ a ∈ maximalIdeal R, g • x - x = a * x) {c : R} (hc : c ∈ maximalIdeal R) :
    g • c ∈ maximalIdeal R := by
  obtain ⟨a, ha, h⟩ := hg c
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  exact add_mem (Ideal.mul_mem_right _ _ ha) hc

/-- **Elements close to the identity of order prime to $p$.** Let $g$ act on a local ring $R$ with $g x - x \in \mathfrak{m} x$ for each $x$. Let $m$ be a natural number that is a unit in $R$. If $g^m y = y$, then $g y = y$. -/
theorem wgo_smul_eq_of_pow_smul_eq {g : G}
    (hg : ∀ x : R, ∃ a ∈ maximalIdeal R, g • x - x = a * x) {m : ℕ} (hm : IsUnit (m : R))
    {y : R} (hy : g ^ m • y = y) : g • y = y := by
  set d := g • y - y with hd
  obtain ⟨b, hb, hbd⟩ := hg d
  have key : ∀ k : ℕ, ∃ c ∈ maximalIdeal R, g ^ k • y - y = ((k : R) + c) * d := by
    intro k
    induction k with
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | succ k ih =>
      obtain ⟨c, hc, hk⟩ := ih
      refine ⟨g • c + b * ((k : R) + g • c), add_mem (wgo_smul_mem_maximalIdeal hg hc)
        (Ideal.mul_mem_right _ _ hb), ?_⟩
      have h1 : g ^ (k + 1) • y - y = g • (g ^ k • y - y) + d := by
        rw [pow_succ', mul_smul, smul_sub, hd]
        ring
      have h2 : g • d = (1 + b) * d := by
        rw [sub_eq_iff_eq_add] at hbd
        rw [hbd]
        ring
      have h3 : g • (k : R) = k := map_natCast (MulSemiringAction.toRingHom G R g) k
      rw [h1, hk, smul_mul', smul_add, h3, h2]
      push_cast
      ring
  obtain ⟨c, hc, h⟩ := key m
  rw [hy, sub_self] at h
  have hu : IsUnit ((m : R) + c) := by
    by_contra hnu
    have h3 : (m : R) + c ∈ maximalIdeal R := hnu
    have h4 : (m : R) ∈ maximalIdeal R := by
      simpa using sub_mem h3 hc
    exact h4 hm
  have h5 : d = 0 := hu.mul_left_cancel (by rw [mul_zero]; exact h.symm)
  exact sub_eq_zero.1 h5

end Algebra

section NearId

variable (G R : Type*) [Group G] [CommRing R] [IsLocalRing R] [MulSemiringAction G R]

/-- The elements $g$ of $G$ with $g x - x \in \mathfrak{m} x$ for each $x$ in the local ring $R$. -/
def wgoNearId : Subgroup G where
  carrier := {g | ∀ x : R, ∃ a ∈ maximalIdeal R, g • x - x = a * x}
  one_mem' x := ⟨0, zero_mem _, by simp⟩
  mul_mem' {g h} hg hh x := by
    obtain ⟨a, ha, hax⟩ := hg x
    obtain ⟨b, hb, hbx⟩ := hh x
    refine ⟨g • b * (1 + a) + a,
      add_mem (Ideal.mul_mem_right _ _ (wgo_smul_mem_maximalIdeal hg hb)) ha, ?_⟩
    rw [sub_eq_iff_eq_add] at hax hbx
    rw [mul_smul, hbx, smul_add, smul_mul', hax]
    ring
  inv_mem' {g} hg x := by
    obtain ⟨a, ha, hax⟩ := hg (g⁻¹ • x)
    rw [smul_inv_smul] at hax
    have hu : IsUnit (1 + a) := by
      by_contra hnu
      have h1 : (1 : R) ∈ maximalIdeal R := by
        simpa using sub_mem (show 1 + a ∈ maximalIdeal R from hnu) ha
      exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h1)
    have h2 : x = (1 + a) * (g⁻¹ • x) := by linear_combination hax
    have hy : g⁻¹ • x = (hu.unit⁻¹ : Rˣ) * x := by
      calc g⁻¹ • x = (hu.unit⁻¹ : Rˣ) * (1 + a) * (g⁻¹ • x) := by rw [hu.val_inv_mul, one_mul]
        _ = _ := by rw [mul_assoc, ← h2]
    refine ⟨-(a * (hu.unit⁻¹ : Rˣ)), neg_mem (Ideal.mul_mem_right _ _ ha), ?_⟩
    have h3 : g⁻¹ • x - x = -(a * (g⁻¹ • x)) := by linear_combination (-1 : R) * hax
    rw [h3, hy]
    ring

variable {G R} in
/-- A ring automorphism of a local ring maps the maximal ideal into itself. -/
theorem wgo_smul_mem_maximalIdeal_of_group (g : G) {c : R} (hc : c ∈ maximalIdeal R) :
    g • c ∈ maximalIdeal R := by
  intro hu
  apply hc
  have := hu.map (MulSemiringAction.toRingHom G R g⁻¹)
  simpa using this

/-- The subgroup `Langlands.LocalGL2.wgoNearId` is normal. -/
instance wgoNearId_normal : (wgoNearId G R).Normal where
  conj_mem h hh g x := by
    obtain ⟨a, ha, hax⟩ := hh (g⁻¹ • x)
    refine ⟨g • a, wgo_smul_mem_maximalIdeal_of_group g ha, ?_⟩
    have := congrArg (g • ·) hax
    simp only [smul_sub, smul_mul', ← mul_smul] at this
    simpa [mul_assoc] using this

end NearId

section Wild

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Each element of the wild inertia subgroup acts on $\bar{\mathcal{O}}$ through `Langlands.LocalGL2.wgoNearId`. -/
theorem wgo_toGalois_mem_nearId {w : WeilGroup K} (hw : w ∈ wildInertia K) :
    toGalois K w ∈ wgoNearId (Field.absoluteGaloisGroup K) (integers K) := by
  have hle : wildInertia K ≤ (wgoNearId (Field.absoluteGaloisGroup K) (integers K)).comap
      (toGalois K) := by
    refine Subgroup.normalClosure_le_normal fun v hv x => ?_
    obtain ⟨m, hm, h⟩ := hv.2 x
    refine ⟨m, (prime_eq_maximalIdeal K) ▸ hm, Subtype.ext ?_⟩
    exact h
  exact hle hw

/-- A natural number prime to the residue characteristic is a unit in $\bar{\mathcal{O}}$. -/
theorem wgo_isUnit_natCast {n : ℕ} (hn : ¬ ringChar 𝓀[K] ∣ n) : IsUnit (n : integers K) := by
  by_contra hnu
  have h1 : (n : integers K) ∈ prime K := by
    rw [prime_eq_maximalIdeal]
    exact hnu
  have h2 : (n : 𝒪[K]) ∈ 𝓂[K] := by
    rw [Ideal.mem_of_liesOver (prime K) 𝓂[K], map_natCast]
    exact h1
  rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, ringChar.spec] at h2
  exact hn h2

/-- **The wild inertia subgroup is a pro-$p$ group** (`Langlands.LocalGL2.WildInertiaProP`). For each open subgroup $U$ of $W_K$ and each $x \in P_K$, some power $x^{p^k}$ lies in $U$. The open subgroup $U$ contains $W_E \cap I_K$ for a finite extension $E$, some power $x^n$ lies in $W_E$, and if $n = p^k m$ with $p \nmid m$, then $x^{p^k}$ fixes $E$ by `Langlands.LocalGL2.wgo_smul_eq_of_pow_smul_eq`. -/
theorem wildInertiaProP_holds : WildInertiaProP K := by
  intro U hU _ x hx
  have hxI := wildInertia_le_inertia K hx
  have hxW := wgo_toGalois_mem_nearId hx
  have hU1 : (U : Set (WeilGroup K)) ∈ nhds (1 : WeilGroup K) := hU.mem_nhds U.one_mem
  rw [nhds_eq, Filter.mem_inf_iff] at hU1
  obtain ⟨t1, ht1, t2, ht2, hUt⟩ := hU1
  rw [Filter.mem_comap, map_one] at ht1
  obtain ⟨V, hV, hVt⟩ := ht1
  obtain ⟨E, hE, hEV⟩ := (krullTopology_mem_nhds_one_iff K (AlgebraicClosure K) V).1 hV
  rw [Filter.mem_comap] at ht2
  obtain ⟨t3, ht3, ht3t⟩ := ht2
  have hsub : ∀ w, w ∈ restrictSubgroup K E → w ∈ inertia K → w ∈ U := by
    intro w hw hwI
    rw [← SetLike.mem_coe, hUt]
    refine ⟨hVt (hEV hw), ht3t ?_⟩
    change toResidue K w ∈ t3
    rw [show toResidue K w = 1 from hwI, ← map_one (toResidue K)]
    exact Filter.mem_pure.1 ht3
  obtain ⟨n, hn, -, hxn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := restrictSubgroup K E)) x
  obtain ⟨e, n', hpn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' (ringChar 𝓀[K])
    CharP.ringChar_ne_one
  refine ⟨e, hsub _ ?_ ((inertia K).pow_mem hxI _)⟩
  rw [pow_mul] at hxn
  set τ := x ^ ringChar 𝓀[K] ^ e
  have hτW : toGalois K τ ∈ wgoNearId (Field.absoluteGaloisGroup K) (integers K) := by
    rw [map_pow]
    exact Subgroup.pow_mem _ hxW _
  have hunit := wgo_isUnit_natCast (K := K) hpn'
  rw [mem_restrictSubgroup]
  intro z hz
  obtain ⟨c, hc, hci⟩ := ((IsFractionRing.isAlgebraic_iff 𝒪[K] K (AlgebraicClosure K)).2
    (Algebra.IsAlgebraic.isAlgebraic z)).exists_integral_multiple
  set y : integers K := ⟨c • z, hci⟩
  have hyE : c • z ∈ E := by
    rw [← IsScalarTower.algebraMap_smul K c z]
    exact E.smul_mem hz
  have hfix : (toGalois K τ) ^ n' • y = y := by
    apply Subtype.ext
    rw [← map_pow]
    exact (mem_restrictSubgroup K E _).1 hxn _ hyE
  have h := congrArg Subtype.val (wgo_smul_eq_of_pow_smul_eq hτW hunit hfix)
  change toGalois K τ • (c • z) = c • z at h
  rw [smul_comm] at h
  have hc0 : (algebraMap 𝒪[K] K c) ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective 𝒪[K] K)]
    exact hc
  rw [← IsScalarTower.algebraMap_smul K c, ← IsScalarTower.algebraMap_smul K c z] at h
  exact smul_right_injective _ hc0 h

end Wild

section Main

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The inputs of `Langlands.LocalGL2.GaloisTameOpenInputs` that are still open. The fact `Langlands.LocalGL2.WildInertiaProP` is not in this list, because this file proves it. -/
structure GaloisTameRemainingInputs : Prop where
  /-- The local Artin maps of quadratic extensions are compatible with conjugation. -/
  conj : ∀ (L : IntermediateField K (AlgebraicClosure K)) [Algebra.IsQuadraticExtension K L]
    [Algebra.IsSeparable K L], ArtinConjCompat K L
  /-- The tame inertia group is procyclic. -/
  tame : TameInertiaProcyclic K
  /-- Each open subgroup of index $2$ is the Weil group of a quadratic extension. -/
  indexTwo : OpenIndexTwoQuad K
  /-- The Artin map sends the principal units to the image of the wild inertia subgroup. -/
  wildArtin : WildArtinUnits K

variable {K}

/-- The remaining inputs and `Langlands.LocalGL2.wildInertiaProP_holds` give `Langlands.LocalGL2.GaloisTameOpenInputs`. -/
theorem GaloisTameRemainingInputs.toGaloisTameOpenInputs (I : GaloisTameRemainingInputs K) :
    GaloisTameOpenInputs K :=
  ⟨I.conj, wildInertiaProP_holds, I.tame, I.indexTwo, I.wildArtin⟩

/-- **The Galois side of the tame parametrization from the remaining inputs** (Bushnell and Henniart, The local Langlands conjecture for GL(2), 34.1). The four facts in `Langlands.LocalGL2.GaloisTameRemainingInputs` imply `Langlands.LocalGL2.GaloisTameParametrization`. -/
theorem galoisTameParametrization_of_remainingInputs (I : GaloisTameRemainingInputs K) :
    GaloisTameParametrization K :=
  galoisTameParametrization_of_openInputs I.toGaloisTameOpenInputs

end Main

end Langlands.LocalGL2
