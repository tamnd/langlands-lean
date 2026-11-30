/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.LevelZeroChar
import Langlands.Local.LevelZeroInflation
import Langlands.Local.FiniteGL2Cuspidal
import Langlands.Local.WeilGroupFacts
import Langlands.Local.CompactCoeffProof

/-!
# The supercuspidal representations of level zero minimal pairs

Let $L / K$ be quadratic unramified and let $\xi$ be a character of $L^\times$ that is trivial on $U^1_L$ and whose restriction to $U^0_L$ does not factor through $N_{L/K}$. Its reduction is a regular character $\theta$ of $k_L^\times$, so it gives a cuspidal representation $\sigma_\theta$ of $GL_2(k_K)$. Inflating $\sigma_\theta$ to $GL_2(\mathcal{O}_K)$, extending it to $J = K^\times GL_2(\mathcal{O}_K)$ by $\xi|_{K^\times}$ and inducing gives an irreducible supercuspidal representation of $GL_2(K)$ (BH 19.1).

## Main definitions

* `IsLevelZeroMinimal`: minimal characters of level zero.
* `levelZeroCusp`: the cuspidal representation of $GL_2(k_K)$ attached to $\xi$.
* `levelZeroPairRep`: the representation $c\text{-}\mathrm{Ind}_J^{GL_2(K)} \Lambda_\xi$.
* `levelZeroPairIrr`: its class as an irreducible admissible representation.

## Main results

* `IsMinimal.isLevelZeroMinimal`: a minimal character of level $0$ is minimal of level zero.
* `IsLevelZeroMinimal.isRegular`: its reduction is a regular character.
* `isIrreducible_isSupercuspidal_levelZeroPairRep`: the induced representation is irreducible and supercuspidal.
* `hasCentralChar_levelZeroPairRep`: its central character is $\xi|_{K^\times}$.
-/

namespace Langlands.LocalGL2

open GL2 LocalGL1 ValuativeRel WeilGroup FiniteExt SmoothRep

universe u

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- If the scalar matrix $z$ lies in $GL_2(\mathcal{O}_K)$, then $z \in U^0_K$. -/
theorem mem_unitFilt_zero_of_scalarGL_mem {z : Kˣ} (hz : scalarGL K 2 z ∈ maxCompact K) :
    z ∈ unitFilt K 0 := by
  have h1 : valuation K (z : K) ≤ 1 := by
    simpa [scalarGL] using hz.1 0 0
  have h2 : valuation K ((z⁻¹ : Kˣ) : K) ≤ 1 := by
    have := hz.2 0 0
    rw [← map_inv] at this
    simpa [scalarGL] using this
  rw [valuation_le_one_iff z.ne_zero] at h1
  rw [valuation_le_one_iff (z⁻¹).ne_zero, Units.val_inv_eq_inv_val, ord_inv z.ne_zero] at h2
  exact mem_unitFilt_zero_iff.2 (by omega)

/-- The reduction of a scalar matrix $z \in GL_2(\mathcal{O}_K)$ is the scalar matrix $\bar z$. -/
theorem redGL_scalarGL {z : Kˣ} (hz : scalarGL K 2 z ∈ maxCompact K) :
    redGL K ⟨scalarGL K 2 z, hz⟩ =
      Units.map (Matrix.scalar (Fin 2) : 𝓀[K] →+* Matrix (Fin 2) (Fin 2) 𝓀[K]).toMonoidHom
        (residueUnits ⟨z, mem_unitFilt_zero_of_scalarGL_mem hz⟩) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [redGL_apply]
  fin_cases i <;> fin_cases j
  · rfl
  · change IsLocalRing.residue 𝒪[K] ⟨0, _⟩ = 0
    exact map_zero _
  · change IsLocalRing.residue 𝒪[K] ⟨0, _⟩ = 0
    exact map_zero _
  · rfl

section Pair

variable (L : IntermediateField K (AlgebraicClosure K)) [Algebra.IsQuadraticExtension K L]
  [Algebra.IsSeparable K L]

/-- For unramified $L / K$, the residue field $k_L$ has degree $2$ over $k_K$. -/
theorem finrank_residueField_eq_two (hu : IsUnramifiedExt K L) :
    Module.finrank 𝓀[K] 𝓀[L] = 2 :=
  (residueDegree_eq_residueFinrank K L).symm.trans ((wf_residueDegree_eq_two_iff L).2 hu)

variable {L}

/-- A character $\xi$ of $L^\times$ is **minimal of level zero** when it is trivial on $U^1_L$ and its restriction to $U^0_L$ does not factor through $N_{L/K}$. -/
structure IsLevelZeroMinimal (ξ : Lˣ →* ℂˣ) : Prop where
  /-- The character $\xi$ is trivial on $U^1_L$. -/
  trivial_one : unitFilt L 1 ≤ ξ.ker
  /-- The restriction of $\xi$ to $U^0_L$ does not factor through $N_{L/K}$. -/
  not_factor : ¬ ∃ φ : Kˣ →* ℂˣ, ∀ u ∈ unitFilt L 0, ξ u = φ (normUnits K L u)

omit [Algebra.IsSeparable K L] in
/-- The image of $U^0_K$ in $L^\times$ lies in $U^0_L$. -/
theorem map_mem_unitFilt_zero {z : Kˣ} (hz : z ∈ unitFilt K 0) :
    Units.map (algebraMap K L : K →* L) z ∈ unitFilt L 0 := by
  rw [mem_unitFilt_zero_iff]
  change ord L (algebraMap K L z) = 0
  rw [ord_algebraMap, hz.1, mul_zero]

omit [Algebra.IsSeparable K L] in
/-- The reduction of $z \in U^0_K$, mapped to $k_L^\times$, is the reduction of $z$ in $U^0_L$. -/
theorem map_residueUnits_algebraMap {z : Kˣ} (hz : z ∈ unitFilt K 0) :
    Units.map (algebraMap 𝓀[K] 𝓀[L] : 𝓀[K] →* 𝓀[L]) (residueUnits ⟨z, hz⟩) =
      residueUnits ⟨_, map_mem_unitFilt_zero hz⟩ :=
  Units.ext rfl

omit [Algebra.IsSeparable K L] in
/-- A minimal character of level $0$ is minimal of level zero. -/
theorem IsMinimal.isLevelZeroMinimal {ξ : Lˣ →* ℂˣ} (h : IsMinimal K L ξ) (h0 : level ξ = 0) :
    IsLevelZeroMinimal ξ where
  trivial_one := by
    classical
    have hP : ∃ n, unitFilt L (n + 1) ≤ ξ.ker :=
      (isSmoothChar_iff_exists_unitFilt_le ξ).1 h.admissible.smooth |>.imp fun n hn =>
        (unitFilt_anti (Nat.le_succ n)).trans hn
    have h1 : level ξ = Nat.find hP := dite_eq_left hP
    have := Nat.find_spec hP
    rwa [← h1, h0] at this
  not_factor := by
    have := h.not_factor_level
    rwa [h0] at this

variable [Fintype 𝓀[K]] [DecidableEq 𝓀[K]] [Fintype 𝓀[L]] [DecidableEq 𝓀[L]]
  [Fact (Module.finrank 𝓀[K] 𝓀[L] = 2)]

omit [DecidableEq 𝓀[K]] [DecidableEq 𝓀[L]] [Fact (Module.finrank 𝓀[K] 𝓀[L] = 2)] in
/-- The character $\theta$ of $k_L^\times$ of a minimal character of level zero is regular. -/
theorem IsLevelZeroMinimal.isRegular (hu : IsUnramifiedExt K L) {ξ : Lˣ →* ℂˣ}
    (h : IsLevelZeroMinimal ξ) : FiniteGL2.IsRegular 𝓀[K] (residueChar ξ h.trivial_one) :=
  residueChar_ne_comp_frob hu h.trivial_one h.not_factor

/-- **The cuspidal representation of a minimal character of level zero** (BH 19.1). It is the cuspidal representation of $GL_2(k_K)$ of the regular character $\theta$ of $k_L^\times$ of $\xi$. -/
noncomputable def levelZeroCusp (hu : IsUnramifiedExt K L) {ξ : Lˣ →* ℂˣ}
    (h : IsLevelZeroMinimal ξ) : Representation ℂ (GL (Fin 2) 𝓀[K]) (𝓀[K]ˣ → ℂ) :=
  FiniteGL2.cuspidalRep (residueChar ξ h.trivial_one) (h.isRegular hu)

/-- The scalar $z \in GL_2(\mathcal{O}_K)$ acts on `levelZeroCusp` by $\xi(z)$. -/
theorem levelZeroCusp_scalar (hu : IsUnramifiedExt K L) {ξ : Lˣ →* ℂˣ}
    (h : IsLevelZeroMinimal ξ) (z : Kˣ) (hz : scalarGL K 2 z ∈ maxCompact K) :
    levelZeroCusp hu h (redGL K ⟨scalarGL K 2 z, hz⟩) =
      ((ξ.comp (Units.map (algebraMap K L).toMonoidHom) z : ℂˣ) : ℂ) • 1 := by
  rw [levelZeroCusp, redGL_scalarGL, FiniteGL2.cuspidalRep_scalar,
    map_residueUnits_algebraMap,
    residueChar_residueUnits]
  rfl

/-- The representation `levelZeroCusp` is irreducible. -/
instance (hu : IsUnramifiedExt K L) {ξ : Lˣ →* ℂˣ} (h : IsLevelZeroMinimal ξ) :
    (levelZeroCusp hu h).IsIrreducible :=
  FiniteGL2.cuspidalRep_isIrreducible _

/-- **The representation of a minimal character of level zero** (BH 19.1). It is $c\text{-}\mathrm{Ind}_J^{GL_2(K)} \Lambda$ with $J = K^\times GL_2(\mathcal{O}_K)$, where $\Lambda$ is the inflation of `levelZeroCusp` with central character $\xi|_{K^\times}$. -/
noncomputable def levelZeroPairRep (hu : IsUnramifiedExt K L) {ξ : Lˣ →* ℂˣ}
    (h : IsLevelZeroMinimal ξ) : SmoothRep (GL (Fin 2) K) :=
  cIndRep (levelZeroJ K) (levelZeroRep (levelZeroCusp hu h)
    (ξ.comp (Units.map (algebraMap K L).toMonoidHom)) (levelZeroCusp_scalar hu h))

/-- The representation `levelZeroPairRep` is irreducible and supercuspidal. -/
theorem isIrreducible_isSupercuspidal_levelZeroPairRep (hu : IsUnramifiedExt K L)
    {ξ : Lˣ →* ℂˣ} (h : IsLevelZeroMinimal ξ) :
    (levelZeroPairRep hu h).IsIrreducible ∧
      (levelZeroPairRep hu h).IsSupercuspidal (scalarGL K 2) :=
  isIrreducible_isSupercuspidal_cIndRep_levelZeroRep fun w hw =>
    FiniteGL2.cuspidalRep_cuspidal _ w hw

/-- The representation `levelZeroPairRep` is admissible. -/
theorem isAdmissible_levelZeroPairRep (hu : IsUnramifiedExt K L) {ξ : Lˣ →* ℂˣ}
    (h : IsLevelZeroMinimal ξ) : (levelZeroPairRep hu h).IsAdmissible :=
  isAdmissible_of_isIrreducible _ (isIrreducible_isSupercuspidal_levelZeroPairRep hu h).1

/-- The central character of `levelZeroPairRep` is $\xi|_{K^\times}$. -/
theorem hasCentralChar_levelZeroPairRep (hu : IsUnramifiedExt K L) {ξ : Lˣ →* ℂˣ}
    (h : IsLevelZeroMinimal ξ) :
    (levelZeroPairRep hu h).HasCentralChar (ξ.comp (Units.map (algebraMap K L).toMonoidHom)) := by
  intro a f
  have hJ : scalarGL K 2 a ∈ levelZeroJ K := le_sup_left (b := maxCompact K) ⟨a, rfl⟩
  refine (cIndRep.ρ_center (scalarGL_mem_center a) hJ ?_ f).trans (Units.smul_def _ _).symm
  refine (centralExt_apply (H := maxCompact K) range_scalarGL_le_center (levelZeroCusp_scalar hu h)
    (⟨scalarGL K 2 a, hJ⟩ : ((scalarGL K 2).range ⊔ maxCompact K : Subgroup (GL (Fin 2) K)))
    (one_mem _) (mul_one _).symm).trans ?_
  rw [MonoidHom.comp_apply, show (⟨1, one_mem _⟩ : maxCompact K) = 1 from rfl, map_one]

/-- **The class of a minimal character of level zero**, as an irreducible admissible representation. -/
noncomputable def levelZeroPairIrr (hu : IsUnramifiedExt K L) {ξ : Lˣ →* ℂˣ}
    (h : IsLevelZeroMinimal ξ) : IrrRep (GL (Fin 2) K) :=
  ⟨levelZeroPairRep hu h, (isIrreducible_isSupercuspidal_levelZeroPairRep hu h).1,
    isAdmissible_levelZeroPairRep hu h⟩

end Pair

end Langlands.LocalGL2
