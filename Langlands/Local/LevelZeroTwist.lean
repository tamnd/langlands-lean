/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.LevelZeroPairs
import Langlands.Local.FiniteGL2Iso
import Langlands.Local.CIndRepTwist
import Langlands.Local.TypeContragredient

/-!
# Twisting the level zero representations

Let $L / K$ be quadratic unramified. The reduction of the Galois conjugation of $L / K$ is the Frobenius of $k_L / k_K$, so the reduction of $N_{L/K}(u)$ is $N_{k_L / k_K}(\bar u)$ for $u \in U^0_L$. This file shows how the level zero representation $\pi_\xi$ of `Langlands.LocalGL2.levelZeroPairRep` behaves under twists, contragredients and automorphisms of $L$.

## Main results

* `Langlands.LocalGL2.levelZeroPairRep_twistChar_iso`: for $\varphi$ trivial on $U^1_K$, $\pi_{\xi \otimes \varphi_L} \cong \pi_\xi \otimes \varphi \circ \det$.
* `Langlands.LocalGL2.cIndRep_iso_of_iso_contragredient`: the contragredient of an irreducible compact induction from an open subgroup is the compact induction of the dual.
* `Langlands.LocalGL2.levelZeroPairRep_inv_iso`: the contragredient of $\pi_\xi$ is $\pi_{\xi^{-1}}$.
* `Langlands.LocalGL2.levelZeroPairRep_inv_twist_iso`: the contragredient of $\pi_\xi \otimes \theta$ is $\pi_{\xi^{-1}} \otimes \theta^{-1}$.
* `Langlands.LocalGL2.levelZeroPairRep_comp_unitsMap`: $\pi_{\xi \circ \tau} = \pi_\xi$ for each $K$-automorphism $\tau$ of $L$.
-/

namespace Langlands.LocalGL2

open GL2 LocalGL1 ValuativeRel WeilGroup FiniteExt SmoothRep

universe u

section Frob

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [Valuation.HasExtension (valuation F) (valuation E)]

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
/-- The image of $U^0_F$ in $E^\times$ lies in $U^0_E$. -/
theorem inclUnits_mem_unitFilt_zero {z : Fˣ} (hz : z ∈ unitFilt F 0) :
    inclUnits F E z ∈ unitFilt E 0 := by
  rw [mem_unitFilt_zero_iff]
  change ord E (algebraMap F E z) = 0
  rw [ord_algebraMap, hz.1, mul_zero]

/-- The norm maps $U^0_E$ into $U^0_F$. -/
theorem normUnits_mem_unitFilt_zero {u : Eˣ} (hu : u ∈ unitFilt E 0) :
    normUnits F E u ∈ unitFilt F 0 :=
  normUnits_mem_unitFilt (by rwa [mul_zero])

/-- The conjugate of an element of $U^0_E$ lies in $U^0_E$. -/
theorem galConjUnits_mem_unitFilt_zero {u : Eˣ} (hu : u ∈ unitFilt E 0) :
    galConjUnits F E u ∈ unitFilt E 0 :=
  (unitsMap_mem_unitFilt_iff _ _ _).2 hu

/-- The reduction commutes with the inclusion $F^\times \to E^\times$ on $U^0_F$. -/
theorem residueUnits_inclUnits {z : Fˣ} (hz : z ∈ unitFilt F 0) :
    residueUnits ⟨inclUnits F E z, inclUnits_mem_unitFilt_zero hz⟩ =
      Units.map (algebraMap 𝓀[F] 𝓀[E] : 𝓀[F] →* 𝓀[E]) (residueUnits ⟨z, hz⟩) :=
  Units.ext rfl

/-- The reduction of $\sigma(u)$ is the reduction of $\sigma$ at $\bar u$. -/
theorem residueUnits_galConjUnits {u : Eˣ} (hu : u ∈ unitFilt E 0) :
    residueUnits ⟨galConjUnits F E u, galConjUnits_mem_unitFilt_zero hu⟩ =
      Units.map ((residueAlgEquiv (galConj F E) : 𝓀[E] ≃ₐ[𝓀[F]] 𝓀[E]) : 𝓀[E] →* 𝓀[E])
        (residueUnits ⟨u, hu⟩) :=
  Units.ext rfl

/-- For $u \in U^0_E$, the image of $\overline{N_{E/F}(u)}$ in $k_E$ is $\bar u \, \bar\sigma(\bar u)$. -/
theorem algebraMap_residueUnits_normUnits {u : Eˣ} (hu : u ∈ unitFilt E 0) :
    algebraMap 𝓀[F] 𝓀[E] (residueUnits ⟨normUnits F E u, normUnits_mem_unitFilt_zero hu⟩ : 𝓀[F]) =
      (residueUnits ⟨u, hu⟩ : 𝓀[E]) *
        residueAlgEquiv (galConj F E) (residueUnits ⟨u, hu⟩ : 𝓀[E]) := by
  have hN : inclUnits F E (normUnits F E u) = u * galConjUnits F E u :=
    Units.ext (algebraMap_norm_eq_mul (u : E))
  have h1 := congrArg (fun x : 𝓀[E]ˣ => (x : 𝓀[E]))
    (residueUnits_inclUnits (F := F) (E := E) (normUnits_mem_unitFilt_zero hu))
  have h2 : residueUnits ⟨inclUnits F E (normUnits F E u),
      inclUnits_mem_unitFilt_zero (normUnits_mem_unitFilt_zero hu)⟩ =
      residueUnits ⟨u, hu⟩ * residueUnits ⟨galConjUnits F E u, galConjUnits_mem_unitFilt_zero hu⟩ := by
    rw [← map_mul]
    congr 1
    exact Subtype.ext hN
  rw [h2, residueUnits_galConjUnits hu] at h1
  exact h1.symm

variable [Fintype 𝓀[F]]

/-- If every square of a finite extension $l$ of a finite field $k$ lies in $k$, then $l = k$. -/
theorem _root_.Langlands.FiniteGL2.bot_eq_top_of_sq_mem {k l : Type*} [Field k] [Fintype k]
    [Field l] [Finite l] [Algebra k l] (h : ∀ y : l, y ^ 2 ∈ (⊥ : Subalgebra k l)) :
    (⊥ : Subalgebra k l) = ⊤ := by
  have : Fintype l := Fintype.ofFinite l
  refine eq_top_iff.2 fun y _ => ?_
  by_cases h2 : (2 : l) = 0
  · have hc : ringChar l = 2 := by
      have : CharP l 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by exact_mod_cast h2)
      exact ringChar.eq l 2
    obtain ⟨z, rfl⟩ := FiniteField.isSquare_of_char_two hc y
    rw [← sq]
    exact h z
  · have h2' : (2 : l) ∈ (⊥ : Subalgebra k l) := by
      rw [← map_ofNat (algebraMap k l) 2]
      exact Subalgebra.algebraMap_mem _ _
    have hinv : (2 : l)⁻¹ ∈ (⊥ : Subalgebra k l) := by
      obtain ⟨c, hc⟩ := Algebra.mem_bot.1 h2'
      rw [← hc, ← map_inv₀]
      exact Subalgebra.algebraMap_mem _ _
    have hy : y = 2⁻¹ * ((y + 1) ^ 2 - y ^ 2 - 1) := by
      field_simp
      ring
    rw [hy]
    exact Subalgebra.mul_mem _ hinv
      (Subalgebra.sub_mem _ (Subalgebra.sub_mem _ (h _) (h _)) (Subalgebra.one_mem _))

/-- **The reduction of the conjugation is the Frobenius.** If $E / F$ is unramified, so that $k_E$ has degree $2$ over $k_F$, then $\bar\sigma$ is the Frobenius of $k_E / k_F$. -/
theorem residueAlgEquiv_galConj (h2 : Module.finrank 𝓀[F] 𝓀[E] = 2) :
    residueAlgEquiv (galConj F E) = FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[F] 𝓀[E] := by
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow 𝓀[F] 𝓀[E]).2
    (residueAlgEquiv (galConj F E))
  have hn2 : n.1 < 2 := h2 ▸ n.2
  dsimp only at hn
  rw [← hn]
  rcases (by omega : n.1 = 0 ∨ n.1 = 1) with h0 | h1
  · exfalso
    rw [h0, pow_zero] at hn
    have hsq : ∀ y : 𝓀[E], y ^ 2 ∈ (⊥ : Subalgebra 𝓀[F] 𝓀[E]) := by
      intro y
      by_cases hy : y = 0
      · rw [hy, sq, mul_zero]
        exact Subalgebra.zero_mem _
      obtain ⟨u, hu⟩ := residueUnits_surjective (Units.mk0 y hy)
      have h := algebraMap_residueUnits_normUnits (F := F) u.2
      rw [← hn] at h
      have hy' : (residueUnits ⟨(u : Eˣ), u.2⟩ : 𝓀[E]) = y := by
        rw [show (⟨(u : Eˣ), u.2⟩ : unitFilt E 0) = u from rfl, hu]
        rfl
      rw [hy', AlgEquiv.one_apply, ← sq] at h
      rw [← h]
      exact Subalgebra.algebraMap_mem _ _
    have := Subalgebra.bot_eq_top_iff_finrank_eq_one.1 (FiniteGL2.bot_eq_top_of_sq_mem hsq)
    omega
  · rw [h1, pow_one]

end Frob

section Det

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- A unit of $\mathcal{O}_K$ lies in $U^0_K$. -/
theorem mem_unitFilt_zero_of_integerUnits (v : 𝒪[K]ˣ) :
    Units.map (𝒪[K].subtype : 𝒪[K] →* K) v ∈ unitFilt K 0 := by
  set z := Units.map (𝒪[K].subtype : 𝒪[K] →* K) v
  have h1 : valuation K (z : K) ≤ 1 := (v : 𝒪[K]).2
  have h2 : valuation K ((z⁻¹ : Kˣ) : K) ≤ 1 := ((v⁻¹ : 𝒪[K]ˣ) : 𝒪[K]).2
  rw [valuation_le_one_iff z.ne_zero] at h1
  rw [valuation_le_one_iff (z⁻¹).ne_zero, Units.val_inv_eq_inv_val, ord_inv z.ne_zero] at h2
  exact mem_unitFilt_zero_iff.2 (by omega)

/-- The reduction of a unit of $\mathcal{O}_K$, seen in $U^0_K$, is its residue class. -/
theorem residueUnits_integerUnits (v : 𝒪[K]ˣ) :
    residueUnits ⟨_, mem_unitFilt_zero_of_integerUnits v⟩ =
      Units.map (IsLocalRing.residue 𝒪[K] : 𝒪[K] →* 𝓀[K]) v :=
  Units.ext rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The determinant of $k \in GL_2(\mathcal{O}_K)$ is the image of the determinant of its integral matrix. -/
theorem det_eq_map_det_toGLInt (k : maxCompact K) :
    Matrix.GeneralLinearGroup.det (k : GL (Fin 2) K) =
      Units.map (𝒪[K].subtype : 𝒪[K] →* K) (Matrix.GeneralLinearGroup.det (toGLInt K k)) := by
  refine Units.ext ?_
  rw [Matrix.GeneralLinearGroup.val_det_apply, Units.coe_map, Matrix.GeneralLinearGroup.val_det_apply]
  change _ = (𝒪[K].subtype : 𝒪[K] →+* K) (toIntMat K k).det
  rw [RingHom.map_det]
  rfl

/-- The determinant of $k \in GL_2(\mathcal{O}_K)$ lies in $U^0_K$. -/
theorem det_mem_unitFilt_zero (k : maxCompact K) :
    Matrix.GeneralLinearGroup.det (k : GL (Fin 2) K) ∈ unitFilt K 0 := by
  rw [det_eq_map_det_toGLInt]
  exact mem_unitFilt_zero_of_integerUnits _

/-- The determinant of the reduction of $k \in GL_2(\mathcal{O}_K)$ is the reduction of its determinant. -/
theorem det_redGL (k : maxCompact K) :
    Matrix.GeneralLinearGroup.det (redGL K k) = residueUnits ⟨_, det_mem_unitFilt_zero k⟩ := by
  have : (⟨_, det_mem_unitFilt_zero k⟩ : unitFilt K 0) =
      ⟨_, mem_unitFilt_zero_of_integerUnits (Matrix.GeneralLinearGroup.det (toGLInt K k))⟩ :=
    Subtype.ext (det_eq_map_det_toGLInt k)
  rw [this, residueUnits_integerUnits]
  exact Matrix.GeneralLinearGroup.map_det _ _

/-- For a character $\varphi$ of $K^\times$ trivial on $U^1_K$, $\bar\varphi(\det \bar k) = \varphi(\det k)$ on $GL_2(\mathcal{O}_K)$. -/
theorem residueChar_det_redGL (φ : Kˣ →* ℂˣ) (hφ : unitFilt K 1 ≤ φ.ker) (k : maxCompact K) :
    residueChar φ hφ (Matrix.GeneralLinearGroup.det (redGL K k)) =
      φ (Matrix.GeneralLinearGroup.det (k : GL (Fin 2) K)) := by
  rw [det_redGL, residueChar_residueUnits]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The determinant of the scalar matrix $z$ in $GL_2(K)$ is $z^2$. -/
theorem det_scalarGL_two (z : Kˣ) : Matrix.GeneralLinearGroup.det (scalarGL K 2 z) = z ^ 2 := by
  refine Units.ext ?_
  simp [scalarGL, sq]

variable {W W' : Type u} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- **Twisting the inflation.** Let $e : W' \to W$ be a linear isomorphism with $e \circ \sigma'(g) = \bar\varphi(\det g) \sigma(g) \circ e$, and let $\omega'(z) = \omega(z) \varphi(z)^2$. Then $e$ intertwines the inflation of $(\sigma', \omega')$ with the twist of the inflation of $(\sigma, \omega)$ by $\varphi \circ \det$. -/
theorem levelZeroRep_twist_apply {σ : Representation ℂ (GL (Fin 2) 𝓀[K]) W}
    {σ' : Representation ℂ (GL (Fin 2) 𝓀[K]) W'} {ω ω' : Kˣ →* ℂˣ}
    (hω : ∀ (z : Kˣ) (hz : scalarGL K 2 z ∈ maxCompact K),
      σ (redGL K ⟨scalarGL K 2 z, hz⟩) = (ω z : ℂ) • 1)
    (hω' : ∀ (z : Kˣ) (hz : scalarGL K 2 z ∈ maxCompact K),
      σ' (redGL K ⟨scalarGL K 2 z, hz⟩) = (ω' z : ℂ) • 1)
    (φ : Kˣ →* ℂˣ) (hφ : unitFilt K 1 ≤ φ.ker) (hωφ : ∀ z, ω' z = ω z * φ z ^ 2)
    (e : W' ≃ₗ[ℂ] W)
    (he : ∀ g w, e (σ' g w) =
      (residueChar φ hφ (Matrix.GeneralLinearGroup.det g) : ℂ) • σ g (e w))
    (j : levelZeroJ K) (w : W') :
    e (levelZeroRep σ' ω' hω' j w) =
      twistRepr (levelZeroRep σ ω hω) ((detChar K 2 φ).comp (levelZeroJ K).subtype) j (e w) := by
  obtain ⟨z, k, hk, hj⟩ := exists_mul_of_mem_sup_range (scalarGL K 2) range_scalarGL_le_center j.2
  rw [twistRepr_apply]
  change e (centralExt (scalarGL K 2) (σ'.comp (redGL K)) ω' range_scalarGL_le_center hω' j w) =
    _ • centralExt (scalarGL K 2) (σ.comp (redGL K)) ω range_scalarGL_le_center hω j (e w)
  rw [centralExt_apply range_scalarGL_le_center hω' j hk hj,
    centralExt_apply range_scalarGL_le_center hω j hk hj]
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, MonoidHom.comp_apply, he,
    residueChar_det_redGL, smul_smul, smul_smul]
  congr 1
  rw [MonoidHom.comp_apply, Subgroup.coe_subtype, detChar, MonoidHom.comp_apply, hj, map_mul,
    det_scalarGL_two, map_mul, hωφ, map_pow]
  push_cast
  ring

/-- **The dual of the inflation.** Let $e : W' \to W^*$ be a linear isomorphism with $e \circ \sigma'(g) = \sigma^*(g) \circ e$. Then $e$ intertwines the inflation of $(\sigma', \omega^{-1})$ with the dual of the inflation of $(\sigma, \omega)$. -/
theorem levelZeroRep_dual_apply {σ : Representation ℂ (GL (Fin 2) 𝓀[K]) W}
    {σ' : Representation ℂ (GL (Fin 2) 𝓀[K]) W'} {ω : Kˣ →* ℂˣ}
    (hω : ∀ (z : Kˣ) (hz : scalarGL K 2 z ∈ maxCompact K),
      σ (redGL K ⟨scalarGL K 2 z, hz⟩) = (ω z : ℂ) • 1)
    (hω' : ∀ (z : Kˣ) (hz : scalarGL K 2 z ∈ maxCompact K),
      σ' (redGL K ⟨scalarGL K 2 z, hz⟩) = ((ω⁻¹ : Kˣ →* ℂˣ) z : ℂ) • 1)
    (e : W' ≃ₗ[ℂ] Module.Dual ℂ W) (he : ∀ g w, e (σ' g w) = σ.dual g (e w))
    (j : levelZeroJ K) (w : W') :
    e (levelZeroRep σ' ω⁻¹ hω' j w) = (levelZeroRep σ ω hω).dual j (e w) := by
  obtain ⟨z, k, hk, hj⟩ := exists_mul_of_mem_sup_range (scalarGL K 2) range_scalarGL_le_center j.2
  have hj' : ((j⁻¹ : levelZeroJ K) : GL (Fin 2) K) = scalarGL K 2 z⁻¹ * k⁻¹ := by
    rw [Subgroup.coe_inv, hj, mul_inv_rev, map_inv]
    exact ((Subgroup.mem_center_iff.1 (scalarGL_mem_center z⁻¹)) k⁻¹)
  change e (centralExt (scalarGL K 2) (σ'.comp (redGL K)) ω⁻¹ range_scalarGL_le_center hω' j w) =
    (e w).comp (centralExt (scalarGL K 2) (σ.comp (redGL K)) ω range_scalarGL_le_center hω j⁻¹)
  rw [centralExt_apply range_scalarGL_le_center hω' j hk hj,
    centralExt_apply range_scalarGL_le_center hω j⁻¹ (inv_mem hk) hj', LinearMap.smul_apply,
    map_smul, MonoidHom.comp_apply, he, LinearMap.comp_smul, map_inv, MonoidHom.inv_apply]
  congr 1

end Det

section Dual

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {J : Subgroup G} {W : Type u} [AddCommGroup W] [Module ℂ W] {Λ : Representation ℂ J W}

/-- The linear form $f \mapsto \mu(f(1))$ on $c\text{-}\mathrm{Ind}_J^G \Lambda$, for a linear form $\mu$ on $W$. -/
def evalOneDual (μ : Module.Dual ℂ W) : Module.Dual ℂ (cIndRep J Λ).V :=
  μ ∘ₗ cIndRep.eval J Λ 1

/-- The group $J$ acts on the forms `evalOneDual` through the dual of $\Lambda$. -/
theorem dual_evalOneDual (j : J) (μ : Module.Dual ℂ W) :
    (cIndRep J Λ).ρ.dual j (evalOneDual μ) = evalOneDual (Λ.dual j μ) := by
  refine LinearMap.ext fun f => ?_
  change μ (cIndRep.toFun f (1 * (j : G)⁻¹)) = μ (Λ j⁻¹ (cIndRep.toFun f 1))
  rw [one_mul, ← cIndRep.toFun_mul_left, mul_one]
  rfl

/-- The forms `evalOneDual` are smooth, when $\Lambda$ has open kernel and $J$ is open. -/
theorem evalOneDual_mem (hJ : IsOpen (J : Set G)) (hΛ : IsOpen (Λ.ker : Set J))
    (μ : Module.Dual ℂ W) : evalOneDual (Λ := Λ) μ ∈ smoothVectors (cIndRep J Λ).ρ.dual := by
  change IsOpen ((vecStabilizer (cIndRep J Λ).ρ.dual (evalOneDual μ) : Subgroup G) : Set G)
  refine Subgroup.isOpen_mono (H₁ := Λ.ker.map J.subtype) ?_ ?_
  · rintro _ ⟨j, hj, rfl⟩
    rw [mem_vecStabilizer]
    change (cIndRep J Λ).ρ.dual j (evalOneDual μ) = _
    rw [dual_evalOneDual]
    congr 1
    refine LinearMap.ext fun w => ?_
    change μ (Λ j⁻¹ w) = μ w
    rw [MonoidHom.mem_ker.1 (inv_mem (show j ∈ Λ.ker from hj)), one_apply_eq_self]
  · rw [Subgroup.coe_map]
    exact hJ.isOpenMap_subtype_val _ hΛ

/-- The map $\mu \mapsto (f \mapsto \mu(f(1)))$ from $W^*$ to the contragredient of $c\text{-}\mathrm{Ind}_J^G \Lambda$. -/
def evalOneContra (hJ : IsOpen (J : Set G)) (hΛ : IsOpen (Λ.ker : Set J)) :
    Module.Dual ℂ W →ₗ[ℂ] (cIndRep J Λ).contragredient.V where
  toFun μ := ⟨evalOneDual μ, evalOneDual_mem hJ hΛ μ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The contragredient of a compactly induced representation.** Let $J$ be open and $\Lambda$ a representation of $J$ with open kernel on a nonzero space $W$. Let $\Lambda'$ be a representation of $J$ isomorphic to the dual of $\Lambda$, with $c\text{-}\mathrm{Ind}_J^G \Lambda'$ irreducible. Each irreducible $\pi'$ isomorphic to the contragredient of $c\text{-}\mathrm{Ind}_J^G \Lambda$ is isomorphic to $c\text{-}\mathrm{Ind}_J^G \Lambda'$. -/
theorem cIndRep_iso_of_iso_contragredient [Nontrivial W] (hJ : IsOpen (J : Set G))
    (hΛ : IsOpen (Λ.ker : Set J)) {W' : Type u} [AddCommGroup W'] [Module ℂ W']
    {Λ' : Representation ℂ J W'} (hΛ' : IsOpen (Λ'.ker : Set J))
    (hind : (cIndRep J Λ').IsIrreducible) (e : W' ≃ₗ[ℂ] Module.Dual ℂ W)
    (he : ∀ j w, e (Λ' j w) = Λ.dual j (e w)) {π' : SmoothRep G} (hπ' : π'.IsIrreducible)
    (hiso : π'.Iso (cIndRep J Λ).contragredient) : (cIndRep J Λ').Iso π' := by
  obtain ⟨φ, hφ⟩ := hiso.symm
  refine cIndRep_iso_of_hom hJ hΛ' hind hπ' (φ.toLinearMap ∘ₗ evalOneContra hJ hΛ ∘ₗ e.toLinearMap)
    ?_ fun j w => ?_
  · obtain ⟨w, hw⟩ := exists_ne (0 : W)
    obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_ne_zero ℂ hw
    intro h
    have h1 : φ (evalOneContra hJ hΛ μ) = 0 := by
      simpa using LinearMap.congr_fun h (e.symm μ)
    rw [LinearEquiv.map_eq_zero_iff] at h1
    change (⟨evalOneDual μ, evalOneDual_mem hJ hΛ μ⟩ : smoothVectors (cIndRep J Λ).ρ.dual) = 0
      at h1
    have h2 : μ (cIndRepBasicFun J Λ w 1) = 0 :=
      congr_arg (fun l : smoothVectors (cIndRep J Λ).ρ.dual => l.1 (cIndRepBasic J Λ hJ hΛ w)) h1
    rw [cIndRepBasicFun_of_mem J Λ w J.one_mem, show (⟨1, J.one_mem⟩ : J) = 1 from rfl, map_one,
      one_apply_eq_self] at h2
    exact hμ h2
  · change π'.ρ j (φ (evalOneContra hJ hΛ (e w))) = φ (evalOneContra hJ hΛ (e (Λ' j w)))
    rw [← hφ, he]
    congr 1
    exact Subtype.ext (dual_evalOneDual j (e w))

/-- **The contragredient of a twisted compactly induced representation.** With the hypotheses of `cIndRep_iso_of_iso_contragredient`, let $\theta$ be a character of $G$ with open kernel. Each irreducible $\pi'$ isomorphic to the contragredient of $(c\text{-}\mathrm{Ind}_J^G \Lambda) \otimes \theta$ is isomorphic to $(c\text{-}\mathrm{Ind}_J^G \Lambda') \otimes \theta^{-1}$. -/
theorem cIndRep_twist_iso_of_iso_contragredient [Nontrivial W] (hJ : IsOpen (J : Set G))
    (hΛ : IsOpen (Λ.ker : Set J)) {W' : Type u} [AddCommGroup W'] [Module ℂ W']
    {Λ' : Representation ℂ J W'} (hΛ' : IsOpen (Λ'.ker : Set J))
    (hind : (cIndRep J Λ').IsIrreducible) (e : W' ≃ₗ[ℂ] Module.Dual ℂ W)
    (he : ∀ j w, e (Λ' j w) = Λ.dual j (e w)) (θ : G →* ℂˣ) (hθ : IsOpen (θ.ker : Set G))
    (hθ' : IsOpen ((θ⁻¹).ker : Set G)) {π' : SmoothRep G} (hπ' : π'.IsIrreducible)
    (hiso : π'.Iso ((cIndRep J Λ).twist θ hθ).contragredient) :
    ((cIndRep J Λ').twist θ⁻¹ hθ').Iso π' := by
  have hJθ : IsOpen ((θ.comp J.subtype).ker : Set J) :=
    continuous_subtype_val.isOpen_preimage _ hθ
  have hJθ' : IsOpen (((θ⁻¹).comp J.subtype).ker : Set J) :=
    continuous_subtype_val.isOpen_preimage _ hθ'
  have hindT : (cIndRep J (twistRepr Λ' ((θ⁻¹).comp J.subtype))).IsIrreducible :=
    (hind.twist θ⁻¹ hθ').of_iso (cIndRep_twistRepr_iso θ⁻¹ hθ').symm
  have heT : ∀ j w, e (twistRepr Λ' ((θ⁻¹).comp J.subtype) j w) =
      (twistRepr Λ (θ.comp J.subtype)).dual j (e w) := by
    intro j w
    rw [twistRepr_apply, map_smul, he]
    refine LinearMap.ext fun w' => ?_
    change ((θ⁻¹ : G →* ℂˣ) (j : G) : ℂ) • (e w) (Λ j⁻¹ w') =
      (e w) ((θ ((j⁻¹ : J) : G) : ℂ) • Λ j⁻¹ w')
    rw [map_smul, InvMemClass.coe_inv, map_inv θ, MonoidHom.inv_apply]
  have h1 := iso_contragredient_of_iso (cIndRep_twistRepr_iso (Λ := Λ) θ hθ).symm
  exact (cIndRep_twistRepr_iso θ⁻¹ hθ').symm.trans
    (cIndRep_iso_of_iso_contragredient hJ (isOpen_ker_twistRepr hΛ hJθ)
      (isOpen_ker_twistRepr hΛ' hJθ') hindT e heT hπ' (hiso.trans h1))

end Dual

section Pair

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
  [Algebra.IsSeparable K L]
variable [Fintype 𝓀[K]] [DecidableEq 𝓀[K]] [Fintype 𝓀[L]] [DecidableEq 𝓀[L]]
  [Fact (Module.finrank 𝓀[K] 𝓀[L] = 2)]

/-- **The reduction of the norm** for $L / K$ unramified: $\overline{N_{L/K}(u)} = N_{k_L/k_K}(\bar u)$. -/
theorem residueUnits_normUnits {u : Lˣ} (hu : u ∈ unitFilt L 0) :
    residueUnits ⟨normUnits K L u, normUnits_mem_unitFilt_zero hu⟩ =
      FiniteGL2.normUnits 𝓀[K] 𝓀[L] (residueUnits ⟨u, hu⟩) := by
  refine Units.ext ((algebraMap 𝓀[K] 𝓀[L]).injective ?_)
  rw [algebraMap_residueUnits_normUnits, residueAlgEquiv_galConj Fact.out]
  exact (FiniteGL2.algebraMap_norm _).symm

variable {ξ : Lˣ →* ℂˣ} {φ : Kˣ →* ℂˣ}

omit [Fintype 𝓀[K]] [DecidableEq 𝓀[K]] [Fintype 𝓀[L]] [DecidableEq 𝓀[L]]
  [Fact (Module.finrank 𝓀[K] 𝓀[L] = 2)] in
/-- The character $\xi \otimes \varphi_L$ of a character $\xi$ trivial on $U^1_L$ and a character $\varphi$ trivial on $U^1_K$ is trivial on $U^1_L$, when $L / K$ is unramified. -/
theorem trivial_one_twistChar (hu : IsUnramifiedExt K L) (h1 : unitFilt L 1 ≤ ξ.ker)
    (hφ : unitFilt K 1 ≤ φ.ker) : unitFilt L 1 ≤ (twistChar K L ξ φ).ker := by
  intro x hx
  have hN : normUnits K L x ∈ unitFilt K 1 := by
    refine normUnits_mem_unitFilt ?_
    rwa [hu, ord_unif]
  rw [MonoidHom.mem_ker, twistChar, MonoidHom.mul_apply, MonoidHom.comp_apply, h1 hx, hφ hN,
    mul_one]

/-- **The reduction of a twist.** The character of $k_L^\times$ of $\xi \otimes \varphi_L$ is $\bar\xi \cdot (\bar\varphi \circ N_{k_L/k_K})$. -/
theorem residueChar_twistChar (hu : IsUnramifiedExt K L) (h1 : unitFilt L 1 ≤ ξ.ker)
    (hφ : unitFilt K 1 ≤ φ.ker) :
    residueChar (twistChar K L ξ φ) (trivial_one_twistChar hu h1 hφ) =
      residueChar ξ h1 * (residueChar φ hφ).comp (FiniteGL2.normUnits 𝓀[K] 𝓀[L]) := by
  refine MonoidHom.ext fun y => ?_
  obtain ⟨u, rfl⟩ := residueUnits_surjective y
  rw [residueChar_residueUnits, MonoidHom.mul_apply, residueChar_residueUnits, MonoidHom.comp_apply,
    show u = ⟨(u : Lˣ), u.2⟩ from rfl, ← residueUnits_normUnits, residueChar_residueUnits]
  rfl

omit [Fintype 𝓀[K]] [DecidableEq 𝓀[K]] [Fintype 𝓀[L]] [DecidableEq 𝓀[L]]
  [Fact (Module.finrank 𝓀[K] 𝓀[L] = 2)] in
/-- The twist of a minimal character of level zero by a character trivial on $U^1_K$ is minimal of level zero. -/
theorem IsLevelZeroMinimal.twistChar (hu : IsUnramifiedExt K L) (h : IsLevelZeroMinimal ξ)
    (hφ : unitFilt K 1 ≤ φ.ker) : IsLevelZeroMinimal (twistChar K L ξ φ) where
  trivial_one := trivial_one_twistChar hu h.trivial_one hφ
  not_factor := by
    rintro ⟨ψ, hψ⟩
    refine h.not_factor ⟨ψ * φ⁻¹, fun u hu0 => ?_⟩
    have := hψ u hu0
    rw [LocalGL2.twistChar, MonoidHom.mul_apply, MonoidHom.comp_apply] at this
    rw [MonoidHom.mul_apply, ← this, MonoidHom.inv_apply, mul_inv_cancel_right]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra.IsSeparable K L] [Fintype 𝓀[K]] [DecidableEq 𝓀[K]] [Fintype 𝓀[L]]
  [DecidableEq 𝓀[L]] [Fact (Module.finrank 𝓀[K] 𝓀[L] = 2)] in
/-- The restriction to $K^\times$ of $\xi \otimes \varphi_L$ is $z \mapsto \xi(z) \varphi(z)^2$. -/
theorem twistChar_comp_algebraMap (z : Kˣ) :
    (twistChar K L ξ φ).comp (Units.map (algebraMap K L).toMonoidHom) z =
      ξ.comp (Units.map (algebraMap K L).toMonoidHom) z * φ z ^ 2 := by
  rw [MonoidHom.comp_apply, twistChar, MonoidHom.mul_apply, MonoidHom.comp_apply,
    MonoidHom.comp_apply]
  congr 1
  rw [← map_pow, ← normUnits_inclUnits (F := K) (E := L) z]
  rfl

/-- Equal regular characters give equal cuspidal representations. -/
theorem _root_.Langlands.FiniteGL2.cuspidalRep_congr {k l : Type*} [Field k] [Fintype k]
    [DecidableEq k] [Field l] [Fintype l] [DecidableEq l] [Algebra k l]
    [Fact (Module.finrank k l = 2)] {θ θ' : lˣ →* ℂˣ} (h : θ = θ')
    (hθ : FiniteGL2.IsRegular k θ) (hθ' : FiniteGL2.IsRegular k θ') :
    FiniteGL2.cuspidalRep θ hθ = FiniteGL2.cuspidalRep θ' hθ' := by
  subst h
  rfl

/-- **Twisting the representation of a level zero character** (Bushnell and Henniart, The local Langlands conjecture for GL(2), 19.3). For $\varphi$ trivial on $U^1_K$, the representation of $\xi \otimes \varphi_L$ is the twist of the representation of $\xi$ by $\varphi \circ \det$. -/
theorem levelZeroPairRep_twistChar_iso (hu : IsUnramifiedExt K L) (h : IsLevelZeroMinimal ξ)
    (hφ : unitFilt K 1 ≤ φ.ker) (hφo : IsOpen ((detChar K 2 φ).ker : Set (GL (Fin 2) K))) :
    (levelZeroPairRep hu (h.twistChar hu hφ)).Iso
      ((levelZeroPairRep hu h).twist (detChar K 2 φ) hφo) := by
  have hreg := h.isRegular hu
  have hc : levelZeroCusp hu (h.twistChar hu hφ) =
      FiniteGL2.cuspidalRep (residueChar ξ h.trivial_one *
        (residueChar φ hφ).comp (FiniteGL2.normUnits 𝓀[K] 𝓀[L]))
        (hreg.mul_comp_norm (residueChar φ hφ)) :=
    FiniteGL2.cuspidalRep_congr (residueChar_twistChar hu h.trivial_one hφ) _ _
  obtain ⟨E⟩ := FiniteGL2.cuspidalRep_twist hreg (residueChar φ hφ)
  have he : ∀ g w, E.toLinearEquiv (levelZeroCusp hu (h.twistChar hu hφ) g w) =
      (residueChar φ hφ (Matrix.GeneralLinearGroup.det g) : ℂ) •
        levelZeroCusp hu h g (E.toLinearEquiv w) := by
    intro g w
    rw [hc]
    exact Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap g w
  refine (cIndRep_iso_of_equiv E.toLinearEquiv fun j w => ?_).trans (cIndRep_twistRepr_iso _ hφo)
  exact levelZeroRep_twist_apply _ _ φ hφ twistChar_comp_algebraMap _ he j w

omit [Algebra.IsSeparable K L] [Fintype 𝓀[K]] [DecidableEq 𝓀[K]] [Fintype 𝓀[L]]
  [DecidableEq 𝓀[L]] [Fact (Module.finrank 𝓀[K] 𝓀[L] = 2)] in
/-- The inverse of a minimal character of level zero is minimal of level zero. -/
theorem IsLevelZeroMinimal.inv (h : IsLevelZeroMinimal ξ) : IsLevelZeroMinimal ξ⁻¹ where
  trivial_one x hx := by
    rw [MonoidHom.mem_ker, MonoidHom.inv_apply, h.trivial_one hx, inv_one]
  not_factor := by
    rintro ⟨ψ, hψ⟩
    refine h.not_factor ⟨ψ⁻¹, fun u hu0 => ?_⟩
    rw [MonoidHom.inv_apply, ← hψ u hu0, MonoidHom.inv_apply, inv_inv]

omit [Algebra.IsSeparable K L] [Fintype 𝓀[K]]
  [DecidableEq 𝓀[K]] [Fintype 𝓀[L]] [DecidableEq 𝓀[L]] [Fact (Module.finrank 𝓀[K] 𝓀[L] = 2)] in
/-- The reduction of $\xi^{-1}$ is the inverse of the reduction of $\xi$. -/
theorem residueChar_inv (h1 : unitFilt L 1 ≤ ξ.ker) (h1' : unitFilt L 1 ≤ (ξ⁻¹).ker) :
    residueChar ξ⁻¹ h1' = (residueChar ξ h1)⁻¹ := by
  refine MonoidHom.ext fun y => ?_
  obtain ⟨u, rfl⟩ := residueUnits_surjective y
  rw [residueChar_residueUnits, MonoidHom.inv_apply, MonoidHom.inv_apply, residueChar_residueUnits]

/-- **The contragredient of the representation of a level zero character** (Bushnell and Henniart, The local Langlands conjecture for GL(2), 19.4). Each irreducible representation isomorphic to the contragredient of the representation of $\xi$ is isomorphic to the representation of $\xi^{-1}$. -/
theorem levelZeroPairRep_inv_iso (hu : IsUnramifiedExt K L) (h : IsLevelZeroMinimal ξ)
    {π' : SmoothRep (GL (Fin 2) K)} (hπ' : π'.IsIrreducible)
    (hiso : π'.Iso (levelZeroPairRep hu h).contragredient) :
    (levelZeroPairRep hu h.inv).Iso π' := by
  have hreg := h.isRegular hu
  have hc : levelZeroCusp hu h.inv = FiniteGL2.cuspidalRep (residueChar ξ h.trivial_one)⁻¹ hreg.inv :=
    FiniteGL2.cuspidalRep_congr (residueChar_inv h.trivial_one h.inv.trivial_one) _ _
  obtain ⟨E⟩ := FiniteGL2.cuspidalRep_dual hreg
  have he : ∀ g w, E.toLinearEquiv (levelZeroCusp hu h.inv g w) =
      (levelZeroCusp hu h).dual g (E.toLinearEquiv w) := by
    intro g w
    rw [hc]
    exact Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap g w
  have hd := levelZeroRep_dual_apply (levelZeroCusp_scalar hu h) (levelZeroCusp_scalar hu h.inv)
    E.toLinearEquiv he
  have hind := (isIrreducible_isSupercuspidal_levelZeroPairRep hu h.inv).1
  exact cIndRep_iso_of_iso_contragredient isOpen_levelZeroJ isOpen_ker_levelZeroRep
    isOpen_ker_levelZeroRep hind E.toLinearEquiv hd hπ' hiso

/-- **The contragredient of a twist of the representation of a level zero character.** For a character $\theta$ of $GL_2(K)$ with open kernel, each irreducible representation isomorphic to the contragredient of the twist by $\theta$ of the representation of $\xi$ is isomorphic to the twist by $\theta^{-1}$ of the representation of $\xi^{-1}$. -/
theorem levelZeroPairRep_inv_twist_iso (hu : IsUnramifiedExt K L) (h : IsLevelZeroMinimal ξ)
    (θ : GL (Fin 2) K →* ℂˣ) (hθ : IsOpen (θ.ker : Set (GL (Fin 2) K)))
    (hθ' : IsOpen ((θ⁻¹).ker : Set (GL (Fin 2) K))) {π' : SmoothRep (GL (Fin 2) K)}
    (hπ' : π'.IsIrreducible) (hiso : π'.Iso ((levelZeroPairRep hu h).twist θ hθ).contragredient) :
    ((levelZeroPairRep hu h.inv).twist θ⁻¹ hθ').Iso π' := by
  have hreg := h.isRegular hu
  have hc : levelZeroCusp hu h.inv = FiniteGL2.cuspidalRep (residueChar ξ h.trivial_one)⁻¹ hreg.inv :=
    FiniteGL2.cuspidalRep_congr (residueChar_inv h.trivial_one h.inv.trivial_one) _ _
  obtain ⟨E⟩ := FiniteGL2.cuspidalRep_dual hreg
  have he : ∀ g w, E.toLinearEquiv (levelZeroCusp hu h.inv g w) =
      (levelZeroCusp hu h).dual g (E.toLinearEquiv w) := by
    intro g w
    rw [hc]
    exact Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap g w
  have hd := levelZeroRep_dual_apply (levelZeroCusp_scalar hu h) (levelZeroCusp_scalar hu h.inv)
    E.toLinearEquiv he
  have hind := (isIrreducible_isSupercuspidal_levelZeroPairRep hu h.inv).1
  exact cIndRep_twist_iso_of_iso_contragredient isOpen_levelZeroJ isOpen_ker_levelZeroRep
    isOpen_ker_levelZeroRep hind E.toLinearEquiv hd θ hθ hθ' hπ' hiso

/-- **Cuspidal representations are Galois invariant.** For each $k$-automorphism $\tau$ of $l$, the cuspidal representation of $\theta \circ \tau$ is the cuspidal representation of $\theta$. -/
theorem _root_.Langlands.FiniteGL2.cuspidalRep_comp_algEquiv {k l : Type*} [Field k] [Fintype k]
    [DecidableEq k] [Field l] [Fintype l] [DecidableEq l] [Algebra k l]
    [Fact (Module.finrank k l = 2)] {θ : lˣ →* ℂˣ} (τ : l ≃ₐ[k] l)
    (hθ : FiniteGL2.IsRegular k θ) (hθ' : FiniteGL2.IsRegular k (θ.comp (Units.map (τ : l →* l)))) :
    FiniteGL2.cuspidalRep (θ.comp (Units.map (τ : l →* l))) hθ' = FiniteGL2.cuspidalRep θ hθ := by
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k l).2 τ
  have hn2 : n.1 < 2 := (Fact.out : Module.finrank k l = 2) ▸ n.2
  dsimp only at hn
  subst hn
  rcases (by omega : n.1 = 0 ∨ n.1 = 1) with h0 | h1
  · refine FiniteGL2.cuspidalRep_congr (MonoidHom.ext fun x => ?_) _ _
    rw [MonoidHom.comp_apply, h0, pow_zero]
    exact congrArg θ (Units.ext rfl)
  · rw [← FiniteGL2.cuspidalRep_comp_frob hθ
      (show FiniteGL2.IsRegular k (θ.comp (FiniteGL2.frobUnits k l)) by
        convert hθ' using 2
        rw [h1, pow_one]
        rfl)]
    refine FiniteGL2.cuspidalRep_congr ?_ _ _
    rw [h1, pow_one]
    rfl

variable (τ : L ≃ₐ[K] L)

omit [Fintype 𝓀[K]] [DecidableEq 𝓀[K]] [Fintype 𝓀[L]] [DecidableEq 𝓀[L]]
  [Fact (Module.finrank 𝓀[K] 𝓀[L] = 2)] in
/-- The reduction of $\xi \circ \tau$ is the reduction of $\xi$ composed with the reduction of $\tau$. -/
theorem residueChar_comp_unitsMap (h1 : unitFilt L 1 ≤ ξ.ker)
    (h1' : unitFilt L 1 ≤ (ξ.comp (unitsMap τ)).ker) :
    residueChar (ξ.comp (unitsMap τ)) h1' =
      (residueChar ξ h1).comp (Units.map (residueAlgEquiv τ : 𝓀[L] →* 𝓀[L])) := by
  refine MonoidHom.ext fun y => ?_
  obtain ⟨u, rfl⟩ := residueUnits_surjective y
  have hu : unitsMap τ (u : Lˣ) ∈ unitFilt L 0 := (unitsMap_mem_unitFilt_iff τ _ 0).2 u.2
  rw [residueChar_residueUnits, MonoidHom.comp_apply, MonoidHom.comp_apply,
    show Units.map (residueAlgEquiv τ : 𝓀[L] →* 𝓀[L]) (residueUnits u) =
      residueUnits ⟨_, hu⟩ from Units.ext rfl, residueChar_residueUnits]

omit [Fintype 𝓀[K]] [DecidableEq 𝓀[K]] [Fintype 𝓀[L]] [DecidableEq 𝓀[L]]
  [Fact (Module.finrank 𝓀[K] 𝓀[L] = 2)] in
/-- The composite of a minimal character of level zero with a $K$-automorphism of $L$ is minimal of level zero. -/
theorem IsLevelZeroMinimal.comp_unitsMap (h : IsLevelZeroMinimal ξ) :
    IsLevelZeroMinimal (ξ.comp (unitsMap τ)) where
  trivial_one x hx := h.trivial_one ((unitsMap_mem_unitFilt_iff τ x 1).2 hx)
  not_factor := by
    rintro ⟨ψ, hψ⟩
    refine h.not_factor ⟨ψ, fun u hu0 => ?_⟩
    have hu' : unitsMap τ.symm u ∈ unitFilt L 0 := (unitsMap_mem_unitFilt_iff τ.symm u 0).2 hu0
    have := hψ _ hu'
    rw [MonoidHom.comp_apply, ← MonoidHom.comp_apply (normUnits K L), normUnits_comp_unitsMap] at this
    rw [← this]
    exact congrArg ξ (Units.ext (τ.apply_symm_apply _).symm)

omit [Fintype 𝓀[K]] [DecidableEq 𝓀[K]] [Fintype 𝓀[L]] [DecidableEq 𝓀[L]]
  [Fact (Module.finrank 𝓀[K] 𝓀[L] = 2)] in
/-- The inflation is determined by the representation and the central character. -/
theorem levelZeroRep_congr {W : Type u} [AddCommGroup W] [Module ℂ W]
    {σ σ' : Representation ℂ (GL (Fin 2) 𝓀[K]) W} {ω ω' : Kˣ →* ℂˣ} (hσ : σ = σ') (hω : ω = ω')
    (h : ∀ (z : Kˣ) (hz : scalarGL K 2 z ∈ maxCompact K),
      σ (redGL K ⟨scalarGL K 2 z, hz⟩) = (ω z : ℂ) • 1)
    (h' : ∀ (z : Kˣ) (hz : scalarGL K 2 z ∈ maxCompact K),
      σ' (redGL K ⟨scalarGL K 2 z, hz⟩) = (ω' z : ℂ) • 1) :
    levelZeroRep σ ω h = levelZeroRep σ' ω' h' := by
  subst hσ hω
  rfl

/-- **Galois invariance** (Bushnell and Henniart, The local Langlands conjecture for GL(2), 19.1). For each $K$-automorphism $\tau$ of $L$, the representation of $\xi \circ \tau$ is the representation of $\xi$. -/
theorem levelZeroPairRep_comp_unitsMap (hu : IsUnramifiedExt K L) (h : IsLevelZeroMinimal ξ) :
    levelZeroPairRep hu (h.comp_unitsMap τ) = levelZeroPairRep hu h := by
  have he := residueChar_comp_unitsMap τ h.trivial_one (h.comp_unitsMap τ).trivial_one
  have hreg : FiniteGL2.IsRegular 𝓀[K]
      ((residueChar ξ h.trivial_one).comp (Units.map (residueAlgEquiv τ : 𝓀[L] →* 𝓀[L]))) :=
    he ▸ (h.comp_unitsMap τ).isRegular hu
  have hc : levelZeroCusp hu (h.comp_unitsMap τ) = levelZeroCusp hu h := by
    rw [levelZeroCusp, levelZeroCusp, ← FiniteGL2.cuspidalRep_comp_algEquiv (residueAlgEquiv τ)
      (h.isRegular hu) hreg]
    exact FiniteGL2.cuspidalRep_congr (residueChar_comp_unitsMap τ _ _) _ _
  have hω : (ξ.comp (unitsMap τ)).comp (Units.map (algebraMap K L).toMonoidHom) =
      ξ.comp (Units.map (algebraMap K L).toMonoidHom) :=
    MonoidHom.ext fun z => congrArg ξ (Units.ext (τ.commutes (z : K)))
  unfold levelZeroPairRep
  rw [levelZeroRep_congr hc hω _ (levelZeroCusp_scalar hu h)]

end Pair

end Langlands.LocalGL2
