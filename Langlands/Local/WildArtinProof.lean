/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.TameInertiaProof
import Langlands.Local.TameGalois
import Langlands.Local.ChainOrders


/-!
# The Artin map on the principal units

This file proves `Langlands.LocalGL2.WildArtinUnits`: for a quadratic separable extension $L$ of
$K$ and a local Artin map $\mathrm{art}_L$, the principal units $U^1_L$ are the image of
$W_L \cap P_K$ under $\mathrm{art}_L^{-1}$.

* If $h \in W_L \cap P_K$, then the preimage of $U^1_L$ is an open subgroup, so it contains
  $W_E \cap I_K$ for a finite normal extension $E$, and $h^{p^k}$ lies in it by
  `Langlands.LocalGL2.wildInertiaProP_holds`. Then $\mathrm{art}^{-1}(h)^{p^k} \in U^1_L$,
  which forces $\mathrm{art}^{-1}(h) \in U^1_L$ since the residue field has characteristic $p$.
* Conversely, let $c \in W_L$ be the image of a geometric Frobenius of $L$, so that $c^{-1}$ acts
  on residues as $x \mapsto x^N$ with $N = q^f$. For $i \in W_L \cap I_K$ the element
  $c^{-1} i c \, i^{-N}$ is killed by every tame character, so it lies in $P_K$, and its image
  is $\mathrm{art}^{-1}(i)^{1 - N}$. Each unit of $\mathcal{O}_L$ is $\mathrm{art}^{-1}(i)$ for
  some $i \in W_L \cap I_K$, and each $u \in U^1_L$ is $v^{N - 1}$ for some $v \in U^1_L$ by
  Hensel's lemma, since $p \nmid N - 1$.
-/

universe u

namespace Langlands.LocalGL2

open Langlands.WeilGroup Langlands.LocalField ValuativeRel IsLocalRing
open Langlands.WeilGroup.FiniteExt Langlands.LocalGL1

attribute [-instance]
  RamificationTheory.Field.absoluteGaloisGroup.absoluteGaloisGroupMulSemiringActionAlgebraicClosure

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

section Units

variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]

/-- A unit is a principal unit exactly when it is an integer with residue $1$. -/
theorem wau_mem_unitFilt_iff (x : Eˣ) :
    x ∈ unitFilt E 1 ↔ ∃ a : 𝒪[E], (a : E) = x ∧ residue 𝒪[E] a = 1 := by
  constructor
  · intro hx
    have h1 := (mem_unitFilt.1 hx).2
    have h0 : (x : E) - 1 ∈ (𝒪[E] : Set E) := by
      rw [← ordBall_zero_eq_integer]
      exact ordBall_anti (by norm_num) h1
    set b : 𝒪[E] := ⟨_, h0⟩
    refine ⟨b + 1, by simp [b], ?_⟩
    have hb : b ∈ 𝓂[E] := (mem_ordBall_one_iff b).1 h1
    rw [map_add, (residue_eq_zero_iff b).2 hb, map_one, zero_add]
  · rintro ⟨a, ha, h1⟩
    have hm : a - 1 ∈ 𝓂[E] := by
      rw [← residue_eq_zero_iff, map_sub, h1, map_one, sub_self]
    have h2 := (mem_ordBall_one_iff (a - 1)).2 hm
    have h3 : (x : E) - 1 ∈ ordBall E 1 := by
      rw [← ha]
      exact_mod_cast h2
    exact ⟨(sub_one_mem_ordBall_one h3).2, h3⟩

/-- **Hensel.** A principal unit has an $M$-th root among the principal units when $M$ is a unit. -/
theorem wau_exists_root {M : ℕ} (hM : IsUnit (M : 𝒪[E])) (a : 𝒪[E]) (ha : residue 𝒪[E] a = 1) :
    ∃ b : 𝒪[E], b ^ M = a ∧ residue 𝒪[E] b = 1 := by
  have hM0 : M ≠ 0 := by
    rintro rfl
    exact not_isUnit_zero (by exact_mod_cast hM)
  have hmon : (Polynomial.X ^ M - Polynomial.C a).Monic := Polynomial.monic_X_pow_sub_C a hM0
  obtain ⟨b, hb, hb1⟩ := HenselianRing.is_henselian (I := 𝓂[E]) _ hmon 1 (by
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_pow,
      ← residue_eq_zero_iff, map_sub, ha, map_one, sub_self]) (by
    rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_X_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      mul_one]
    exact hM.map _)
  refine ⟨b, ?_, ?_⟩
  · have := hb
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at this
    exact this
  · rw [← sub_eq_zero, ← map_one (residue 𝒪[E]), ← map_sub, residue_eq_zero_iff]
    exact hb1

/-- If $a^{p^k}$ is a principal unit, then so is $a$. -/
theorem wau_of_pow_mem (a : Eˣ) (k : ℕ) (h : a ^ ringChar 𝓀[K] ^ k ∈ unitFilt E 1) :
    a ∈ unitFilt E 1 := by
  have hp : (ringChar 𝓀[K]).Prime := ringChar_residue_prime (K := K)
  have ho : ord E (a : E) = 0 := by
    have h0 := (mem_unitFilt.1 h).1
    rw [Units.val_pow_eq_pow_val, ← zpow_natCast, ord_zpow] at h0
    have hpk : ((ringChar 𝓀[K] ^ k : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero _ hp.ne_zero
    exact (mul_eq_zero.1 h0).resolve_left hpk
  have haO : (a : E) ∈ (𝒪[E] : Set E) := by
    rw [← ordBall_zero_eq_integer]
    exact mem_ordBall_of_le a.ne_zero (by rw [ho])
  set α : 𝒪[E] := ⟨_, haO⟩
  obtain ⟨β, hβ, hβ1⟩ := (wau_mem_unitFilt_iff E _).1 h
  have hβα : β = α ^ ringChar 𝓀[K] ^ k := Subtype.ext (by rw [hβ]; simp [α])
  refine (wau_mem_unitFilt_iff E a).2 ⟨α, rfl, ?_⟩
  have : Fact (ringChar 𝓀[K]).Prime := ⟨hp⟩
  have : CharP 𝓀[E] (ringChar 𝓀[K]) := tic_charP E
  rw [hβα, map_pow] at hβ1
  have h2 : (residue 𝒪[E] α - 1) ^ ringChar 𝓀[K] ^ k = 0 := by
    rw [sub_pow_char_pow, hβ1, one_pow, sub_self]
  exact sub_eq_zero.1 ((pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero)).1 h2)

end Units

section Galois

/-- The action of an element of $W_K$ on the residue field of a finite normal extension. -/
theorem wau_residue_restrict (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    [Normal K E] {w : WeilGroup K} {n : ℕ} (hw : toResidue K w = LocalField.frobenius K ^ n)
    (y : 𝒪[E]) : residue 𝒪[E] (ticInt E (restrict K E w) y) =
      residue 𝒪[E] y ^ (Fintype.card (residueField K) ^ n) := by
  rw [← map_pow, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, tic_mem_maximalIdeal_iff,
    map_sub, map_pow, ticToInt_ticInt_restrict, ← Ideal.Quotient.eq, ← residueAut_mk]
  have h : residueAut K (toGalois K w) = toResidue K w := rfl
  rw [h, hw, map_pow]
  simp only [LocalField.frobenius, AlgEquiv.coe_pow,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

/-- The tame character transforms under conjugation by the $q^n$-th power. -/
theorem wau_ticChar_conj (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    [Normal K E] {c : WeilGroup K} {n : ℕ} (hc : toResidue K c⁻¹ = LocalField.frobenius K ^ n)
    (i : inertia K) (hci : c⁻¹ * i * c ∈ inertia K) :
    ticChar E ⟨c⁻¹ * i * c, hci⟩ = ticChar E i ^ (Fintype.card (residueField K) ^ n) := by
  ext
  rw [ticChar_val, Units.val_pow_eq_pow_val, ticChar_val]
  have hr : restrict K E (c⁻¹ * i * c) =
      restrict K E c⁻¹ * restrict K E (i : WeilGroup K) * (restrict K E c⁻¹)⁻¹ := by
    simp only [map_mul, map_inv, inv_inv]
  have h1 : (1 : 𝓀[E]) = residue 𝒪[E] (ticUnit E (restrict K E c⁻¹)) *
      residue 𝒪[E] (ticUnit E (restrict K E c⁻¹)⁻¹) ^ (Fintype.card (residueField K) ^ n) := by
    rw [← wau_residue_restrict E hc, ← map_mul, ← ticUnit_mul, mul_inv_cancel, ticUnit_one,
      map_one]
  rw [hr, ticUnit_mul, ticUnit_mul, map_mul, map_mul, ticInt_mul, wau_residue_restrict E hc,
    wau_residue_restrict E hc, residue_ticInt_restrict E i.2, mul_right_comm, ← h1, one_mul]

/-- An element of $I_K$ on which each tame character is trivial is in $P_K$. -/
theorem wau_mem_wildInertia {σ : WeilGroup K} (hσ : σ ∈ inertia K)
    (h : ∀ (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Normal K E],
      ticChar E ⟨σ, hσ⟩ = 1) : σ ∈ wildInertia K := by
  apply Subgroup.subset_normalClosure
  refine ⟨hσ, fun x => ?_⟩
  obtain ⟨E', _, _, -, hs⟩ := tic_exists_normal ⊥ {(x : AlgebraicClosure K)}
  exact tic_near_integers E' σ (ticNear_of_ticChar E' ⟨σ, hσ⟩ (h E')) x
    (hs _ (Finset.mem_singleton_self _))

end Galois

variable (K) in
/-- **The Artin map on the principal units** (`Langlands.LocalGL2.WildArtinUnits`). -/
theorem wildArtinUnits_holds : WildArtinUnits K := by
  intro L _ _ art hart x
  have hI : (inertia K).Normal := MonoidHom.normal_ker _
  constructor
  · intro hx
    obtain ⟨a, ha, ha1⟩ := (wau_mem_unitFilt_iff L x).1 hx
    obtain ⟨ΦL, hΦL⟩ := exists_isGeometricFrobenius L
    set f := residueFinrank K L
    have hf : 0 < f := residueFinrank_pos K L
    set c : restrictSubgroup K L := weilEquiv K L ΦL
    have hc : toResidue K ((c : WeilGroup K)⁻¹) = LocalField.frobenius K ^ f := by
      change toResidue K (weilHom K L ΦL)⁻¹ = _
      rw [toResidue_eq_zpow_degree, map_inv, degree_weilHom,
        (degree_eq_one_iff L ΦL).2 hΦL]
      simp [f]
    set p := ringChar 𝓀[K]
    have hp : p.Prime := ringChar_residue_prime (K := K)
    obtain ⟨M, hMq⟩ : ∃ M, Fintype.card (residueField K) ^ f = M + 1 :=
      Nat.exists_eq_succ_of_ne_zero (pow_ne_zero _ Fintype.card_ne_zero)
    have hpq : p ∣ Fintype.card (residueField K) ^ f := by
      have := FiniteField.cast_card_eq_zero (residueField K)
      exact dvd_pow ((CharP.cast_eq_zero_iff (residueField K) p _).1 this) hf.ne'
    have hM : IsUnit (M : 𝒪[L]) := by
      apply tic_isUnit_natCast L
      intro hpM
      rw [hMq] at hpq
      exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right hpM).1 hpq))
    obtain ⟨b, hb, hb1⟩ := wau_exists_root L hM a ha1
    have hM0 : M ≠ 0 := by
      rintro rfl
      exact not_isUnit_zero (by exact_mod_cast hM)
    have hb0 : (b : L) ≠ 0 := by
      intro h0
      apply x.ne_zero
      rw [← ha, ← hb]
      simp [h0, hM0]
    set y : Lˣ := Units.mk0 (b : L) hb0
    have hy : y ∈ unitFilt L 1 := (wau_mem_unitFilt_iff L y).2 ⟨b, rfl, hb1⟩
    have hxy : x = y ^ M := Units.ext (by simp [y, ← ha, ← hb])
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (art y⁻¹)
    have hwI : w ∈ inertia L := by
      have hd := degreeAb_art hart y⁻¹
      rw [← hw, degreeAb_mk, (mem_unitFilt.1 ((unitFilt L 1).inv_mem hy)).1, ofAdd_zero] at hd
      exact (ker_degree L).le hd
    set i : restrictSubgroup K L := weilEquiv K L w
    have hiI : (i : WeilGroup K) ∈ inertia K := (weilHom_mem_inertia_iff K L w).2 hwI
    have hφi : art.symm (toAbSub K L i) = y⁻¹ := by
      rw [toAbSub_weilEquiv, hw, ContinuousMulEquiv.symm_apply_apply]
    refine ⟨c⁻¹ * i * c * (i ^ (M + 1))⁻¹, ?_, ?_⟩
    · have hconj : (c : WeilGroup K)⁻¹ * i * c ∈ inertia K := by
        simpa using hI.conj_mem _ hiI (c : WeilGroup K)⁻¹
      have hσI : ((c⁻¹ * i * c * (i ^ (M + 1))⁻¹ : restrictSubgroup K L) : WeilGroup K) ∈
          inertia K := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow]
        exact (inertia K).mul_mem hconj ((inertia K).inv_mem ((inertia K).pow_mem hiI _))
      apply wau_mem_wildInertia hσI
      intro E _ _
      have : (⟨_, hσI⟩ : inertia K) = ⟨_, hconj⟩ * (⟨_, hiI⟩ ^ (M + 1))⁻¹ :=
        Subtype.ext (by simp)
      have h2 : ticChar E ⟨(c : WeilGroup K)⁻¹ * i * c, hconj⟩ =
          ticChar E ⟨_, hiI⟩ ^ (Fintype.card (residueField K) ^ f) :=
        wau_ticChar_conj E hc ⟨_, hiI⟩ hconj
      rw [this, map_mul, map_inv, map_pow, h2, hMq, mul_inv_cancel]
    · simp only [map_mul, map_inv, map_pow, hφi]
      rw [mul_comm (art.symm (toAbSub K L c))⁻¹ y⁻¹, inv_mul_cancel_right, inv_pow, inv_inv, pow_succ', inv_mul_cancel_left, hxy]
  · rintro ⟨h, hh, rfl⟩
    let φ : restrictSubgroup K L →* Lˣ := art.symm.toMulEquiv.toMonoidHom.comp (toAbSub K L)
    have hφc : Continuous φ := art.symm.continuous.comp continuous_toAbSub
    let V := (unitFilt L 1).comap φ
    have hV : IsOpen (V : Set (restrictSubgroup K L)) := (isOpen_unitFilt 1).preimage hφc
    let U := V.map (restrictSubgroup K L).subtype
    have hU : IsOpen (U : Set (WeilGroup K)) := by
      rw [Subgroup.coe_map]
      exact (isOpen_restrictSubgroup K L).isOpenMap_subtype_val _ hV
    obtain ⟨E, _, hEU⟩ := tic_exists_finite_sub U hU
    obtain ⟨E', _, _, hEE, -⟩ := tic_exists_normal E ∅
    obtain ⟨k, hk⟩ := wildInertiaProP_holds (K := K) _ (tic_isOpen_inter E') inferInstance h hh
    have hkU : (h : WeilGroup K) ^ ringChar 𝓀[K] ^ k ∈ U :=
      hEU _ (tic_restrictSubgroup_anti hEE hk.1) hk.2
    obtain ⟨v, hv, hvh⟩ := Subgroup.mem_map.1 hkU
    have hv' : v = h ^ ringChar 𝓀[K] ^ k := Subtype.ext (by simpa using hvh)
    rw [hv', Subgroup.mem_comap, map_pow] at hv
    exact wau_of_pow_mem L (φ h) k hv

end Langlands.LocalGL2
