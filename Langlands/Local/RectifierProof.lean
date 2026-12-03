/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.GL2Reduction
import Langlands.Local.ChainOrders
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RingTheory.Henselian

/-!
# The rectifier for odd residue characteristic

This file proves `Langlands.LocalGL2.Rectifier` (Bushnell and Henniart, 34.4): if
$2 \ne 0$ in the residue field of $K$, there is a family of characters $\Delta$ of the
admissible pairs $(L/K, \xi)$ such that $\Delta|_{K^\times} = \kappa_{L/K}$, the map
$(L/K, \xi) \mapsto (L/K, \Delta \xi)$ is a bijection on isomorphism classes, and it commutes
with twists and inverses.

The proof gives the rectifier on the pairs whose field is tame over $K$, for each $p$ (`Langlands.LocalGL2.rectifierTame_holds`). If $p = 2$, these are the unramified pairs. The rectifier for $p \ne 2$ follows, since then each pair is tame.

* If $L/K$ is unramified, $\Delta(x) = i^{\mathrm{ord}_K N_{L/K}(x)}$. Its square is trivial and
  its restriction to $K^\times$ is $\kappa_{L/K}$, whose kernel is the norm group.
* If $L/K$ is not unramified and $p \ne 2$, fix a character $R_L$ of $L^\times$ trivial on $U^1_L$ with
  $R_L|_{K^\times} = \kappa_{L/K}$ (`Langlands.LocalGL2.rect_exists_ram`); then $R_L \circ
  \sigma = R_L^{-1}$. For $\xi$ admissible the character $\theta_\xi = \xi / \xi \circ \sigma$
  of $U^1_L$ is not quadratic (`Langlands.LocalGL2.rectTheta_ne_inv`), by Hensel's lemma for
  square roots in $U^1_L$. We put $\Delta_\xi = R_L$ or $R_L^{-1}$ according to the comparison
  of $\theta_\xi$ and $\theta_\xi^{-1}$ in a fixed well-order. Since
  $\theta_{\xi \circ \sigma} = \theta_\xi^{-1}$, $\theta_{\xi^{-1}} = \theta_\xi^{-1}$, and
  $\theta$ only depends on $\xi$ modulo characters trivial on $U^1_L$ or factoring through
  the norm, $\Delta$ has the required compatibilities.

The quadratic character $\kappa_{L/K}$ does not depend on the local Artin map, since it takes
values $\pm 1$ and its kernel is the norm group (`Langlands.LocalGL2.rect_quadChar_eq`).
-/

universe u v

namespace Langlands.LocalGL2

open Langlands.WeilGroup Langlands.WeilGroup.FiniteExt Langlands.LocalField ValuativeRel IsLocalRing
  Langlands.LocalGL1

section Sqrt

variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

/-- The ring $\mathcal{O}_E$ is $\mathfrak{p}_E$-adically complete, for the uniform structure of the additive group of $E$. -/
theorem rect_isAdicComplete : IsAdicComplete 𝓂[E] 𝒪[E] := by
  let := IsTopologicalAddGroup.rightUniformSpace E
  have := isUniformAddGroup_of_addCommGroup (G := E)
  infer_instance

theorem rect_mem_unitFilt_iff (x : Eˣ) :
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

/-- **Square roots in $U^1_E$.** If $2$ is a unit in $\mathcal{O}_E$, each element of $U^1_E$ is the square of an element of $U^1_E$, by Hensel's lemma for $X^2 - u$. -/
theorem rect_exists_sq (h2 : IsUnit (2 : 𝒪[E])) {u : Eˣ} (hu : u ∈ unitFilt E 1) :
    ∃ v : Eˣ, v ∈ unitFilt E 1 ∧ v ^ 2 = u := by
  obtain ⟨a, ha, ha1⟩ := (rect_mem_unitFilt_iff u).1 hu
  have hmon : (Polynomial.X ^ 2 - Polynomial.C a).Monic := Polynomial.monic_X_pow_sub_C a two_ne_zero
  have := rect_isAdicComplete (E := E)
  obtain ⟨b, hb, hb1⟩ := HenselianRing.is_henselian (I := 𝓂[E]) _ hmon 1 (by
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_pow,
      ← residue_eq_zero_iff, map_sub, ha1, map_one, sub_self]) (by
    rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_X_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      mul_one]
    simpa using h2.map (Ideal.Quotient.mk 𝓂[E]))
  have hb2 : b ^ 2 = a := by
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hb
    exact hb
  have hbr : residue 𝒪[E] b = 1 := by
    rw [← sub_eq_zero, ← map_one (residue 𝒪[E]), ← map_sub, residue_eq_zero_iff]
    exact hb1
  have hb0 : (b : E) ≠ 0 := by
    intro h0
    have : (a : E) = 0 := by rw [← hb2]; simp [h0]
    rw [ha] at this
    exact u.ne_zero this
  refine ⟨Units.mk0 _ hb0, (rect_mem_unitFilt_iff _).2 ⟨b, rfl, hbr⟩, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← ha, ← hb2]
  simp

/-- If $2$ is a unit in $\mathcal{O}_E$, then $-1 \notin U^1_E$. -/
theorem rect_neg_one_notMem (h2 : IsUnit (2 : 𝒪[E])) : (-1 : Eˣ) ∉ unitFilt E 1 := by
  intro h
  obtain ⟨a, ha, ha1⟩ := (rect_mem_unitFilt_iff _).1 h
  have ha' : a = -1 := Subtype.ext (by rw [ha]; simp)
  rw [ha', map_neg, map_one] at ha1
  have : residue 𝒪[E] 2 = 0 := by
    have h2' : (2 : 𝓀[E]) = 1 - (-1) := by ring
    rw [map_ofNat, h2', ha1, sub_self]
  exact (h2.map (residue 𝒪[E])).ne_zero this

/-- If $2$ is a unit in $\mathcal{O}_E$, then $U^1_E$ has no element of order $2$. -/
theorem rect_eq_one_of_sq (h2 : IsUnit (2 : 𝒪[E])) {v : Eˣ} (hv : v ∈ unitFilt E 1)
    (h : v ^ 2 = 1) : v = 1 := by
  have h' : ((v : E) - 1) * ((v : E) + 1) = 0 := by
    have := congrArg (fun z : Eˣ => (z : E)) h
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at this
    linear_combination this
  rcases mul_eq_zero.1 h' with h0 | h0
  · exact Units.ext (sub_eq_zero.1 h0)
  · have : v = -1 := Units.ext (by rw [Units.val_neg, Units.val_one]; linear_combination h0)
    exact absurd (this ▸ hv) (rect_neg_one_notMem h2)

end Sqrt

section Quad

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [Valuation.HasExtension (valuation F) (valuation E)]

variable (F) in
theorem rect_isUnit_two_base (h2 : (2 : 𝓀[F]) ≠ 0) : IsUnit (2 : 𝒪[F]) := by
  by_contra h
  apply h2
  rw [← map_ofNat (residue 𝒪[F]) 2, residue_eq_zero_iff]
  exact (mem_maximalIdeal _).2 h

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
theorem rect_isUnit_two (h2 : (2 : 𝓀[F]) ≠ 0) : IsUnit (2 : 𝒪[E]) := by
  by_contra h
  have hE : ((2 : 𝒪[E]) : E) ∈ ordBall E 1 := (mem_ordBall_one_iff _).2 ((mem_maximalIdeal _).2 h)
  have h20 : (2 : F) ≠ 0 := two_ne_zero_of_residue h2
  have h20' : algebraMap F E 2 ≠ 0 := (map_ne_zero _).2 h20
  have hcE : ((2 : 𝒪[E]) : E) = 2 := by change 𝒪[E].subtype 2 = 2; rw [map_ofNat]
  have hcF : ((2 : 𝒪[F]) : F) = 2 := by change 𝒪[F].subtype 2 = 2; rw [map_ofNat]
  have hE' : 1 ≤ ord E (algebraMap F E 2) := by
    rw [map_ofNat] at h20' ⊢
    rw [hcE] at hE
    exact (mem_ordBall_of_ne_zero h20').1 hE
  rw [ord_algebraMap] at hE'
  have he := ord_algebraMap_unif_pos (F := F) (E := E)
  have hF : 1 ≤ ord F (2 : F) := by
    by_contra hc
    push Not at hc
    nlinarith
  have hF' : ((2 : 𝒪[F]) : F) ∈ ordBall F 1 := by
    rw [hcF]
    exact (mem_ordBall_of_ne_zero h20).2 hF
  have hm := (mem_ordBall_one_iff _).1 hF'
  apply h2
  rw [← map_ofNat (residue 𝒪[F]) 2, residue_eq_zero_iff]
  exact hm

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
/-- An element of $F^\times$ that lies in $U^1_E$ lies in $U^1_F$. -/
theorem rect_mem_unitFilt_of_map {a : Fˣ}
    (h : Units.map (algebraMap F E).toMonoidHom a ∈ unitFilt E 1) : a ∈ unitFilt F 1 := by
  obtain ⟨h0, h1⟩ := h
  have he := ord_algebraMap_unif_pos (F := F) (E := E)
  change ord E (algebraMap F E (a : F)) = 0 at h0
  change algebraMap F E (a : F) - 1 ∈ ordBall E 1 at h1
  rw [ord_algebraMap] at h0
  refine ⟨by rcases mul_eq_zero.1 h0 with h | h <;> [omega; exact h], ?_⟩
  by_cases ha : (a : F) - 1 = 0
  · rw [ha]
    exact zero_mem_ordBall _
  · have ha' : algebraMap F E ((a : F) - 1) ≠ 0 := (map_ne_zero _).2 ha
    rw [← map_one (algebraMap F E), ← map_sub] at h1
    have h2 := (mem_ordBall_of_ne_zero ha').1 h1
    rw [ord_algebraMap] at h2
    have h3 : (1 : ℤ) ≤ ord F ((a : F) - 1) := by
      by_contra hc
      push Not at hc
      nlinarith
    exact (mem_ordBall_of_ne_zero ha).2 (by exact_mod_cast h3)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [(valuation F).HasExtension (valuation E)]
    in
/-- The norm as an element of $E^\times$: $N_{E/F}(y) = y \sigma(y)$. -/
theorem rect_map_normUnits (y : Eˣ) :
    Units.map (algebraMap F E).toMonoidHom (normUnits F E y) = y * galConjUnits F E y :=
  Units.ext (algebraMap_norm_eq_mul (y : E))

/-- The conjugation preserves $U^1_E$. -/
theorem rect_galConj_mem {u : Eˣ} (hu : u ∈ unitFilt E 1) : galConjUnits F E u ∈ unitFilt E 1 :=
  (unitsMap_mem_unitFilt_iff (galConj F E) u 1).2 hu

/-- **Characters of $U^1_E$ invariant under $\sigma$** ($p \ne 2$). If $\xi(\sigma u) = \xi(u)$ for $u \in U^1_E$, then $\xi$ on $U^1_E$ factors through $N_{E/F}$. For $u \in U^1_E$ with $N(u) = 1$ write $u = v^2$ with $v \in U^1_E$; then $N(v) \in U^1_F$ has square $1$, so $N(v) = 1$ and $\xi(u) = \xi(v) \xi(\sigma v) = \xi(N v) = 1$. -/
theorem rect_factor_of_galConj (h2 : (2 : 𝓀[F]) ≠ 0) (ξ : Eˣ →* ℂˣ)
    (h : ∀ u ∈ unitFilt E 1, ξ (galConjUnits F E u) = ξ u) :
    ∃ φ : Fˣ →* ℂˣ, ∀ u ∈ unitFilt E 1, ξ u = φ (normUnits F E u) := by
  set f : unitFilt E 1 →* ℂˣ := ξ.comp (unitFilt E 1).subtype
  set g : unitFilt E 1 →* Fˣ := (normUnits F E).comp (unitFilt E 1).subtype
  have hker : g.ker ≤ f.ker := by
    rintro ⟨u, hu⟩ hgu
    change normUnits F E u = 1 at hgu
    obtain ⟨v, hv, rfl⟩ := rect_exists_sq (rect_isUnit_two (E := E) h2) hu
    have hN : normUnits F E v = 1 := by
      refine rect_eq_one_of_sq (rect_isUnit_two_base F h2) (rect_mem_unitFilt_of_map (E := E) ?_) ?_
      · rw [rect_map_normUnits]
        exact (unitFilt E 1).mul_mem hv (rect_galConj_mem hv)
      · rw [← map_pow, hgu]
    change ξ (v ^ 2) = 1
    have h1 := congrArg ξ (rect_map_normUnits (F := F) v)
    rw [hN, map_one, map_one, map_mul, h v hv] at h1
    rw [map_pow, sq, ← h1]
  let f' : g.range →* ℂˣ :=
    (QuotientGroup.lift _ f hker).comp (QuotientGroup.quotientKerEquivRange g).symm.toMonoidHom
  obtain ⟨φ, hφ⟩ := exists_extend_char _ f'
  refine ⟨φ, fun u hu => ?_⟩
  have := hφ ⟨g ⟨u, hu⟩, ⟨u, hu⟩, rfl⟩
  change φ (normUnits F E u) = _ at this
  rw [this]
  simp only [f', MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom]
  have he : (QuotientGroup.quotientKerEquivRange g).symm ⟨g ⟨u, hu⟩, ⟨u, hu⟩, rfl⟩ =
      ((⟨u, hu⟩ : unitFilt E 1) : unitFilt E 1 ⧸ g.ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [he, QuotientGroup.lift_mk]
  rfl

variable (F) in
/-- The character $\theta_\xi = \xi / (\xi \circ \sigma)$ of $U^1_E$. -/
noncomputable def rectTheta (ξ : Eˣ →* ℂˣ) : unitFilt E 1 →* ℂˣ :=
  (ξ / ξ.comp (galConjUnits F E)).comp (unitFilt E 1).subtype

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [(valuation F).HasExtension (valuation E)] in
theorem rectTheta_apply (ξ : Eˣ →* ℂˣ) (u : unitFilt E 1) :
    rectTheta F ξ u = ξ u / ξ (galConjUnits F E u) := rfl

/-- **The character $\theta_\xi$ is not quadratic** ($p \ne 2$, $E/F$ ramified). If $(E/F, \xi)$ is admissible and $E/F$ is not unramified, then $\theta_\xi \ne \theta_\xi^{-1}$. -/
theorem rectTheta_ne_inv (h2 : (2 : 𝓀[F]) ≠ 0) {ξ : Eˣ →* ℂˣ} (hξ : IsAdmissible F E ξ)
    (hr : ¬ IsUnramifiedExt F E) : rectTheta F ξ ≠ (rectTheta F ξ)⁻¹ := by
  intro heq
  apply hr
  refine hξ.unramified_of_factor (rect_factor_of_galConj h2 ξ fun u hu => ?_)
  obtain ⟨v, hv, rfl⟩ := rect_exists_sq (rect_isUnit_two (E := E) h2) hu
  have h1 := DFunLike.congr_fun heq ⟨v, hv⟩
  rw [MonoidHom.inv_apply] at h1
  have h3 : rectTheta F ξ ⟨v ^ 2, hu⟩ = 1 := by
    have : (⟨v ^ 2, hu⟩ : unitFilt E 1) = ⟨v, hv⟩ ^ 2 := rfl
    rw [this, map_pow, sq]
    nth_rw 2 [h1]
    exact mul_inv_cancel _
  rw [rectTheta_apply, div_eq_one] at h3
  exact h3.symm

section Kappa

/-! ### The quadratic character

In this section $\kappa$ is a character of $F^\times$ with values $\pm 1$ that is trivial on the norms. In the unramified case its kernel is also assumed to be the norm group. -/

variable (κ : Fˣ →* ℂˣ)

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
/-- **The ramified rectifier** ($p \ne 2$). If $\kappa$ has values $\pm 1$, there is a character $R$ of $E^\times$ with $R|_{F^\times} = \kappa$ and $R$ trivial on $U^1_E$. The character $\kappa$ is trivial on $U^1_F$, since each element of $U^1_F$ is a square; so $\kappa$ induces a character of the image of $F^\times$ in $E^\times / U^1_E$, which extends to $E^\times / U^1_E$. -/
theorem rect_exists_ram (h2 : (2 : 𝓀[F]) ≠ 0) (hκ2 : ∀ a, κ a = 1 ∨ κ a = -1) :
    ∃ R : Eˣ →* ℂˣ, R.comp (Units.map (algebraMap F E).toMonoidHom) = κ ∧
      unitFilt E 1 ≤ R.ker := by
  set f : Fˣ →* Eˣ ⧸ unitFilt E 1 :=
    (QuotientGroup.mk' (unitFilt E 1)).comp (Units.map (algebraMap F E).toMonoidHom)
  have hker : f.ker ≤ κ.ker := by
    intro a ha
    have ha' : Units.map (algebraMap F E).toMonoidHom a ∈ unitFilt E 1 :=
      (QuotientGroup.eq_one_iff _).1 ha
    obtain ⟨b, -, rfl⟩ := rect_exists_sq (rect_isUnit_two_base F h2) (rect_mem_unitFilt_of_map ha')
    rw [MonoidHom.mem_ker, map_pow]
    rcases hκ2 b with h | h <;> rw [h] <;> norm_num
  let κ' : f.range →* ℂˣ :=
    (QuotientGroup.lift _ κ hker).comp (QuotientGroup.quotientKerEquivRange f).symm.toMonoidHom
  obtain ⟨g, hg⟩ := exists_extend_char (G := Eˣ ⧸ unitFilt E 1) f.range κ'
  refine ⟨g.comp (QuotientGroup.mk' _), MonoidHom.ext fun a => ?_, fun u hu => ?_⟩
  · have := hg ⟨f a, a, rfl⟩
    change g (f a) = _ at this
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
    change g (f a) = κ a
    rw [this]
    simp only [κ', MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom]
    have he : (QuotientGroup.quotientKerEquivRange f).symm ⟨f a, a, rfl⟩ = (a : Fˣ ⧸ f.ker) := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    rw [he, QuotientGroup.lift_mk]
  · rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff _).2 hu, map_one]

variable (F) in
/-- The unramified character $x \mapsto i^{\mathrm{ord}(x)}$ of $F^\times$. -/
noncomputable def rectUnr : Fˣ →* ℂˣ where
  toFun x := Units.mk0 Complex.I Complex.I_ne_zero ^ ord F (x : F)
  map_one' := by simp [ord_one]
  map_mul' x y := by
    rw [Units.val_mul, ord_mul x.ne_zero y.ne_zero, zpow_add]

theorem rectUnr_apply (x : Fˣ) :
    rectUnr F x = Units.mk0 Complex.I Complex.I_ne_zero ^ ord F (x : F) := rfl

theorem isSmoothChar_rectUnr : IsSmoothChar F (rectUnr F) :=
  (isSmoothChar_iff_exists_unitFilt_le _).2 ⟨0, fun x hx => by
    rw [MonoidHom.mem_ker, rectUnr_apply, hx.1, zpow_zero]⟩

/-- In the unramified case, $\mathrm{ord}_F(N_{E/F}(y)) = 2 \, \mathrm{ord}_E(y)$. -/
theorem rect_ord_normUnits (hu : IsUnramifiedExt F E) (y : Eˣ) :
    ord F (normUnits F E y : F) = 2 * ord E (y : E) := by
  rw [← hu, val_normUnits, algebraMap_norm_eq_mul, ord_mul y.ne_zero (by simp), ord_map]
  ring

/-- **The quadratic character in the unramified case.** If $E/F$ is unramified and $\kappa$ has values $\pm 1$ and kernel the norm group, then $\kappa(a) = 1$ exactly when $\mathrm{ord}(a)$ is even. -/
theorem rect_kappa_eq_one_iff (hu : IsUnramifiedExt F E) (hκ2 : ∀ a, κ a = 1 ∨ κ a = -1)
    (hκ1 : ∀ a, κ a = 1 ↔ ∃ y : Eˣ, normUnits F E y = a) (a : Fˣ) :
    κ a = 1 ↔ Even (ord F (a : F)) := by
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := (hκ1 a).1 h
    rw [rect_ord_normUnits hu]
    exact even_two_mul _
  · rintro ⟨k, hk⟩
    by_contra hne
    have ha := (hκ2 a).resolve_left hne
    set w : Fˣ := a * unif F ^ (-ord F (a : F)) with hw
    have hw0 : ord F (w : F) = 0 := ord_mul_unif_zpow a
    have hwk : κ w = -1 := by
      rw [hw, map_mul, map_zpow, ha, hk, show -(k + k) = 2 * (-k) by ring, zpow_mul]
      rcases hκ2 (unif F) with h | h <;> rw [h] <;> norm_num
    have hodd : ∀ b : Fˣ, κ b = 1 → Even (ord F (b : F)) := fun b hb => by
      obtain ⟨y, rfl⟩ := (hκ1 b).1 hb
      rw [rect_ord_normUnits hu]
      exact even_two_mul _
    rcases hκ2 (unif F) with h | h
    · have := hodd _ h
      rw [ord_unif] at this
      exact absurd this (by decide)
    · have := hodd (w * unif F) (by rw [map_mul, hwk, h]; norm_num)
      rw [Units.val_mul, ord_mul w.ne_zero (unif F).ne_zero, hw0, ord_unif, zero_add] at this
      exact absurd this (by decide)

end Kappa

section Choice

/-! ### The rectifier of a character -/

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [(valuation F).HasExtension (valuation E)]
    in
theorem rect_galConj_galConj (u : Eˣ) : galConjUnits F E (galConjUnits F E u) = u :=
  Units.ext (galConj_galConj (u : E))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [(valuation F).HasExtension (valuation E)] in
theorem rectTheta_comp_galConj (ξ : Eˣ →* ℂˣ) :
    rectTheta F (ξ.comp (galConjUnits F E)) = (rectTheta F ξ)⁻¹ := by
  ext1 u
  rw [MonoidHom.inv_apply, rectTheta_apply, rectTheta_apply, MonoidHom.comp_apply,
    MonoidHom.comp_apply, rect_galConj_galConj, inv_div]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [(valuation F).HasExtension (valuation E)] in
theorem rectTheta_inv (ξ : Eˣ →* ℂˣ) : rectTheta F ξ⁻¹ = (rectTheta F ξ)⁻¹ := by
  ext1 u
  rw [MonoidHom.inv_apply, rectTheta_apply, rectTheta_apply, MonoidHom.inv_apply,
    MonoidHom.inv_apply, inv_div_inv, inv_div]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [(valuation F).HasExtension (valuation E)] in
theorem rectTheta_mul (μ ξ : Eˣ →* ℂˣ) :
    rectTheta F (μ * ξ) = rectTheta F μ * rectTheta F ξ := by
  ext1 u
  rw [MonoidHom.mul_apply, rectTheta_apply, rectTheta_apply, rectTheta_apply, MonoidHom.mul_apply,
    MonoidHom.mul_apply, mul_div_mul_comm]

theorem rectTheta_of_le {μ : Eˣ →* ℂˣ} (h : unitFilt E 1 ≤ μ.ker) : rectTheta F μ = 1 := by
  ext1 ⟨u, hu⟩
  rw [rectTheta_apply, MonoidHom.one_apply, h hu, h (rect_galConj_mem hu), div_one]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [(valuation F).HasExtension (valuation E)] in
theorem rectTheta_comp_normUnits (χ : Fˣ →* ℂˣ) : rectTheta F (χ.comp (normUnits F E)) = 1 := by
  ext1 u
  rw [rectTheta_apply, MonoidHom.one_apply, div_eq_one, MonoidHom.comp_apply, MonoidHom.comp_apply,
    ← MonoidHom.comp_apply (normUnits F E), normUnits_comp_galConjUnits]

theorem rect_wo_inv {θ : unitFilt E 1 →* ℂˣ} (h : θ ≠ θ⁻¹) :
    WellOrderingRel θ⁻¹ θ⁻¹⁻¹ ↔ ¬ WellOrderingRel θ θ⁻¹ := by
  rw [show θ⁻¹⁻¹ = θ from inv_inv θ]
  constructor
  · intro h1 h2
    exact asymm h1 h2
  · intro h1
    rcases trichotomous_of WellOrderingRel θ θ⁻¹ with h3 | h3 | h3
    · exact absurd h3 h1
    · exact absurd h3 h
    · exact h3

variable (F) in
open scoped Classical in
/-- The rectifier $\Delta_\xi$ of a character $\xi$ of $E^\times$, for a fixed character $R$ of $E^\times$. If $E/F$ is unramified, it is $x \mapsto i^{\mathrm{ord}_F N_{E/F}(x)}$. Otherwise it is $R$ or $R^{-1}$, according to the comparison of $\theta_\xi$ and $\theta_\xi^{-1}$ in a well-order. -/
noncomputable def rectChar (R ξ : Eˣ →* ℂˣ) : Eˣ →* ℂˣ :=
  if IsUnramifiedExt F E then (rectUnr F).comp (normUnits F E)
  else if WellOrderingRel (rectTheta F ξ) (rectTheta F ξ)⁻¹ then R else R⁻¹

omit [(valuation F).HasExtension (valuation E)] in
theorem rectChar_of_unr (R ξ : Eˣ →* ℂˣ) (hu : IsUnramifiedExt F E) :
    rectChar F R ξ = (rectUnr F).comp (normUnits F E) := ite_eq_left hu

omit [(valuation F).HasExtension (valuation E)] in
theorem rectChar_of_ram (R ξ : Eˣ →* ℂˣ) (hr : ¬ IsUnramifiedExt F E) :
    rectChar F R ξ = R ∨ rectChar F R ξ = R⁻¹ := by
  classical
  unfold rectChar
  rw [ite_eq_right hr]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [(valuation F).HasExtension (valuation E)] in
/-- The rectifier depends on $\xi$ only through $\theta_\xi$. -/
theorem rectChar_congr (R : Eˣ →* ℂˣ) {ξ ξ' : Eˣ →* ℂˣ} (h : rectTheta F ξ = rectTheta F ξ') :
    rectChar F R ξ = rectChar F R ξ' := by
  unfold rectChar
  rw [h]

theorem rectChar_mul_of_le (R ξ : Eˣ →* ℂˣ) {μ : Eˣ →* ℂˣ} (h : unitFilt E 1 ≤ μ.ker) :
    rectChar F R (μ * ξ) = rectChar F R ξ :=
  rectChar_congr R (by rw [rectTheta_mul, rectTheta_of_le h]; exact one_mul (rectTheta F ξ))

omit [(valuation F).HasExtension (valuation E)] in
theorem rectChar_twist (R ξ : Eˣ →* ℂˣ) (χ : Fˣ →* ℂˣ) :
    rectChar F R (twistChar F E ξ χ) = rectChar F R ξ :=
  rectChar_congr R (by rw [twistChar, rectTheta_mul, rectTheta_comp_normUnits]; exact mul_one (rectTheta F ξ))

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(valuation F).HasExtension (valuation E)] in
theorem rectUnr_comp_galConj :
    ((rectUnr F).comp (normUnits F E)).comp (galConjUnits F E) = (rectUnr F).comp (normUnits F E) := by
  rw [MonoidHom.comp_assoc, normUnits_comp_galConjUnits]

theorem rectUnr_normUnits_inv (hu : IsUnramifiedExt F E) :
    ((rectUnr F).comp (normUnits F E))⁻¹ = (rectUnr F).comp (normUnits F E) := by
  ext1 y
  have hI : Units.mk0 Complex.I Complex.I_ne_zero ^ 2 = -1 :=
    Units.ext (by simp [sq])
  rw [MonoidHom.inv_apply, MonoidHom.comp_apply, rectUnr_apply, rect_ord_normUnits hu, zpow_mul,
    zpow_two, ← sq, hI]
  rcases Int.even_or_odd (ord E (y : E)) with h | h
  · rw [h.neg_one_zpow, inv_one]
  · rw [h.neg_one_zpow, inv_neg_one]

/-- **The rectifier and the conjugation.** Let $E/F$ be tamely ramified. If $R \circ \sigma = R^{-1}$, then $\Delta_{\xi \circ \sigma} = \Delta_\xi \circ \sigma$. If $E/F$ is unramified, $\Delta_\xi$ factors through the norm, so the claim holds for all $p$. -/
theorem rectChar_comp_galConj (ht : IsTameQuadratic F E) {R ξ : Eˣ →* ℂˣ} (hξ : IsAdmissible F E ξ)
    (hRσ : R.comp (galConjUnits F E) = R⁻¹) :
    rectChar F R (ξ.comp (galConjUnits F E)) = (rectChar F R ξ).comp (galConjUnits F E) := by
  classical
  by_cases hu : IsUnramifiedExt F E
  · rw [rectChar_of_unr _ _ hu, rectChar_of_unr _ _ hu, rectUnr_comp_galConj]
  have hne := rectTheta_ne_inv (Or.resolve_right ht hu) hξ hu
  have hRσ' : R⁻¹.comp (galConjUnits F E) = R := by
    ext1 y
    rw [MonoidHom.comp_apply, MonoidHom.inv_apply, ← MonoidHom.comp_apply, hRσ,
      MonoidHom.inv_apply, inv_inv]
  unfold rectChar
  rw [ite_eq_right hu, ite_eq_right hu, rectTheta_comp_galConj, rect_wo_inv hne]
  by_cases hw : WellOrderingRel (rectTheta F ξ) (rectTheta F ξ)⁻¹
  · rw [ite_eq_right (not_not.2 hw), ite_eq_left hw, hRσ]
  · rw [ite_eq_left hw, ite_eq_right hw, hRσ']

/-- **The rectifier and the inverse.** Let $E/F$ be tamely ramified. Then $\Delta_{\xi^{-1}} = \Delta_\xi^{-1}$. If $E/F$ is unramified, $\Delta_\xi$ has order $2$, so the claim holds for all $p$. -/
theorem rectChar_inv (ht : IsTameQuadratic F E) (R : Eˣ →* ℂˣ) {ξ : Eˣ →* ℂˣ}
    (hξ : IsAdmissible F E ξ) : rectChar F R ξ⁻¹ = (rectChar F R ξ)⁻¹ := by
  classical
  by_cases hu : IsUnramifiedExt F E
  · rw [rectChar_of_unr _ _ hu, rectChar_of_unr _ _ hu, rectUnr_normUnits_inv hu]
  have hne := rectTheta_ne_inv (Or.resolve_right ht hu) hξ hu
  unfold rectChar
  rw [ite_eq_right hu, ite_eq_right hu, rectTheta_inv, rect_wo_inv hne]
  by_cases hw : WellOrderingRel (rectTheta F ξ) (rectTheta F ξ)⁻¹
  · rw [ite_eq_right (not_not.2 hw), ite_eq_left hw]
  · rw [ite_eq_left hw, ite_eq_right hw]
    exact (inv_inv R).symm

omit [(valuation F).HasExtension (valuation E)] in
theorem rectChar_le_ker {R : Eˣ →* ℂˣ} (hR1 : unitFilt E 1 ≤ R.ker) (ξ : Eˣ →* ℂˣ)
    (hu : ¬ IsUnramifiedExt F E) : unitFilt E 1 ≤ (rectChar F R ξ).ker := by
  rcases rectChar_of_ram R ξ hu with h | h <;> rw [h]
  · exact hR1
  · intro u hu'
    rw [MonoidHom.mem_ker, MonoidHom.inv_apply, hR1 hu', inv_one]

/-- **The rectification is injective.** If $\Delta_\xi \xi = \Delta_{\xi'} \xi'$, then $\xi = \xi'$. -/
theorem rectChar_cancel {R : Eˣ →* ℂˣ} (hR1 : unitFilt E 1 ≤ R.ker) {ξ ξ' : Eˣ →* ℂˣ}
    (h : rectChar F R ξ * ξ = rectChar F R ξ' * ξ') : ξ = ξ' := by
  by_cases hu : IsUnramifiedExt F E
  · rw [rectChar_of_unr _ _ hu, rectChar_of_unr _ _ hu] at h
    exact mul_left_cancel h
  set μ := rectChar F R ξ * (rectChar F R ξ')⁻¹
  have hμ : unitFilt E 1 ≤ μ.ker := fun u hu' => by
    rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.inv_apply,
      rectChar_le_ker hR1 ξ hu hu', rectChar_le_ker hR1 ξ' hu hu', inv_one, mul_one]
  have h1 : ξ' = μ * ξ := by
    ext1 y
    have hy := DFunLike.congr_fun h y
    simp only [MonoidHom.mul_apply] at hy
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, mul_right_comm, hy,
      mul_right_comm, mul_inv_cancel, one_mul]
  have h3 : rectChar F R ξ' = rectChar F R ξ := by
    rw [h1, rectChar_mul_of_le R ξ hμ]
  rw [h3] at h
  exact mul_left_cancel h

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [(valuation F).HasExtension (valuation E)] in
/-- A twist by a smooth character that is trivial on $U^1_E$ preserves admissibility when $E/F$ is not unramified. -/
theorem IsAdmissible.mul_of_le {ξ μ : Eˣ →* ℂˣ} (hξ : IsAdmissible F E ξ)
    (hμ : unitFilt E 1 ≤ μ.ker) (hu : ¬ IsUnramifiedExt F E) : IsAdmissible F E (μ * ξ) where
  smooth := by
    obtain ⟨n, hn⟩ := (isSmoothChar_iff_exists_unitFilt_le ξ).1 hξ.smooth
    refine (isSmoothChar_iff_exists_unitFilt_le _).2 ⟨max n 1, fun x hx => ?_⟩
    rw [MonoidHom.mem_ker, MonoidHom.mul_apply, hn (unitFilt_anti (le_max_left n 1) hx),
      hμ (unitFilt_anti (le_max_right n 1) hx), mul_one]
  not_factor := by
    rintro ⟨χ, hχ⟩
    refine hu (hξ.unramified_of_factor ⟨χ, fun u hu' => ?_⟩)
    have := DFunLike.congr_fun hχ u
    rw [MonoidHom.mul_apply, hμ hu', one_mul, MonoidHom.comp_apply] at this
    exact this
  unramified_of_factor := by
    rintro ⟨φ, hφ⟩
    refine hξ.unramified_of_factor ⟨φ, fun u hu' => ?_⟩
    have := hφ u hu'
    rwa [MonoidHom.mul_apply, hμ hu', one_mul] at this

theorem isAdmissible_rectChar_mul {R : Eˣ →* ℂˣ} (hR1 : unitFilt E 1 ≤ R.ker) {ξ : Eˣ →* ℂˣ}
    (hξ : IsAdmissible F E ξ) : IsAdmissible F E (rectChar F R ξ * ξ) := by
  by_cases hu : IsUnramifiedExt F E
  · rw [rectChar_of_unr _ _ hu, show (rectUnr F).comp (normUnits F E) * ξ =
      twistChar F E ξ (rectUnr F) from mul_comm ((rectUnr F).comp (normUnits F E)) ξ]
    exact hξ.twist isSmoothChar_rectUnr
  · exact hξ.mul_of_le (rectChar_le_ker hR1 ξ hu) hu

theorem isAdmissible_rectChar_inv_mul {R : Eˣ →* ℂˣ} (hR1 : unitFilt E 1 ≤ R.ker)
    {ξ : Eˣ →* ℂˣ} (hξ : IsAdmissible F E ξ) : IsAdmissible F E ((rectChar F R ξ)⁻¹ * ξ) := by
  by_cases hu : IsUnramifiedExt F E
  · rw [rectChar_of_unr _ _ hu, rectUnr_normUnits_inv hu, show (rectUnr F).comp (normUnits F E) * ξ =
      twistChar F E ξ (rectUnr F) from mul_comm ((rectUnr F).comp (normUnits F E)) ξ]
    exact hξ.twist isSmoothChar_rectUnr
  · refine hξ.mul_of_le (fun u hu' => ?_) hu
    rw [MonoidHom.mem_ker, MonoidHom.inv_apply, rectChar_le_ker hR1 ξ hu hu', inv_one]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [(valuation F).HasExtension (valuation E)]
    in
theorem rect_normUnits_algebraMap (a : Fˣ) :
    normUnits F E (Units.map (algebraMap F E).toMonoidHom a) = a ^ 2 := by
  ext
  rw [val_normUnits, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    Algebra.norm_algebraMap, Algebra.IsQuadraticExtension.finrank_eq_two, Units.val_pow_eq_pow_val]

/-- **The unramified rectifier on $F^\times$.** Let $E/F$ be unramified, and let $\kappa$ have values $\pm 1$ and kernel the norm group. Then the character $x \mapsto i^{\mathrm{ord}_F N_{E/F}(x)}$ of $E^\times$ restricts to $\kappa$ on $F^\times$. There is no hypothesis on $p$. -/
theorem rectUnr_normUnits_restrict (hu : IsUnramifiedExt F E) (κ : Fˣ →* ℂˣ)
    (hκ2 : ∀ a, κ a = 1 ∨ κ a = -1) (hκ1 : ∀ a, κ a = 1 ↔ ∃ y : Eˣ, normUnits F E y = a) :
    ((rectUnr F).comp (normUnits F E)).comp (Units.map (algebraMap F E).toMonoidHom) = κ := by
  ext1 a
  have hI : Units.mk0 Complex.I Complex.I_ne_zero ^ 2 = -1 :=
    Units.ext (by simp [sq])
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, rect_normUnits_algebraMap, rectUnr_apply,
    Units.val_pow_eq_pow_val, ← zpow_natCast, ord_zpow, Nat.cast_ofNat, zpow_mul, zpow_two, ← sq,
    hI]
  rcases Int.even_or_odd (ord F (a : F)) with h | h
  · rw [h.neg_one_zpow, eq_comm, rect_kappa_eq_one_iff κ hu hκ2 hκ1]
    exact h
  · rw [h.neg_one_zpow]
    have h1 : κ a ≠ 1 := fun h1 =>
      (Int.not_even_iff_odd.2 h) ((rect_kappa_eq_one_iff κ hu hκ2 hκ1 a).1 h1)
    exact ((hκ2 a).resolve_left h1).symm

/-- If $E/F$ is unramified, the character $x \mapsto i^{\mathrm{ord}_F N_{E/F}(x)}$ is trivial on $U^1_E$, since $\mathrm{ord}_F N_{E/F}(x) = 2 \, \mathrm{ord}_E(x)$. -/
theorem rectUnr_normUnits_le_ker (hu : IsUnramifiedExt F E) :
    unitFilt E 1 ≤ ((rectUnr F).comp (normUnits F E)).ker := fun u hu' => by
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, rectUnr_apply, rect_ord_normUnits hu,
    (mem_unitFilt.1 hu').1, mul_zero, zpow_zero]

/-- **The restriction of the rectifier to $F^\times$** is $\kappa$. -/
theorem rectChar_restrict (κ : Fˣ →* ℂˣ) (hκ2 : ∀ a, κ a = 1 ∨ κ a = -1)
    (hκ1 : ∀ a, κ a = 1 ↔ ∃ y : Eˣ, normUnits F E y = a) {R : Eˣ →* ℂˣ}
    (hRκ : R.comp (Units.map (algebraMap F E).toMonoidHom) = κ) (ξ : Eˣ →* ℂˣ) :
    (rectChar F R ξ).comp (Units.map (algebraMap F E).toMonoidHom) = κ := by
  by_cases hu : IsUnramifiedExt F E
  · rw [rectChar_of_unr _ _ hu]
    exact rectUnr_normUnits_restrict hu κ hκ2 hκ1
  · rcases rectChar_of_ram R ξ hu with h | h <;> rw [h]
    · exact hRκ
    · ext1 a
      rw [MonoidHom.comp_apply, MonoidHom.inv_apply, ← MonoidHom.comp_apply, hRκ]
      rcases hκ2 a with h | h <;> rw [h] <;> norm_num

theorem rectChar_rectChar_inv_mul {R : Eˣ →* ℂˣ} (hR1 : unitFilt E 1 ≤ R.ker) (ξ : Eˣ →* ℂˣ) :
    rectChar F R ((rectChar F R ξ)⁻¹ * ξ) = rectChar F R ξ := by
  by_cases hu : IsUnramifiedExt F E
  · rw [rectChar_of_unr _ _ hu, rectChar_of_unr _ _ hu]
  · refine rectChar_mul_of_le R ξ fun u hu' => ?_
    rw [MonoidHom.mem_ker, MonoidHom.inv_apply, rectChar_le_ker hR1 ξ hu hu', inv_one]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra.IsQuadraticExtension F E]
    [Algebra.IsSeparable F E] [(valuation F).HasExtension (valuation E)] in
theorem rect_comp_unitsMap_one (ξ : Eˣ →* ℂˣ) : ξ.comp (unitsMap (1 : E ≃ₐ[F] E)) = ξ :=
  MonoidHom.ext fun _ => congrArg ξ (Units.ext rfl)

/-- **The rectifier and the automorphisms.** Let $E/F$ be tamely ramified. For every $F$-automorphism $j$ of $E$, $\Delta_{\xi \circ j} = \Delta_\xi \circ j$. -/
theorem rectChar_comp_unitsMap (ht : IsTameQuadratic F E) {R ξ : Eˣ →* ℂˣ} (hξ : IsAdmissible F E ξ)
    (hRσ : R.comp (galConjUnits F E) = R⁻¹) (j : E ≃ₐ[F] E) :
    rectChar F R (ξ.comp (unitsMap j)) = (rectChar F R ξ).comp (unitsMap j) := by
  rcases eq_one_or_eq_galConj F E j with rfl | rfl
  · rw [rect_comp_unitsMap_one, rect_comp_unitsMap_one]
  · exact rectChar_comp_galConj ht hξ hRσ

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(valuation F).HasExtension (valuation E)] in
/-- If $R|_{F^\times} = \kappa$ and $\kappa$ is trivial on the norms, then $R \circ \sigma = R^{-1}$. -/
theorem rect_comp_galConj_eq_inv {κ : Fˣ →* ℂˣ} (hκN : ∀ y : Eˣ, κ (normUnits F E y) = 1)
    {R : Eˣ →* ℂˣ} (hRκ : R.comp (Units.map (algebraMap F E).toMonoidHom) = κ) :
    R.comp (galConjUnits F E) = R⁻¹ := by
  ext1 y
  have h := hκN y
  rw [← hRκ, MonoidHom.comp_apply, rect_map_normUnits (F := F), map_mul] at h
  rw [MonoidHom.comp_apply, MonoidHom.inv_apply, eq_inv_iff_mul_eq_one, mul_comm, h]

end Choice

end Quad

section Pairs

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem rect_neg_one_ne_one : (-1 : ℂˣ) ≠ 1 := by
  intro h
  have := congrArg Units.val h
  norm_num at this

/-- The quadratic character $\kappa_{L/K}$ takes the values $\pm 1$. -/
theorem rect_quadChar_sign (L : IntermediateField K (AlgebraicClosure K))
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] (artK : Kˣ ≃ₜ* WeilGroup.Ab K)
    (a : Kˣ) : quadChar L artK a = 1 ∨ quadChar L artK a = -1 := by
  classical
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (artK a)
  rw [quadChar_eq_signChar hw]
  simp only [signChar, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs <;> simp

/-- The quadratic character $\kappa_{L/K}$ does not depend on the local Artin map. -/
theorem rect_quadChar_eq (L : IntermediateField K (AlgebraicClosure K))
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] {art art' : Kˣ ≃ₜ* WeilGroup.Ab K}
    (h : IsLocalArtinMap K art) (h' : IsLocalArtinMap K art') : quadChar L art = quadChar L art' := by
  ext1 a
  have e := (quadChar_eq_one_iff (L := L) h a).trans (quadChar_eq_one_iff (L := L) h' a).symm
  rcases rect_quadChar_sign L art a with h1 | h1 <;>
    rcases rect_quadChar_sign L art' a with h2 | h2 <;> rw [h1, h2]
  · exact absurd (e.1 h1) (by rw [h2]; exact rect_neg_one_ne_one)
  · exact absurd (e.2 h2) (by rw [h1]; exact rect_neg_one_ne_one)

variable (K) in
/-- A fixed local Artin map of $K$. -/
noncomputable def rectArt : Kˣ ≃ₜ* WeilGroup.Ab K :=
  (exists_isLocalArtinMap K).choose

/-- The quadratic character $\kappa_{L/K}$, for the fixed local Artin map. -/
noncomputable def rectKappa (L : IntermediateField K (AlgebraicClosure K))
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] : Kˣ →* ℂˣ :=
  quadChar L (rectArt K)

theorem rectKappa_eq_one_iff (L : IntermediateField K (AlgebraicClosure K))
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] (a : Kˣ) :
    rectKappa L a = 1 ↔ ∃ y : Lˣ, normUnits K L y = a :=
  (quadChar_eq_one_iff (exists_isLocalArtinMap K).choose_spec a).trans MonoidHom.mem_range

/-- **The character $R_L$ for a tame extension.** Let $L/K$ be tame. There is a character $R$ of $L^\times$ with $R|_{K^\times} = \kappa_{L/K}$ and $R$ trivial on $U^1_L$. If $L/K$ is unramified, $R$ is $x \mapsto i^{\mathrm{ord}_K N_{L/K}(x)}$, for each $p$. Otherwise $p \ne 2$, and `Langlands.LocalGL2.rect_exists_ram` gives $R$. -/
theorem rect_exists_R (L : IntermediateField K (AlgebraicClosure K))
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] (ht : IsTameQuadratic K L) :
    ∃ R : Lˣ →* ℂˣ, R.comp (Units.map (algebraMap K L).toMonoidHom) = rectKappa L ∧
      unitFilt L 1 ≤ R.ker := by
  by_cases hu : IsUnramifiedExt K L
  · exact ⟨(rectUnr K).comp (normUnits K L), rectUnr_normUnits_restrict hu (rectKappa L)
      (rect_quadChar_sign L _) (rectKappa_eq_one_iff L), rectUnr_normUnits_le_ker hu⟩
  · exact rect_exists_ram (rectKappa L) (Or.resolve_right ht hu) (rect_quadChar_sign L _)

open scoped Classical in
/-- The fixed character $R_L$ of $L^\times$. If $L/K$ is tame, $R_L|_{K^\times} = \kappa_{L/K}$ and $R_L$ is trivial on $U^1_L$. If $L/K$ is not tame, $R_L$ is trivial. -/
noncomputable def rectR (L : IntermediateField K (AlgebraicClosure K))
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] : Lˣ →* ℂˣ :=
  if ht : IsTameQuadratic K L then (rect_exists_R L ht).choose else 1

theorem rectR_restrict (L : IntermediateField K (AlgebraicClosure K))
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] (ht : IsTameQuadratic K L) :
    (rectR L).comp (Units.map (algebraMap K L).toMonoidHom) = rectKappa L := by
  rw [rectR, dif_pos ht]
  exact (rect_exists_R L ht).choose_spec.1

/-- The character $R_L$ is trivial on $U^1_L$, for each $L$. -/
theorem rectR_le_ker (L : IntermediateField K (AlgebraicClosure K))
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] : unitFilt L 1 ≤ (rectR L).ker := by
  unfold rectR
  split_ifs with ht
  · exact (rect_exists_R L ht).choose_spec.2
  · exact fun u _ => MonoidHom.mem_ker.2 (MonoidHom.one_apply u)

theorem rectR_comp_galConj (L : IntermediateField K (AlgebraicClosure K))
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] (ht : IsTameQuadratic K L) :
    (rectR L).comp (galConjUnits K L) = (rectR L)⁻¹ :=
  rect_comp_galConj_eq_inv (fun y => (rectKappa_eq_one_iff L _).2 ⟨y, rfl⟩) (rectR_restrict L ht)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Two quadratic subextensions of $\bar K / K$ that are $K$-isomorphic are equal. -/
theorem rect_L_eq {L L' : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
    (j : L ≃ₐ[K] L') : L = L' := by
  have h := AlgHom.fieldRange_of_normal (E := L) (L'.val.comp j.toAlgHom)
  ext x
  rw [← h, AlgHom.mem_fieldRange]
  constructor
  · rintro ⟨y, rfl⟩
    exact (j y).2
  · intro hx
    exact ⟨j.symm ⟨x, hx⟩, by simp⟩

theorem rect_iso_of_eq (L : IntermediateField K (AlgebraicClosure K))
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] {ξ ξ' : Lˣ →* ℂˣ}
    (hξ : IsAdmissible K L ξ) (hξ' : IsAdmissible K L ξ') (h : ξ = ξ') :
    TamePair.Iso ⟨L, ξ, hξ⟩ ⟨L, ξ', hξ'⟩ :=
  ⟨1, by rw [rect_comp_unitsMap_one]; exact h⟩

theorem rect_rectify_iff (L : IntermediateField K (AlgebraicClosure K))
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] (ht : IsTameQuadratic K L)
    {ξ ξ' : Lˣ →* ℂˣ} (hξ' : IsAdmissible K L ξ') (j : L ≃ₐ[K] L) :
    rectChar K (rectR L) ξ * ξ = (rectChar K (rectR L) ξ' * ξ').comp (unitsMap j) ↔
      ξ = ξ'.comp (unitsMap j) := by
  rw [MonoidHom.mul_comp, ← rectChar_comp_unitsMap ht hξ' (rectR_comp_galConj L ht) j]
  exact ⟨rectChar_cancel (rectR_le_ker L), fun h => by rw [h]⟩

variable (K) in
/-- **The rectifier on the tame pairs** (Bushnell and Henniart, 34.4). This is `Langlands.LocalGL2.Rectifier` for the pairs whose field is tame over $K$, with no hypothesis on $p$. If $p \ne 2$, each pair is tame. If $p = 2$, the tame pairs are the unramified pairs. -/
def RectifierTame : Prop :=
  ∃ (Δ : ∀ P : TamePair K, P.Lˣ →* ℂˣ)
    (hΔ : ∀ P : TamePair K, IsAdmissible K P.L (Δ P * P.ξ)),
    (∀ P : TamePair K, IsTameQuadratic K P.L → ∀ (artK : Kˣ ≃ₜ* WeilGroup.Ab K),
      IsLocalArtinMap K artK →
        (Δ P).comp (Units.map (algebraMap K P.L).toMonoidHom) = quadChar P.L artK) ∧
    (∀ P Q : TamePair K, IsTameQuadratic K P.L →
      ((P.rectify Δ hΔ).Iso (Q.rectify Δ hΔ) ↔ P.Iso Q)) ∧
    (∀ Q : TamePair K, ∃ P : TamePair K, P.L = Q.L ∧ (P.rectify Δ hΔ).Iso Q) ∧
    (∀ (P : TamePair K) (χ : Kˣ →* ℂˣ) (hχ : IsSmoothChar K χ),
      ((P.twist χ hχ).rectify Δ hΔ).Iso ((P.rectify Δ hΔ).twist χ hχ)) ∧
    ∀ P : TamePair K, IsTameQuadratic K P.L → (P.inv.rectify Δ hΔ).Iso (P.rectify Δ hΔ).inv

/-- **The rectifier on the tame pairs** (Bushnell and Henniart, 34.4), with no hypothesis on $p$. For a pair $(L/K, \xi)$ the rectifier is `Langlands.LocalGL2.rectChar` with the character `Langlands.LocalGL2.rectR`. -/
theorem rectifierTame_holds : RectifierTame K := by
  refine ⟨fun P => rectChar K (rectR P.L) P.ξ,
    fun P => isAdmissible_rectChar_mul (rectR_le_ker P.L) P.adm, ?_, ?_, ?_, ?_, ?_⟩
  · intro P ht artK hartK
    rw [rectChar_restrict (rectKappa P.L) (rect_quadChar_sign P.L _) (rectKappa_eq_one_iff P.L)
      (rectR_restrict P.L ht)]
    exact rect_quadChar_eq P.L (exists_isLocalArtinMap K).choose_spec hartK
  · rintro ⟨L, ξ, hξ⟩ ⟨L', ξ', hξ'⟩ ht
    by_cases hL : L = L'
    · subst hL
      exact exists_congr fun j => rect_rectify_iff L ht hξ' j
    · constructor
      · rintro ⟨j, -⟩
        exact absurd (rect_L_eq j) hL
      · rintro ⟨j, -⟩
        exact absurd (rect_L_eq j) hL
  · rintro ⟨L, ξ, hξ⟩
    refine ⟨⟨L, (rectChar K (rectR L) ξ)⁻¹ * ξ,
      isAdmissible_rectChar_inv_mul (rectR_le_ker L) hξ⟩, rfl, rect_iso_of_eq L _ _ ?_⟩
    change rectChar K (rectR L) ((rectChar K (rectR L) ξ)⁻¹ * ξ) *
      ((rectChar K (rectR L) ξ)⁻¹ * ξ) = ξ
    rw [rectChar_rectChar_inv_mul (rectR_le_ker L)]
    exact mul_inv_cancel_left (rectChar K (rectR L) ξ) ξ
  · rintro ⟨L, ξ, hξ⟩ χ hχ
    refine rect_iso_of_eq L _ _ ?_
    change rectChar K (rectR L) (twistChar K L ξ χ) * twistChar K L ξ χ =
      twistChar K L (rectChar K (rectR L) ξ * ξ) χ
    rw [rectChar_twist]
    exact (mul_assoc (rectChar K (rectR L) ξ) ξ (χ.comp (normUnits K L))).symm
  · rintro ⟨L, ξ, hξ⟩ ht
    refine rect_iso_of_eq L _ _ ?_
    change rectChar K (rectR L) ξ⁻¹ * ξ⁻¹ = (rectChar K (rectR L) ξ * ξ)⁻¹
    rw [rectChar_inv ht _ hξ]
    exact (mul_inv (rectChar K (rectR L) ξ) ξ).symm

/-- **The rectifier for $p \ne 2$** (Bushnell and Henniart, 34.4). If $p \ne 2$, each pair is tame, so this follows from `Langlands.LocalGL2.rectifierTame_holds`. -/
theorem rectifier_holds : Rectifier K := by
  intro h2
  obtain ⟨Δ, hΔ, h1, h2', h3, h4, h5⟩ := rectifierTame_holds (K := K)
  exact ⟨Δ, hΔ, fun P => h1 P (Or.inl h2), fun P Q => h2' P Q (Or.inl h2),
    fun Q => (h3 Q).imp fun _ h => h.2, h4, fun P => h5 P (Or.inl h2)⟩

end Pairs

end Langlands.LocalGL2
