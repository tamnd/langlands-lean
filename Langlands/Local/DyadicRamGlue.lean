/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.LocalLanglandsGL2DyadicSplit

/-!
# The ramified dihedral part at $p = 2$, one ramified quadratic character at a time

Let $K$ be a nonarchimedean local field. A class $x$ in `Langlands.LocalGL2.posRamDihedralClasses` has $x \otimes \kappa \cong x$ for a ramified quadratic character $\kappa$ of $K^\times$, and for $p = 2$ there may be several such $\kappa$. This file reduces `Langlands.LocalLanglandsGL2DyadicRamified` to one bijection for each ramified quadratic character $\kappa$, between the classes fixed by $\kappa$ and the parameters fixed by the character of $W_K$ that corresponds to $\kappa$.

## Main definitions

* `Langlands.LocalGL2.IsRamQuadChar`: $\kappa$ is smooth, $\kappa \ne 1$, $\kappa^2 = 1$ and $\kappa \ne \kappa_u$.
* `Langlands.LocalGL2.ramStab`: the ramified quadratic characters $\kappa$ with $x \otimes (\kappa \circ \det) \cong x$.
* `Langlands.LocalGL2.ramStabW`: the ramified quadratic characters $\kappa$ with $y \otimes \varphi \cong y$ for the character $\varphi$ of $W_K$ that corresponds to $\kappa$.
* `Langlands.LocalGL2.ramDihedralClasses` and `Langlands.LocalGL2.ramImprimitiveParams`: the classes in `Langlands.LocalGL2.posRamDihedralClasses` fixed by $\kappa$, and the parameters in `Langlands.LocalGL2.posRamImprimitiveParams` fixed by the character that corresponds to $\kappa$.
* `Langlands.LocalLanglandsGL2DyadicRamifiedAt`: at $p = 2$, for each ramified quadratic character $\kappa$ there is a bijection with `Langlands.LocalGL2.IsClassEquiv` between these two sets.

## Main results

* `Langlands.LocalGL2.wdIso_eq_of_isTwist`: two twists of one class by one character are equal.
* `Langlands.LocalGL2.isTwist_self_of_isDual`: if $\varphi^2 = 1$ and $y \otimes \varphi \cong y$, then the dual of $y$ is fixed by $\varphi$ too.
* `Langlands.LocalGL2.ramStabW_apply`: a bijection with `Langlands.LocalGL2.IsClassEquiv` for one $\kappa$ keeps the set `Langlands.LocalGL2.ramStab`.
* `Langlands.localLanglandsGL2DyadicRamified_of_ramifiedAt`: `Langlands.LocalLanglandsGL2DyadicRamifiedAt` gives `Langlands.LocalLanglandsGL2DyadicRamified`.

## Proof notes

The bijections for the different $\kappa$ need not agree on a class fixed by two of them, so they are glued by a choice. For each class $x$ choose $\kappa(x)$ in $\mathrm{Stab}(x)$, the set `Langlands.LocalGL2.ramStab`, by `Classical.epsilon`. Then $\kappa(x)$ depends only on the set $\mathrm{Stab}(x)$, and $x \mapsto e_{\kappa(x)}(x)$ is the glued map. Its inverse is $y \mapsto e_{\kappa(y)}^{-1}(y)$, with $\kappa(y)$ chosen in the set `Langlands.LocalGL2.ramStabW` for $y$.

This works because $e_\kappa$ keeps the stabilizer: the parameters $e_\kappa(x)$ and $x$ have the same set of ramified quadratic characters fixing them. One inclusion is the twist property. For the other, let $e_\kappa(x) \otimes \varphi \cong e_\kappa(x)$ with $\varphi$ corresponding to $\kappa'$, and let $y = x \otimes \kappa'$. Then $y$ is again fixed by $\kappa$, and $e_\kappa(y) = e_\kappa(x) \otimes \varphi = e_\kappa(x)$, so $y = x$.

The stabilizer is the same for twists, since twists commute. It is also the same for contragredients. This is proved on the Galois side, where the dual is explicit: if $\varphi r \cong r$ through $g$ and $\varphi^2 = 1$, then $\varphi \cdot {}^t r^{-1} \cong {}^t r^{-1}$ through ${}^t g^{-1}$. The automorphic side would need $(\pi \otimes \theta)^\vee \cong \pi^\vee \otimes \theta^{-1}$, which is not in the library.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Grundlehren 335, Springer, 2006, §41 and §44.
-/

universe u

namespace Langlands

open Langlands.WeilGroup Matrix

namespace LocalGL2

open GL2 LocalGL1 SmoothRep

section WD

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Two twists of one class by one character are equal.** -/
theorem wdIso_eq_of_isTwist {m : ℕ} {a b c : WDIso K m} {φ : WeilGroup K →* ℂˣ}
    (ha : WDIso.IsTwist a c φ) (hb : WDIso.IsTwist b c φ) : a = b := by
  obtain ⟨ρ₁, ρ₁', h₁, rfl, hr₁, hN₁⟩ := ha
  obtain ⟨ρ₂, ρ₂', h₂, rfl, hr₂, hN₂⟩ := hb
  have hiso : ρ₁.Iso ρ₂ := Quotient.exact (h₁.trans h₂.symm)
  obtain ⟨g, hg, hgN⟩ := hiso
  refine Quotient.sound (show ρ₁'.Iso ρ₂' from ⟨g, fun w => Units.ext ?_, ?_⟩)
  · rw [Units.val_mul, Units.val_mul, hr₂ w, hr₁ w, hg w, Units.val_mul, Units.val_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  · rw [hN₂, hN₁, hgN]

/-- The twist by a character respects the isomorphism of Weil-Deligne representations. -/
theorem mk_twistWD_eq {m : ℕ} (φ : WeilGroup K →* ℂˣ) (hφ : IsOpen (φ.ker : Set (WeilGroup K)))
    {ρ ρ' : WeilDeligneRep K m} (h : WDIso.mk ρ = WDIso.mk ρ') :
    WDIso.mk (twistWD φ hφ ρ) = WDIso.mk (twistWD φ hφ ρ') := by
  have hiso : ρ.Iso ρ' := Quotient.exact h
  obtain ⟨g, hr, hN⟩ := hiso
  refine Quotient.sound (show (twistWD φ hφ ρ).Iso (twistWD φ hφ ρ') from
    ⟨g, fun w => Units.ext ?_, hN⟩)
  change (twistRep φ ρ'.r w : Matrix (Fin m) (Fin m) ℂ) =
    (g : Matrix (Fin m) (Fin m) ℂ) * (twistRep φ ρ.r w : Matrix (Fin m) (Fin m) ℂ) *
      ((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)
  rw [coe_twistRep, coe_twistRep, hr w, Units.val_mul, Units.val_mul, Matrix.mul_smul,
    Matrix.smul_mul]

/-- A representation $(\varphi r, N)$ is in the class of the twist of $(r, N)$ by $\varphi$. -/
theorem mk_eq_mk_twistWD {m : ℕ} (φ : WeilGroup K →* ℂˣ) (hφ : IsOpen (φ.ker : Set (WeilGroup K)))
    {ρ ρ' : WeilDeligneRep K m}
    (hr : ∀ w, (ρ'.r w : Matrix (Fin m) (Fin m) ℂ) = (φ w : ℂ) • (ρ.r w : Matrix (Fin m) (Fin m) ℂ))
    (hN : ρ'.N = ρ.N) : WDIso.mk ρ' = WDIso.mk (twistWD φ hφ ρ) := by
  refine Quotient.sound (show ρ'.Iso (twistWD φ hφ ρ) from ⟨1, fun w => Units.ext ?_, ?_⟩)
  · change (twistRep φ ρ.r w : Matrix (Fin m) (Fin m) ℂ) = _
    rw [coe_twistRep, ← hr w]
    simp
  · change ρ.N = _
    simp [hN]

/-- The matrix ${}^t g^{-1}$, as an element of $GL_m(\mathbb{C})$. -/
def transposeInvGL {m : ℕ} (g : GL (Fin m) ℂ) : GL (Fin m) ℂ where
  val := ((g⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)ᵀ
  inv := (g : Matrix (Fin m) (Fin m) ℂ)ᵀ
  val_inv := by rw [← transpose_mul, Units.mul_inv, transpose_one]
  inv_val := by rw [← transpose_mul, Units.inv_mul, transpose_one]

/-- **The dual of a class fixed by a quadratic twist is fixed by it.** If $\varphi^2 = 1$, $y \otimes \varphi \cong y$ and $z$ is the dual of $y$, then $z \otimes \varphi \cong z$. If $\varphi r \cong r$ through $g$, then $\varphi \cdot {}^t r^{-1} \cong {}^t r^{-1}$ through ${}^t g^{-1}$. -/
theorem isTwist_self_of_isDual {m : ℕ} {y z : WDIso K m} {φ : WeilGroup K →* ℂˣ}
    (hφ : IsOpen (φ.ker : Set (WeilGroup K))) (hφ2 : ∀ w, φ w * φ w = 1)
    (hd : WDIso.IsDual z y) (ht : WDIso.IsTwist y y φ) : WDIso.IsTwist z z φ := by
  obtain ⟨ρ, ρ', rfl, rfl, hr, hN⟩ := hd
  obtain ⟨σ, σ', hσ, hσ', hσr, hσN⟩ := ht
  have hmk : WDIso.mk ρ = WDIso.mk (twistWD φ hφ ρ) :=
    hσ'.symm.trans ((mk_eq_mk_twistWD φ hφ hσr hσN).trans (mk_twistWD_eq φ hφ hσ))
  have hiso : ρ.Iso (twistWD φ hφ ρ) := Quotient.exact hmk
  obtain ⟨h, hh, hhN⟩ := hiso
  have hhN' : ρ.N = (h : Matrix (Fin m) (Fin m) ℂ) * ρ.N * ((h⁻¹ : GL (Fin m) ℂ) : Matrix _ _ ℂ) :=
    hhN
  refine ⟨ρ', twistWD φ hφ ρ', rfl, ?_, fun w => coe_twistRep φ ρ'.r w, rfl⟩
  refine Eq.symm (Quotient.sound (show ρ'.Iso (twistWD φ hφ ρ') from
    ⟨transposeInvGL h, fun w => Units.ext ?_, ?_⟩))
  · have hinv : ((twistRep φ ρ.r w)⁻¹ : GL (Fin m) ℂ) = h * (ρ.r w)⁻¹ * h⁻¹ := by
      rw [show twistRep φ ρ.r w = h * ρ.r w * h⁻¹ from hh w]
      group
    have hcoe : (((twistRep φ ρ.r w)⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) =
        ((φ w)⁻¹ : ℂˣ) • (((ρ.r w)⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ) := by
      rw [← map_inv, coe_twistRep, map_inv, map_inv]
      rfl
    have hφi : (φ w)⁻¹ = φ w := inv_eq_of_mul_eq_one_right (hφ2 w)
    rw [hinv, hφi, Units.val_mul, Units.val_mul] at hcoe
    change (twistRep φ ρ'.r w : Matrix (Fin m) (Fin m) ℂ) =
      ((h⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)ᵀ * (ρ'.r w : Matrix (Fin m) (Fin m) ℂ) *
        (h : Matrix (Fin m) (Fin m) ℂ)ᵀ
    rw [coe_twistRep, hr w, ← transpose_mul, ← transpose_mul, ← Matrix.mul_assoc, hcoe,
      transpose_smul, Units.smul_def]
  · change ρ'.N = ((h⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)ᵀ * ρ'.N *
      (h : Matrix (Fin m) (Fin m) ℂ)ᵀ
    rw [hN, Matrix.mul_neg, Matrix.neg_mul, neg_inj, ← transpose_mul, ← transpose_mul,
      ← Matrix.mul_assoc, ← hhN']

/-- If $z$ is the dual of $y$, then $y$ is the dual of $z$. -/
theorem wdIsDual_symm {m : ℕ} {y z : WDIso K m} (hd : WDIso.IsDual z y) : WDIso.IsDual y z := by
  obtain ⟨ρ, ρ', hρ, hρ', hr, hN⟩ := hd
  refine ⟨ρ', ρ, hρ', hρ, fun w => ?_, by rw [hN, transpose_neg, transpose_transpose, neg_neg]⟩
  rw [← map_inv ρ'.r w, hr w⁻¹, map_inv, inv_inv, transpose_transpose]

end WD

section Stab

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

variable (K) in
/-- A ramified quadratic character: $\kappa$ is smooth, $\kappa \ne 1$, $\kappa^2 = 1$ and $\kappa$ is not the unramified quadratic character $\kappa_u$. -/
def IsRamQuadChar (κ : Kˣ →* ℂˣ) : Prop :=
  IsSmoothChar K κ ∧ κ ≠ 1 ∧ κ * κ = 1 ∧ κ ≠ unramQuadChar K

variable (K) in
/-- The ramified quadratic characters $\kappa$ with $x \otimes (\kappa \circ \det) \cong x$. -/
def ramStab (x : IrrSmooth (GL (Fin 2) K)) : Set (Kˣ →* ℂˣ) :=
  {κ | ∃ h : IsRamQuadChar K κ,
    IrrSmooth.IsTwist x x (detChar K 2 κ) (isOpen_ker_detChar K 2 κ h.1)}

variable (K) in
/-- The ramified quadratic characters $\kappa$ with $y \otimes \varphi \cong y$ for a character $\varphi$ of $W_K$ that corresponds to $\kappa$. -/
def ramStabW (art : Kˣ ≃ₜ* WeilGroup.Ab K) (y : WDIso K 2) : Set (Kˣ →* ℂˣ) :=
  {κ | IsRamQuadChar K κ ∧ ∃ φ : WeilGroup K →* ℂˣ, CharCorrespond K art κ φ ∧ WDIso.IsTwist y y φ}

variable (K) in
/-- The classes in `Langlands.LocalGL2.posRamDihedralClasses` fixed by $\kappa \circ \det$. -/
def ramDihedralClasses (κ : Kˣ →* ℂˣ) : Set (IrrSmooth (GL (Fin 2) K)) :=
  {x | x ∈ posRamDihedralClasses K ∧ κ ∈ ramStab K x}

variable (K) in
/-- The parameters in `Langlands.LocalGL2.posRamImprimitiveParams` fixed by the character of $W_K$ that corresponds to $\kappa$. -/
def ramImprimitiveParams (art : Kˣ ≃ₜ* WeilGroup.Ab K) (κ : Kˣ →* ℂˣ) : Set (WDIso K 2) :=
  {y | y ∈ posRamImprimitiveParams K art ∧ κ ∈ ramStabW K art y}

/-- Each class in `Langlands.LocalGL2.posRamDihedralClasses` is fixed by a ramified quadratic character. -/
theorem ramStab_nonempty {x : IrrSmooth (GL (Fin 2) K)} (hx : x ∈ posRamDihedralClasses K) :
    (ramStab K x).Nonempty := by
  obtain ⟨⟨-, χ, hχ, h1, h2, ht⟩, hu⟩ := hx
  refine ⟨χ, ⟨hχ, h1, h2, ?_⟩, ht⟩
  rintro rfl
  exact hu ht

/-- Each parameter in `Langlands.LocalGL2.posRamImprimitiveParams` is fixed by the character that corresponds to a ramified quadratic character. -/
theorem ramStabW_nonempty {art : Kˣ ≃ₜ* WeilGroup.Ab K} {y : WDIso K 2}
    (hy : y ∈ posRamImprimitiveParams K art) : (ramStabW K art y).Nonempty := by
  obtain ⟨⟨-, φ, hφ, h1, h2, ht⟩, hu⟩ := hy
  have hc : CharCorrespond K art (charOfWeil art φ hφ) φ := by
    have h := charCorrespond_weilChar K art (charOfWeil art φ hφ)
    rwa [weilChar_charOfWeil] at h
  have hval : ∀ w, charOfWeil art φ hφ (art.symm (QuotientGroup.mk w)) = φ w := fun w =>
    hc _ w (ContinuousMulEquiv.apply_symm_apply _ _).symm
  refine ⟨charOfWeil art φ hφ, ⟨isSmoothChar_charOfWeil art φ hφ, ?_, ?_, ?_⟩, φ, hc, ht⟩
  · intro h
    apply h1
    ext w
    rw [← hval w, h, MonoidHom.one_apply, MonoidHom.one_apply]
  · ext x
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (art x)
    have hx : x = art.symm (QuotientGroup.mk w) := by rw [hw, ContinuousMulEquiv.symm_apply_apply]
    rw [MonoidHom.mul_apply, MonoidHom.one_apply, hx, hval w, ← MonoidHom.mul_apply, h2,
      MonoidHom.one_apply]
  · intro h
    rw [h] at hc
    exact hu ⟨φ, hc, ht⟩

/-- A character of $W_K$ that corresponds to a quadratic character is quadratic. -/
theorem mul_self_eq_one_of_charCorrespond {art : Kˣ ≃ₜ* WeilGroup.Ab K} {κ : Kˣ →* ℂˣ}
    (hκ : κ * κ = 1) {φ : WeilGroup K →* ℂˣ} (hc : CharCorrespond K art κ φ) (w : WeilGroup K) :
    φ w * φ w = 1 := by
  rw [← hc (art.symm (QuotientGroup.mk w)) w (ContinuousMulEquiv.apply_symm_apply _ _).symm,
    ← MonoidHom.mul_apply, hκ, MonoidHom.one_apply]

/-- Dual parameters are fixed by the same ramified quadratic characters. -/
theorem ramStabW_eq_of_isDual {art : Kˣ ≃ₜ* WeilGroup.Ab K} {y z : WDIso K 2}
    (hd : WDIso.IsDual z y) : ramStabW K art z = ramStabW K art y := by
  have key : ∀ {y z : WDIso K 2}, WDIso.IsDual z y → ramStabW K art y ⊆ ramStabW K art z := by
    rintro y z hd κ ⟨hκ, φ, hc, ht⟩
    exact ⟨hκ, φ, hc, isTwist_self_of_isDual (isOpen_ker_of_charCorrespond hκ.1 hc)
      (mul_self_eq_one_of_charCorrespond hκ.2.2.1 hc) hd ht⟩
  exact Set.Subset.antisymm (key (wdIsDual_symm hd)) (key hd)

/-- Twists are fixed by the same ramified quadratic characters. -/
theorem ramStab_eq_of_isTwist {x y : IrrSmooth (GL (Fin 2) K)} {θ : GL (Fin 2) K →* ℂˣ}
    (hθ : IsOpen (θ.ker : Set (GL (Fin 2) K))) (hxy : IrrSmooth.IsTwist y x θ hθ) :
    ramStab K y = ramStab K x := by
  ext κ
  exact ⟨fun ⟨h, ht⟩ => ⟨h, isTwist_self_of_isTwist' hθ _ hxy ht⟩,
    fun ⟨h, ht⟩ => ⟨h, isTwist_self_of_isTwist hθ _ hxy ht⟩⟩

/-- Each class has a twist by each smooth character. -/
theorem exists_isTwist (x : IrrSmooth (GL (Fin 2) K)) {χ : Kˣ →* ℂˣ} (hχ : IsSmoothChar K χ) :
    ∃ y, IrrSmooth.IsTwist y x (detChar K 2 χ) (isOpen_ker_detChar K 2 χ hχ) := by
  obtain ⟨π, rfl⟩ := Quotient.exists_rep x
  exact ⟨IrrSmooth.mk ⟨π.1.twist _ (isOpen_ker_detChar K 2 χ hχ),
      SmoothRep.IsIrreducible.twist (θ := detChar K 2 χ) (hθ := isOpen_ker_detChar K 2 χ hχ) π.2.1,
      SmoothRep.IsAdmissible.twist (θ := detChar K 2 χ) (hθ := isOpen_ker_detChar K 2 χ hχ)
        π.2.2⟩,
    π, _, rfl, rfl, SmoothRep.Iso.refl _⟩

/-- **A twist of a class in `Langlands.LocalGL2.ramDihedralClasses` is in it.** -/
theorem mem_ramDihedralClasses_of_isTwist {κ χ : Kˣ →* ℂˣ} (hχ : IsSmoothChar K χ)
    {x y : IrrSmooth (GL (Fin 2) K)}
    (hxy : IrrSmooth.IsTwist y x (detChar K 2 χ) (isOpen_ker_detChar K 2 χ hχ))
    (hx : x ∈ ramDihedralClasses K κ) : y ∈ ramDihedralClasses K κ := by
  obtain ⟨⟨⟨⟨hsc, hlz⟩, hd⟩, hu⟩, hκ⟩ := hx
  refine ⟨⟨⟨⟨?_, fun hy => hlz (mem_levelZeroClasses_of_isTwist hχ hxy hy)⟩,
    hd.of_isTwist _ hxy⟩, fun hy => hu ((isUnramDihedral_iff_of_isTwist _ hxy).2 hy)⟩, ?_⟩
  · obtain ⟨π, rfl, hπ⟩ := hsc
    obtain ⟨π₁, π', hπ₁, rfl, hiso⟩ := hxy
    have h1 := isSupercuspidal_of_iso (mk_eq_mk_iff_iso.1 hπ₁.symm) hπ
    exact ⟨π', rfl, isSupercuspidal_of_iso hiso.symm (h1.twist _ _)⟩
  · rw [ramStab_eq_of_isTwist _ hxy]
    exact hκ

/-- **A bijection for one $\kappa$ keeps the stabilizer.** If $e$ has the properties of `Langlands.LocalGL2.IsClassEquiv`, then $e(x)$ and $x$ are fixed by the same ramified quadratic characters. -/
theorem ramStabW_apply {art : Kˣ ≃ₜ* WeilGroup.Ab K} {κ : Kˣ →* ℂˣ}
    {e : ramDihedralClasses K κ ≃ ramImprimitiveParams K art κ} (he : IsClassEquiv K art _ _ e)
    {x : IrrSmooth (GL (Fin 2) K)} (hx : x ∈ ramDihedralClasses K κ) :
    ramStabW K art (e ⟨x, hx⟩).1 = ramStab K x := by
  ext κ'
  constructor
  · rintro ⟨hκ', φ, hc, ht⟩
    obtain ⟨y, hxy⟩ := exists_isTwist x hκ'.1
    have hy := mem_ramDihedralClasses_of_isTwist hκ'.1 hxy hx
    have h1 := he.2.1 x hx y hy κ' hκ'.1 hxy φ hc
    have h2 : (e ⟨y, hy⟩).1 = (e ⟨x, hx⟩).1 := wdIso_eq_of_isTwist h1 ht
    have h3 : y = x := congrArg Subtype.val (e.injective (Subtype.ext h2))
    subst h3
    exact ⟨hκ', hxy⟩
  · rintro ⟨hκ', ht⟩
    exact ⟨hκ', weilChar K art κ', charCorrespond_weilChar K art κ',
      he.2.1 x hx x hx κ' hκ'.1 ht _ (charCorrespond_weilChar K art κ')⟩

/-- The inverse of a bijection for one $\kappa$ keeps the stabilizer. -/
theorem ramStab_symm_apply {art : Kˣ ≃ₜ* WeilGroup.Ab K} {κ : Kˣ →* ℂˣ}
    {e : ramDihedralClasses K κ ≃ ramImprimitiveParams K art κ} (he : IsClassEquiv K art _ _ e)
    {y : WDIso K 2} (hy : y ∈ ramImprimitiveParams K art κ) :
    ramStab K (e.symm ⟨y, hy⟩).1 = ramStabW K art y := by
  rw [← ramStabW_apply he (e.symm ⟨y, hy⟩).2]
  simp

end Stab

section Glue

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {art : Kˣ ≃ₜ* WeilGroup.Ab K}
variable (E : ∀ κ, IsRamQuadChar K κ → (ramDihedralClasses K κ ≃ ramImprimitiveParams K art κ))
variable (hE : ∀ κ hκ, IsClassEquiv K art _ _ (E κ hκ))

/-- A ramified quadratic character in a set, chosen once for each set. -/
noncomputable def selChar (S : Set (Kˣ →* ℂˣ)) : Kˣ →* ℂˣ :=
  Classical.epsilon (· ∈ S)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem selChar_mem {S : Set (Kˣ →* ℂˣ)} (h : S.Nonempty) : selChar S ∈ S :=
  Classical.epsilon_spec (p := (· ∈ S)) h

theorem selChar_mem_ramStab {x : IrrSmooth (GL (Fin 2) K)} (hx : x ∈ posRamDihedralClasses K) :
    selChar (ramStab K x) ∈ ramStab K x :=
  selChar_mem (ramStab_nonempty hx)

theorem selChar_mem_ramStabW {y : WDIso K 2} (hy : y ∈ posRamImprimitiveParams K art) :
    selChar (ramStabW K art y) ∈ ramStabW K art y :=
  selChar_mem (ramStabW_nonempty hy)

/-- The glued map $x \mapsto e_{\kappa(x)}(x)$. -/
noncomputable def ramGlueFun (x : posRamDihedralClasses K) : posRamImprimitiveParams K art :=
  ⟨(E _ (selChar_mem_ramStab x.2).1 ⟨x.1, x.2, selChar_mem_ramStab x.2⟩).1,
    (E _ (selChar_mem_ramStab x.2).1 ⟨x.1, x.2, selChar_mem_ramStab x.2⟩).2.1⟩

/-- The glued map $y \mapsto e_{\kappa(y)}^{-1}(y)$. -/
noncomputable def ramGlueInv (y : posRamImprimitiveParams K art) : posRamDihedralClasses K :=
  ⟨((E _ (selChar_mem_ramStabW y.2).1).symm ⟨y.1, y.2, selChar_mem_ramStabW y.2⟩).1,
    ((E _ (selChar_mem_ramStabW y.2).1).symm ⟨y.1, y.2, selChar_mem_ramStabW y.2⟩).2.1⟩

/-- The glued map is $e_\kappa$ for each $\kappa$ equal to the chosen one. -/
theorem ramGlueFun_eq {x : IrrSmooth (GL (Fin 2) K)} (hx : x ∈ posRamDihedralClasses K)
    {κ : Kˣ →* ℂˣ} (hκ : IsRamQuadChar K κ) (hxκ : x ∈ ramDihedralClasses K κ)
    (h : κ = selChar (ramStab K x)) : (ramGlueFun E ⟨x, hx⟩).1 = (E κ hκ ⟨x, hxκ⟩).1 := by
  subst h
  rfl

/-- The glued inverse is $e_\kappa^{-1}$ for each $\kappa$ equal to the chosen one. -/
theorem ramGlueInv_eq {y : WDIso K 2} (hy : y ∈ posRamImprimitiveParams K art)
    {κ : Kˣ →* ℂˣ} (hκ : IsRamQuadChar K κ) (hyκ : y ∈ ramImprimitiveParams K art κ)
    (h : κ = selChar (ramStabW K art y)) :
    (ramGlueInv E ⟨y, hy⟩).1 = ((E κ hκ).symm ⟨y, hyκ⟩).1 := by
  subst h
  rfl

/-- The glued bijection. -/
noncomputable def ramGlueEquiv (hE : ∀ κ hκ, IsClassEquiv K art _ _ (E κ hκ)) :
    posRamDihedralClasses K ≃ posRamImprimitiveParams K art where
  toFun := ramGlueFun E
  invFun := ramGlueInv E
  left_inv := by
    rintro ⟨x, hx⟩
    have hκ := selChar_mem_ramStab hx
    have hz : (E _ hκ.1 ⟨x, hx, hκ⟩).1 ∈ posRamImprimitiveParams K art :=
      (E _ hκ.1 ⟨x, hx, hκ⟩).2.1
    apply Subtype.ext
    change (ramGlueInv E ⟨(E _ hκ.1 ⟨x, hx, hκ⟩).1, hz⟩).1 = x
    rw [ramGlueInv_eq E hz hκ.1 (E _ hκ.1 ⟨x, hx, hκ⟩).2
      (congrArg selChar (ramStabW_apply (hE _ hκ.1) _).symm)]
    simp
  right_inv := by
    rintro ⟨y, hy⟩
    have hκ := selChar_mem_ramStabW hy
    have hz : ((E _ hκ.1).symm ⟨y, hy, hκ⟩).1 ∈ posRamDihedralClasses K :=
      ((E _ hκ.1).symm ⟨y, hy, hκ⟩).2.1
    apply Subtype.ext
    change (ramGlueFun E ⟨((E _ hκ.1).symm ⟨y, hy, hκ⟩).1, hz⟩).1 = y
    rw [ramGlueFun_eq E hz hκ.1 ((E _ hκ.1).symm ⟨y, hy, hκ⟩).2
      (congrArg selChar (ramStab_symm_apply (hE _ hκ.1) _).symm)]
    simp

/-- **The glued bijection has the properties of `Langlands.LocalGL2.IsClassEquiv`.** -/
theorem isClassEquiv_ramGlueEquiv : IsClassEquiv K art _ _ (ramGlueEquiv E hE) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro π hπ ω hω ρ hρ
    have hκ := selChar_mem_ramStab hπ
    exact (hE _ hκ.1).1 π ⟨hπ, hκ⟩ ω hω ρ hρ
  · intro x hx y hy χ hχ hxy φ hφ
    have hκ := selChar_mem_ramStab hx
    have hS : ramStab K y = ramStab K x := ramStab_eq_of_isTwist _ hxy
    have hyκ : y ∈ ramDihedralClasses K (selChar (ramStab K x)) := ⟨hy, by rw [hS]; exact hκ⟩
    change WDIso.IsTwist (ramGlueFun E ⟨y, hy⟩).1 (ramGlueFun E ⟨x, hx⟩).1 φ
    rw [ramGlueFun_eq E hy hκ.1 hyκ (by rw [hS])]
    exact (hE _ hκ.1).2.1 x ⟨hx, hκ⟩ y hyκ χ hχ hxy φ hφ
  · intro x hx y hy hxy
    have hκ := selChar_mem_ramStab hx
    have hyκ : y ∈ ramDihedralClasses K (selChar (ramStab K x)) :=
      (hE _ hκ.1).2.2.2 x y ⟨hx, hκ⟩ hxy
    have hd := (hE _ hκ.1).2.2.1 x ⟨hx, hκ⟩ y hyκ hxy
    have hS : ramStab K y = ramStab K x :=
      (ramStabW_apply (hE _ hκ.1) hyκ).symm.trans
        ((ramStabW_eq_of_isDual hd).trans (ramStabW_apply (hE _ hκ.1) ⟨hx, hκ⟩))
    change WDIso.IsDual (ramGlueFun E ⟨y, hy⟩).1 (ramGlueFun E ⟨x, hx⟩).1
    rw [ramGlueFun_eq E hy hκ.1 hyκ (by rw [hS])]
    exact hd
  · intro x y hx hxy
    have hκ := selChar_mem_ramStab hx
    exact ((hE _ hκ.1).2.2.2 x y ⟨hx, hκ⟩ hxy).1

end Glue

end LocalGL2

open LocalGL2 ValuativeRel

/-- **The ramified dihedral part of the dyadic case, for one ramified quadratic character.** For each local field $K$ with $2 = 0$ in $k_K$, each local Artin map and each ramified quadratic character $\kappa$ of $K^\times$, there is a bijection with `Langlands.LocalGL2.IsClassEquiv` from the classes in `Langlands.LocalGL2.posRamDihedralClasses` fixed by $\kappa \circ \det$ to the parameters in `Langlands.LocalGL2.posRamImprimitiveParams` fixed by the character of $W_K$ that corresponds to $\kappa$. -/
def LocalLanglandsGL2DyadicRamifiedAt : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K],
    (2 : 𝓀[K]) = 0 → ∀ (art : Kˣ ≃ₜ* WeilGroup.Ab K), IsLocalArtinMap K art →
      ∀ κ : Kˣ →* ℂˣ, IsRamQuadChar K κ →
        ∃ e : ramDihedralClasses K κ ≃ ramImprimitiveParams K art κ, IsClassEquiv K art _ _ e

/-- **The ramified dihedral part from the parts for each ramified quadratic character.** The bijections for the different $\kappa$ glue by `Langlands.LocalGL2.ramGlueEquiv`. -/
theorem localLanglandsGL2DyadicRamified_of_ramifiedAt (h : LocalLanglandsGL2DyadicRamifiedAt.{u}) :
    LocalLanglandsGL2DyadicRamified.{u} := by
  intro K _ _ _ _ hp art hart
  choose E hE using h K hp art hart
  exact ⟨ramGlueEquiv E hE, isClassEquiv_ramGlueEquiv E hE⟩

end Langlands
