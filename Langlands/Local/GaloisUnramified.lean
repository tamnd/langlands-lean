/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.LocalLanglandsGL2DyadicSplit
import Langlands.Local.GaloisTameProof

/-!
# The Galois side for an unramified quadratic extension

Let $K$ be a nonarchimedean local field and let $\kappa_u$ be the unramified quadratic character $x \mapsto (-1)^{\mathrm{ord}(x)}$ of $K^\times$ (`Langlands.LocalGL2.unramQuadChar`). This file shows that the tame parameter $\sigma(L, \xi)$ of a pair with $L / K$ unramified is fixed by the twist with the character of $W_K$ that corresponds to $\kappa_u$. There is no hypothesis on the residue characteristic $p$.

## Main results

* `Langlands.LocalGL2.unramQuadChar_normUnits`: for $L / K$ unramified, $\kappa_u$ is trivial on the norms from $L^\times$.
* `Langlands.LocalGL2.twistChar_unramQuadChar`: for $L / K$ unramified, $\xi \otimes (\kappa_u)_L = \xi$.
* `Langlands.LocalGL2.unramQuadChar_ne_one`, `Langlands.LocalGL2.unramQuadChar_mul_self`: $\kappa_u \ne 1$ and $\kappa_u^2 = 1$.
* `Langlands.LocalGL2.TamePair.isTwist_param_self`: if $P = (L / K, \xi)$ has $L / K$ unramified and $\varphi$ corresponds to $\kappa_u$, then $\sigma(P) \otimes \varphi \cong \sigma(P)$.
* `Langlands.LocalGL2.TamePair.isUnramImprimitive_param`, `Langlands.LocalGL2.TamePair.isImprimitive_param`: the class of $\sigma(P)$ is unramified imprimitive and imprimitive.
* `Langlands.LocalGL2.exists_unramPair_of_isUnramImprimitive`: an irreducible parameter whose class is fixed by the twist with $\kappa_u$ is $\sigma(P)$ for a pair $P$ with $L / K$ unramified.

## Proof notes

For $y \in L^\times$ with $L / K$ unramified, $\mathrm{ord}_K(N_{L/K}(y)) = 2 \, \mathrm{ord}_L(y)$ is even, so $\kappa_u(N_{L/K}(y)) = 1$. So $\xi \otimes (\kappa_u)_L = \xi$, and the twist equivariance of the tame parameter (`Langlands.LocalGL2.tameParam_isTwist`) gives $\sigma(L, \xi) \otimes \varphi \cong \sigma(L, \xi)$. The proof for $p \ne 2$ is the same. The new part for $p = 2$ is only that it does not use the tame parametrization.
-/

universe u

namespace Langlands

namespace LocalGL2

open LocalGL1 Matrix Langlands.WeilGroup Langlands.WeilGroup.FiniteExt Langlands.LocalField ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The value of the unramified quadratic character: $\kappa_u(x) = i^{2 \, \mathrm{ord}(x)}$. -/
theorem unramQuadChar_apply (x : Kˣ) :
    unramQuadChar K x = Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * ord K (x : K)) := by
  rw [unramQuadChar, MonoidHom.mul_apply, rectUnr_apply, ← _root_.zpow_add, two_mul]

/-- The fourth power of $i$ is $1$, as a unit. -/
theorem unitI_zpow_four : Units.mk0 Complex.I Complex.I_ne_zero ^ (4 : ℤ) = 1 := by
  have hI : Units.mk0 Complex.I Complex.I_ne_zero ^ 2 = -1 := Units.ext (by simp [sq])
  rw [show (4 : ℤ) = ((2 : ℕ) : ℤ) * ((2 : ℕ) : ℤ) by norm_num, _root_.zpow_mul, zpow_natCast,
    zpow_natCast, hI]
  exact Units.ext (by simp)

/-- **The unramified quadratic character on norms.** For $L / K$ unramified, $\kappa_u(N_{L/K}(y)) = 1$ for each $y \in L^\times$, because $\mathrm{ord}_K(N_{L/K}(y)) = 2 \, \mathrm{ord}_L(y)$ is even. -/
theorem unramQuadChar_normUnits {L : IntermediateField K (AlgebraicClosure K)}
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
    (hu : IsUnramifiedExt K L) (y : Lˣ) :
    unramQuadChar K (normUnits K L y) = 1 := by
  rw [unramQuadChar_apply, rect_ord_normUnits hu,
    show 2 * (2 * ord L (y : L)) = 4 * ord L (y : L) by ring, _root_.zpow_mul,
    unitI_zpow_four, _root_.one_zpow]

/-- **The unramified twist fixes an unramified character.** For $L / K$ unramified, $\xi \otimes (\kappa_u)_L = \xi$ for each character $\xi$ of $L^\times$. -/
theorem twistChar_unramQuadChar {L : IntermediateField K (AlgebraicClosure K)}
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
    (hu : IsUnramifiedExt K L) (ξ : Lˣ →* ℂˣ) :
    twistChar K L ξ (unramQuadChar K) = ξ :=
  MonoidHom.ext fun y => by rw [twistChar_apply, unramQuadChar_normUnits hu, mul_one]

/-- The unramified quadratic character is not trivial: it is $-1$ at a uniformizer. -/
theorem unramQuadChar_ne_one : unramQuadChar K ≠ 1 := by
  intro h
  have h1 := congrArg (fun χ : Kˣ →* ℂˣ => ((χ (unif K) : ℂˣ) : ℂ)) h
  simp only [unramQuadChar_apply, ord_unif, MonoidHom.one_apply, Units.val_one] at h1
  norm_num [Units.val_zpow_eq_zpow_val] at h1

/-- The square of the unramified quadratic character is trivial. -/
theorem unramQuadChar_mul_self : unramQuadChar K * unramQuadChar K = 1 :=
  MonoidHom.ext fun x => by
    rw [MonoidHom.mul_apply, unramQuadChar_apply, ← _root_.zpow_add, MonoidHom.one_apply,
      show 2 * ord K (x : K) + 2 * ord K (x : K) = 4 * ord K (x : K) by ring, _root_.zpow_mul,
      unitI_zpow_four, _root_.one_zpow]

/-- The tame parameter depends only on the character: if $\xi = \xi'$, then $\sigma(L, \xi)$ and $\sigma(L, \xi')$ have the same class. -/
theorem mk_tameParam_congr {L : IntermediateField K (AlgebraicClosure K)}
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] {art : Lˣ ≃ₜ* WeilGroup.Ab L}
    {ξ ξ' : Lˣ →* ℂˣ} (h : ξ = ξ') (hξ : IsSmoothChar L ξ) (hξ' : IsSmoothChar L ξ') :
    WDIso.mk (tameParam art ξ hξ) = WDIso.mk (tameParam art ξ' hξ') := by
  subst h
  rfl

namespace TamePair

/-- **The parameter of an unramified pair is fixed by the unramified quadratic twist.** Let $P = (L / K, \xi)$ with $L / K$ unramified, and let $\varphi$ be a character of $W_K$ that corresponds to $\kappa_u$ under a local Artin map. Then $\sigma(P) \otimes \varphi \cong \sigma(P)$. There is no hypothesis on $p$. -/
theorem isTwist_param_self (P : TamePair K) (hu : IsUnramifiedExt K P.L)
    {art : Kˣ ≃ₜ* WeilGroup.Ab K} (hart : IsLocalArtinMap K art) {φ : WeilGroup K →* ℂˣ}
    (hφ : CharCorrespond K art (unramQuadChar K) φ) :
    WDIso.IsTwist (WDIso.mk P.param) (WDIso.mk P.param) φ := by
  obtain ⟨ρ, ρ', h1, h2, h3, h4⟩ := tameParam_isTwist (artinCompat_holds K P.L).2.1 hart
    (isLocalArtinMap_artOf P.L) P.adm.smooth isSmoothChar_unramQuadChar hφ
  exact ⟨ρ, ρ', h1, h2.trans (mk_tameParam_congr (twistChar_unramQuadChar hu P.ξ) _ _), h3, h4⟩

/-- **The parameter of an unramified pair is unramified imprimitive.** For $P = (L / K, \xi)$ with $L / K$ unramified, the class of $\sigma(P)$ is fixed by the twist with $\kappa_u \circ \mathrm{art}_K^{-1}$. -/
theorem isUnramImprimitive_param (P : TamePair K) (hu : IsUnramifiedExt K P.L)
    {art : Kˣ ≃ₜ* WeilGroup.Ab K} (hart : IsLocalArtinMap K art) :
    IsUnramImprimitive art (WDIso.mk P.param) :=
  ⟨weilChar K art (unramQuadChar K), charCorrespond_weilChar K art _,
    P.isTwist_param_self hu hart (charCorrespond_weilChar K art _)⟩

/-- **The parameter of an unramified pair is imprimitive.** The character $\kappa_u \circ \mathrm{art}_K^{-1}$ of $W_K$ has open kernel, is not trivial, has trivial square, and fixes the class of $\sigma(P)$. -/
theorem isImprimitive_param (P : TamePair K) (hu : IsUnramifiedExt K P.L)
    {art : Kˣ ≃ₜ* WeilGroup.Ab K} (hart : IsLocalArtinMap K art) :
    IsImprimitive (WDIso.mk P.param) := by
  refine ⟨weilChar K art (unramQuadChar K), isOpen_ker_weilChar art isSmoothChar_unramQuadChar,
    fun h => unramQuadChar_ne_one (K := K) (MonoidHom.ext fun x => ?_), MonoidHom.ext fun w => ?_,
    P.isTwist_param_self hu hart (charCorrespond_weilChar K art _)⟩
  · obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (art x)
    rw [charCorrespond_weilChar K art _ x w hw, h, MonoidHom.one_apply, MonoidHom.one_apply]
  · rw [MonoidHom.mul_apply, weilChar_apply, ← MonoidHom.mul_apply, unramQuadChar_mul_self,
      MonoidHom.one_apply, MonoidHom.one_apply]

end TamePair

/-- If $W_L = W_{L'}$ and $L' / K$ is unramified, then $L / K$ is unramified. -/
theorem isUnramifiedExt_of_restrictSubgroup_eq {L L' : IntermediateField K (AlgebraicClosure K)}
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
    [Algebra.IsQuadraticExtension K L'] [Algebra.IsSeparable K L']
    (h : restrictSubgroup K L = restrictSubgroup K L') (hu : IsUnramifiedExt K L') :
    IsUnramifiedExt K L := by
  obtain rfl := eq_of_restrictSubgroup_eq h
  exact hu

/-- Let $L / K$ be the unramified quadratic extension and let $\varphi$ correspond to $\kappa_u$. Then $\varphi$ is the sign character of $W_K / W_L$. -/
theorem eq_signChar_of_charCorrespond {L : IntermediateField K (AlgebraicClosure K)}
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
    (hu : IsUnramifiedExt K L) {art : Kˣ ≃ₜ* WeilGroup.Ab K}
    (hart : IsLocalArtinMap K art) {φ : WeilGroup K →* ℂˣ}
    (hφ : CharCorrespond K art (unramQuadChar K) φ) (w : WeilGroup K) :
    φ w = signChar (index_restrictSubgroup_quad (F := K) (L := L)) w := by
  have hw : (QuotientGroup.mk w : WeilGroup.Ab K) = art (art.symm (QuotientGroup.mk w)) :=
    (art.apply_symm_apply _).symm
  rw [← hφ _ w hw, ← quadChar_eq_signChar hw, quadChar_eq_rectUnr_sq hu hart, unramQuadChar,
    MonoidHom.mul_apply, sq]

/-- **Clifford theory for the unramified quadratic twist.** Let $\rho$ be an irreducible Weil-Deligne representation of dimension $2$ whose class is fixed by the twist with $\kappa_u \circ \mathrm{art}_K^{-1}$. Then $\rho \cong \sigma(P)$ for a pair $P = (L / K, \xi)$ with $L / K$ unramified. There is no hypothesis on $p$.

The proof: a matrix $g$ with $g \rho(w) g^{-1} = \varphi(w) \rho(w)$ is not scalar, because $\varphi \ne 1$. The group $W_L$ of the unramified quadratic extension $L$ is the kernel of $\varphi$, so $\rho(W_L)$ commutes with $g$ and stabilizes an eigenline of $g$. This line is not stable under $W_K$, so its stabilizer is $W_L$, and the Clifford theorem `Langlands.LocalGL2.exists_tamePair_of_line_stab` gives the pair. -/
theorem exists_unramPair_of_isUnramImprimitive {art : Kˣ ≃ₜ* WeilGroup.Ab K}
    (hart : IsLocalArtinMap K art) (ρ : WeilDeligneRep K 2) (hρ : ρ.IsIrreducible)
    (h : IsUnramImprimitive art (WDIso.mk ρ)) :
    ∃ P : TamePair K, IsUnramifiedExt K P.L ∧ ρ.Iso P.param := by
  obtain ⟨φ, hφ, ρ₁, ρ₂, h1, h2, hr, -⟩ := h
  have hρ₁ : ρ.Iso ρ₁ := Quotient.exact h1.symm
  obtain ⟨g, hg, -⟩ : ρ₁.Iso ρ₂ := Quotient.exact (h1.trans h2.symm)
  have hirr : IsIrreducibleRep ρ₁.r := by
    obtain ⟨g', hg', -⟩ := hρ₁
    exact isIrreducibleRep_of_repIso ⟨g', hg'⟩ (WeilDeligneRep.N_eq_zero_and_of_isIrreducible ρ hρ).2
  have key : ∀ w, (φ w : ℂ) • ((ρ₁.r w : Matrix (Fin 2) (Fin 2) ℂ) * g) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * ρ₁.r w := by
    intro w
    have e : ρ₂.r w * g = g * ρ₁.r w := by rw [hg w, inv_mul_cancel_right]
    have e' := congrArg (fun M : GL (Fin 2) ℂ => (M : Matrix (Fin 2) (Fin 2) ℂ)) e
    simp only [Units.val_mul, hr w, smul_mul_assoc] at e'
    exact e'
  obtain ⟨L, _, _, hu⟩ := exists_isUnramifiedExt (K := K)
  set H := restrictSubgroup K L with hHdef
  have hH : H.index = 2 := index_restrictSubgroup_quad
  have hs : outElt K L ∉ H := outElt_notMem
  have hφH : ∀ x ∈ H, φ x = 1 := fun x hx => by
    rw [eq_signChar_of_charCorrespond hu hart hφ, ← MonoidHom.mem_ker, ker_signChar]
    exact hx
  have hφs : (φ (outElt K L) : ℂ) = -1 := by
    rw [eq_signChar_of_charCorrespond hu hart hφ]
    simp [signChar, show outElt K L ∉ restrictSubgroup K L from hs]
  have hgns : ¬ IsScalarMat (g : Matrix (Fin 2) (Fin 2) ℂ) := by
    rintro ⟨c, hc⟩
    set y : Fin 2 → ℂ := Pi.single 0 1
    have hy : y ≠ 0 := by simp [y]
    have hz := mulVec_ne_zero (ρ₁.r (outElt K L)) hy
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply mulVec_ne_zero g hy
      rw [hc, zero_smul]
    have e := congrArg (fun M => M *ᵥ y) (key (outElt K L))
    simp only [smul_mulVec, ← mulVec_mulVec, hc, mulVec_smul, smul_smul, hφs] at e
    have e2 := smul_left_injective ℂ hz e
    exact hc0 (by linear_combination (-1 / 2 : ℂ) * e2)
  obtain ⟨v, hv, a, ha⟩ := exists_eigen (g : Matrix (Fin 2) (Fin 2) ℂ)
  have hHle : H ≤ lineStab ρ₁.r hv := fun x hx =>
    mem_lineStab_of_commute_mat ρ₁.r hv hgns ha (by simpa [hφH x hx] using key x)
  obtain ⟨t, ht⟩ := exists_notMem_lineStab hirr hv
  have hstab : lineStab ρ₁.r hv = H := lineStab_eq_of_le ρ₁.r hv hH hHle ht
  obtain ⟨n₀, hn₀, hns⟩ : ∃ n₀ ∈ H, ¬ IsScalarMat (ρ₁.r n₀ : Matrix (Fin 2) (Fin 2) ℂ) := by
    by_contra hall
    push Not at hall
    obtain ⟨u, hu0, b, hb⟩ := exists_eigen (ρ₁.r (outElt K L) : Matrix (Fin 2) (Fin 2) ℂ)
    obtain ⟨w, hw⟩ := exists_notMem_lineStab hirr hu0
    apply hw
    by_cases hwH : w ∈ H
    · exact mem_lineStab_of_isScalarMat _ hu0 (hall w hwH)
    · have h3 := Subgroup.mul_mem _ (show outElt K L ∈ lineStab ρ₁.r hu0 from ⟨b, hb⟩)
        (mem_lineStab_of_isScalarMat _ hu0 (hall _ ((s_inv_mul_mem_iff hH hs w).2 hwH)))
      rwa [mul_inv_cancel_left] at h3
  have : H.Normal := Subgroup.normal_of_index_eq_two hH
  obtain ⟨P, hPL, hP⟩ := exists_tamePair_of_line_stab (galoisTameInputs_holds K) ρ₁ hirr hv
    (fun x hx => hHle hx) hn₀ hns fun L' _ _ hL' _ _ _ =>
      isUnramifiedExt_of_restrictSubgroup_eq (hL'.trans hstab) hu
  exact ⟨P, isUnramifiedExt_of_restrictSubgroup_eq (hPL.trans hstab) hu,
    (WeilDeligneRep.setoid (K := K) (m := 2)).trans hρ₁ (hP _ (isLocalArtinMap_artOf P.L))⟩

end LocalGL2

end Langlands
