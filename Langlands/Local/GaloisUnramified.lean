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

end LocalGL2

end Langlands
