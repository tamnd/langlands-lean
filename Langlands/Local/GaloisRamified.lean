/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.DyadicRamGlue
import Langlands.Local.GaloisUnramified
import Langlands.Local.MinimalPairs
import Langlands.Local.StrataField

/-!
# Clifford theory for any quadratic character of $W_K$

Let $\varphi$ be a quadratic character of $W_K$ with open kernel, and let $\rho$ be an irreducible two-dimensional Weil-Deligne representation with $\rho \otimes \varphi \cong \rho$. Let $L / K$ be the quadratic extension with $W_L = \ker \varphi$. Then $\rho \cong \sigma(L, \xi)$ for an admissible pair $(L, \xi)$ (`Langlands.LocalGL2.exists_tamePair_of_isTwist_self`). This is the Galois side of Bushnell and Henniart, 41.3, for each $\varphi$.

`Langlands.LocalGL2.exists_unramPair_of_isUnramImprimitive` is the case where $L / K$ is unramified. Here $L / K$ may be ramified, and then the residue characteristic must be $2$.

## Main results

* `Langlands.LocalGL2.index_ker_eq_two`: the kernel of a nontrivial quadratic character has index $2$.
* `Langlands.LocalGL2.galConjUnits_div_mem_unitFilt_one`: if $L / K$ is totally ramified and the residue characteristic is $2$, then $\sigma(x) / x \in U^1_L$ for each $x \in L^\times$.
* `Langlands.LocalGL2.comp_galConjUnits_eq_of_unitFilt_one`: in that case, a character $\xi$ of $L^\times$ whose restriction to $U^1_L$ factors through $N_{L/K}$ has $\xi \circ \sigma = \xi$.
* `Langlands.LocalGL2.exists_tamePair_of_isTwist_self`: the Clifford theorem above, when $2 = 0$ in $k_K$.
* `Langlands.LocalGL2.TamePair.isTwist_param_self_of_le`: $\sigma(L, \xi) \otimes \varphi \cong \sigma(L, \xi)$ if $W_L \le \ker \varphi$, for each $p$.
* `Langlands.LocalGL2.TamePair.mk_param_eq_iff_of_restrictSubgroup_eq`: for two pairs with the same field, $\sigma(P) \cong \sigma(Q)$ if and only if $P \cong Q$, for each $p$.
* `Langlands.LocalGL2.mem_ramImprimitiveParams_iff`: at $p = 2$, the parameters fixed by the character $\varphi_\kappa$ of a ramified quadratic character $\kappa$ are the $\sigma(P)$ with $W_L = \ker \varphi_\kappa$ that are not unramified imprimitive.
* `Langlands.LocalGL2.not_isUnramifiedExt_of_restrictSubgroup_eq`: the field $L$ with $W_L = \ker \varphi_\kappa$ is ramified over $K$.

## Proof notes

The argument for `exists_unramPair_of_isUnramImprimitive` works for each $\varphi$. A matrix $g$ with $g \rho(w) g^{-1} = \varphi(w) \rho(w)$ is not scalar. $W_L = \ker \varphi$ commutes with $g$ and so stabilizes an eigenline of $g$. The stabilizer of this line is $W_L$, and the Clifford theorem `Langlands.LocalGL2.exists_tamePair_of_line_stab` gives a pair $(L, \xi)$.

That theorem asks for the last condition of admissibility. Suppose $\xi$ on $U^1_L$ factors through $N_{L/K}$. If $L / K$ is totally ramified with residue characteristic $2$, then $\sigma(x) / x \in U^1_L$ for each $x$, so $\xi \circ \sigma = \xi$. Then $\rho$ would not be irreducible. So $L / K$ is unramified.

The proof that $t = \sigma(x) / x$ is in $U^1_L$ goes as follows. $t$ is a unit, and $\sigma(t) = t^{-1}$. Since $k_L = k_K$, $\sigma(t) \equiv t$ modulo $\mathfrak{p}_L$. Then $1 - t^2 \in \mathfrak{p}_L$. Also $2 \in \mathfrak{p}_L$, so $(1 - t)^2 = (1 - t^2) - 2 (1 - t) \in \mathfrak{p}_L$, and $t \equiv 1$.

## References

* [C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*][bushnell-henniart-2006], §41.
-/

universe u v

namespace Langlands

namespace LocalGL2

open LocalGL1 Matrix Langlands.WeilGroup Langlands.WeilGroup.FiniteExt Langlands.LocalField ValuativeRel

section Wild

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

/-- If $E / F$ is totally ramified, then $\sigma$ acts trivially on $k_E$: $\sigma(w) - w \in \mathfrak{p}_E$ for each $w \in \mathcal{O}_E$. -/
theorem galConj_sub_mem_ordBall_one (hr : IsTotallyRamifiedExt F E) {w : E}
    (hw : w ∈ ordBall E 0) : galConj F E w - w ∈ ordBall E 1 := by
  obtain ⟨c, -, hc⟩ := exists_sub_mem_ordBall_one hr hw
  have h1 : galConj F E (w - algebraMap F E c) ∈ ordBall E 1 :=
    (map_mem_ordBall_iff (galConj F E) _ _).2 hc
  rw [map_sub, AlgEquiv.commutes] at h1
  have h2 := add_mem_ordBall h1 (neg_mem_ordBall hc)
  have he : galConj F E w - algebraMap F E c + -(w - algebraMap F E c) = galConj F E w - w := by
    ring
  rwa [he] at h2

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
/-- If $2 = 0$ in $k_F$, then $2 \in \mathfrak{p}_E$. -/
theorem two_mem_ordBall_one (h2 : (2 : 𝓀[F]) = 0) : (2 : E) ∈ ordBall E 1 := by
  have hO : ((2 : 𝒪[F]) : F) = 2 := by
    change 𝒪[F].subtype 2 = 2
    exact map_ofNat _ 2
  have hm : (2 : 𝒪[F]) ∈ 𝓂[F] := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_ofNat]
    exact h2
  have hF : (2 : F) ∈ ordBall F 1 := by
    rw [← hO, mem_ordBall_one_iff]
    exact hm
  have hE := algebraMap_mem_ordBall (E := E) hF
  rw [map_ofNat, mul_one] at hE
  exact ordBall_anti (by have := ramIdx_pos (F := F) (E := E); omega) hE

/-- **$\sigma$ is wild in the dyadic ramified case.** If $E / F$ is totally ramified and $2 = 0$ in $k_F$, then $\sigma(x) / x \in U^1_E$ for each $x \in E^\times$. -/
theorem galConjUnits_div_mem_unitFilt_one (hr : IsTotallyRamifiedExt F E) (h2 : (2 : 𝓀[F]) = 0)
    (x : Eˣ) : galConjUnits F E x / x ∈ unitFilt E 1 := by
  set t : Eˣ := galConjUnits F E x / x with ht
  have ht0 : ord E (t : E) = 0 := by
    rw [ht, Units.val_div_eq_div_val, val_unitsMap, div_eq_mul_inv,
      ord_mul (by simp) (inv_ne_zero x.ne_zero), ord_inv x.ne_zero, ord_map]
    ring
  have hσt : galConj F E (t : E) = (t : E)⁻¹ := by
    rw [ht, Units.val_div_eq_div_val, val_unitsMap, map_div₀, galConj_galConj, inv_div]
  have htO : (t : E) ∈ ordBall E 0 := mem_ordBall_of_le t.ne_zero ht0.ge
  have h1 := galConj_sub_mem_ordBall_one hr htO
  rw [hσt] at h1
  have h3 := mul_mem_ordBall_add htO h1
  rw [zero_add] at h3
  have hs0 : (1 : E) - t ∈ ordBall E 0 := by
    have := neg_mem_ordBall (sub_one_mem_ordBall_zero t.ne_zero ht0)
    rwa [neg_sub] at this
  have h4 := mul_mem_ordBall_add (two_mem_ordBall_one (E := E) h2) hs0
  rw [add_zero] at h4
  have h5 := neg_mem_ordBall (add_mem_ordBall h3 (neg_mem_ordBall h4))
  have he : -((t : E) * ((t : E)⁻¹ - t) + -(2 * (1 - t))) = (1 - t) * (1 - t) := by
    field_simp
    ring
  rw [he] at h5
  have h6 : (1 : E) - t ∈ ordBall E 1 := by
    by_cases h0 : (1 : E) - t = 0
    · rw [h0]
      exact zero_mem_ordBall _
    have := (mem_ordBall_of_ne_zero (mul_ne_zero h0 h0)).1 h5
    rw [ord_mul h0 h0] at this
    exact mem_ordBall_of_le h0 (by omega)
  refine ⟨ht0, ?_⟩
  have := neg_mem_ordBall h6
  rwa [neg_sub] at this

/-- **Characters with a norm on $U^1$ in the dyadic ramified case.** If $E / F$ is totally ramified, $2 = 0$ in $k_F$, and $\xi$ on $U^1_E$ factors through $N_{E/F}$, then $\xi \circ \sigma = \xi$. -/
theorem comp_galConjUnits_eq_of_unitFilt_one (hr : IsTotallyRamifiedExt F E)
    (h2 : (2 : 𝓀[F]) = 0) {ξ : Eˣ →* ℂˣ}
    (h : ∃ φ : Fˣ →* ℂˣ, ∀ u ∈ unitFilt E 1, ξ u = φ (normUnits F E u)) :
    ξ.comp (galConjUnits F E) = ξ := by
  obtain ⟨φ, hφ⟩ := h
  ext1 x
  have h1 := hφ _ (galConjUnits_div_mem_unitFilt_one hr h2 x)
  have hN : normUnits F E (galConjUnits F E x) = normUnits F E x :=
    congrArg (fun f => f x) (normUnits_comp_galConjUnits (F := F) (E := E))
  rw [map_div, map_div, hN, div_self', map_one, div_eq_one] at h1
  exact h1

end Wild

section Clifford

/-- A unit $z$ of $\mathbb{C}$ with $z^2 = 1$ is $1$ or $-1$. -/
theorem eq_one_or_eq_neg_one_of_mul_self {z : ℂˣ} (h : z * z = 1) : z = 1 ∨ z = -1 := by
  have h' : (z : ℂ) * z = 1 := by rw [← Units.val_mul, h, Units.val_one]
  rcases mul_self_eq_one_iff.1 h' with h1 | h1
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext (by rw [h1, Units.val_neg, Units.val_one]))

/-- The kernel of a nontrivial quadratic character has index $2$. -/
theorem index_ker_eq_two {W : Type*} [Group W] {φ : W →* ℂˣ} (h1 : φ ≠ 1) (h2 : φ * φ = 1) :
    φ.ker.index = 2 := by
  have hsq : ∀ w, φ w = 1 ∨ φ w = -1 := fun w =>
    eq_one_or_eq_neg_one_of_mul_self (by
      have := congrArg (fun f : W →* ℂˣ => f w) h2
      simpa using this)
  obtain ⟨a, ha⟩ : ∃ a, φ a ≠ 1 := by
    by_contra h
    push Not at h
    exact h1 (MonoidHom.ext fun w => by rw [h w, MonoidHom.one_apply])
  have hamin : φ a = -1 := (hsq a).resolve_left ha
  have hne : (-1 : ℂˣ) ≠ 1 := fun h => by
    have := congrArg Units.val h
    norm_num at this
  rw [Subgroup.index_eq_two_iff]
  refine ⟨a, fun b => ?_⟩
  simp only [MonoidHom.mem_ker, map_mul, hamin]
  rcases hsq b with hb | hb <;> rw [hb] <;> simp [hne]

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Clifford theory for a quadratic character of $W_K$, at $p = 2$** (Bushnell and Henniart, 41.3). Let $2 = 0$ in $k_K$. Let $\varphi$ be a nontrivial quadratic character of $W_K$ with open kernel, and let $\rho$ be an irreducible two-dimensional Weil-Deligne representation with $\rho \otimes \varphi \cong \rho$. Then $\rho \cong \sigma(P)$ for an admissible pair $P = (L, \xi)$ with $W_L = \ker \varphi$. -/
theorem exists_tamePair_of_isTwist_self (h2 : (2 : 𝓀[K]) = 0) (ρ : WeilDeligneRep K 2)
    (hρ : ρ.IsIrreducible) {φ : WeilGroup K →* ℂˣ} (hφo : IsOpen (φ.ker : Set (WeilGroup K)))
    (hφ1 : φ ≠ 1) (hφ2 : φ * φ = 1) (ht : WDIso.IsTwist (WDIso.mk ρ) (WDIso.mk ρ) φ) :
    ∃ P : TamePair K, restrictSubgroup K P.L = φ.ker ∧ ρ.Iso P.param := by
  obtain ⟨ρ₁, ρ₂, h1, h2', hr, -⟩ := ht
  have hρ₁ : ρ.Iso ρ₁ := Quotient.exact h1.symm
  obtain ⟨g, hg, -⟩ : ρ₁.Iso ρ₂ := Quotient.exact (h1.trans h2'.symm)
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
  obtain ⟨L, _, _, hL⟩ := openIndexTwoQuad_holds K _ hφo (index_ker_eq_two hφ1 hφ2)
  set H := restrictSubgroup K L with hHdef
  have hH : H.index = 2 := index_restrictSubgroup_quad
  have hs : outElt K L ∉ H := outElt_notMem
  have hφH : ∀ x ∈ H, φ x = 1 := fun x hx => by
    rw [hL] at hx
    exact hx
  have hφs : (φ (outElt K L) : ℂ) = -1 := by
    have hne : φ (outElt K L) ≠ 1 := fun h => hs (by rw [hL]; exact h)
    have hsq : φ (outElt K L) * φ (outElt K L) = 1 := by
      have := congrArg (fun f : WeilGroup K →* ℂˣ => f (outElt K L)) hφ2
      simpa using this
    rw [(eq_one_or_eq_neg_one_of_mul_self hsq).resolve_left hne, Units.val_neg, Units.val_one]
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
  have hU : ∀ (L' : IntermediateField K (AlgebraicClosure K)) [Algebra.IsQuadraticExtension K L']
      [Algebra.IsSeparable K L'], restrictSubgroup K L' = lineStab ρ₁.r hv → ∀ ξ : L'ˣ →* ℂˣ,
      (∀ h : restrictSubgroup K L',
        (ρ₁.r h : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = (charW (artOf L') ξ h : ℂ) • v) →
      (∃ φ : Kˣ →* ℂˣ, ∀ u ∈ unitFilt L' 1, ξ u = φ (normUnits K L' u)) →
        IsUnramifiedExt K L' := by
    intro L' _ _ hL' ξ hξv hfac
    by_contra hu
    have hr := isTotallyRamifiedExt_of_not_isUnramifiedExt hu
    have hn₀L : n₀ ∈ restrictSubgroup K L' := by
      rw [hL', hstab]
      exact hn₀
    have hs' : outElt K L' ∉ lineStab ρ₁.r hv := by
      rw [← hL']
      exact outElt_notMem
    have hm := conj_mem index_restrictSubgroup_quad (outElt K L') hn₀L
    have hσ := comp_galConjUnits_eq_of_unitFilt_one hr h2 hfac
    have hconj := congrArg (fun f => f ⟨n₀, hn₀L⟩)
      (conjChar_charW (artinConjCompat_holds K L') (isLocalArtinMap_artOf L') outElt_notMem ξ)
    simp only [conjChar_apply, hσ] at hconj
    exact eigen_conj_ne ρ₁.r hv hns hs' (hξv ⟨n₀, hn₀L⟩) (hξv ⟨_, hm⟩) (congrArg Units.val hconj)
  obtain ⟨P, hPL, hP⟩ := exists_tamePair_of_line_stab (galoisTameInputs_holds K) ρ₁ hirr hv
    (fun x hx => hHle hx) hn₀ hns hU
  exact ⟨P, hPL.trans (hstab.trans hL),
    (WeilDeligneRep.setoid (K := K) (m := 2)).trans hρ₁ (hP _ (isLocalArtinMap_artOf P.L))⟩

end Clifford

section Params

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **A character trivial on $W_L$ is trivial on the norms from $L$.** Let $\chi$ correspond to $\varphi$ through a local Artin map. If $W_L \le \ker \varphi$, then $\chi(N_{L/K}(y)) = 1$ for each $y \in L^\times$. -/
theorem charCorrespond_normUnits_eq_one {L : IntermediateField K (AlgebraicClosure K)}
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] {art : Kˣ ≃ₜ* WeilGroup.Ab K}
    (hart : IsLocalArtinMap K art) {χ : Kˣ →* ℂˣ} {φ : WeilGroup K →* ℂˣ}
    (hφ : CharCorrespond K art χ φ) (hL : restrictSubgroup K L ≤ φ.ker) (y : Lˣ) :
    χ (normUnits K L y) = 1 := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (artOf L y)
  rw [hφ _ _ (artinNormCompat_holds K L art hart (artOf L) (isLocalArtinMap_artOf L) y w hw)]
  exact hL (weilHom_mem K L w)

/-- **The twist by a character trivial on $W_L$ fixes each character of $L^\times$.** -/
theorem twistChar_eq_self_of_le {L : IntermediateField K (AlgebraicClosure K)}
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] {art : Kˣ ≃ₜ* WeilGroup.Ab K}
    (hart : IsLocalArtinMap K art) {χ : Kˣ →* ℂˣ} {φ : WeilGroup K →* ℂˣ}
    (hφ : CharCorrespond K art χ φ) (hL : restrictSubgroup K L ≤ φ.ker) (ξ : Lˣ →* ℂˣ) :
    twistChar K L ξ χ = ξ :=
  MonoidHom.ext fun y => by
    rw [twistChar_apply, charCorrespond_normUnits_eq_one hart hφ hL, mul_one]

/-- A character of $W_K$ that corresponds to a quadratic character is quadratic. -/
theorem mul_self_of_charCorrespond {art : Kˣ ≃ₜ* WeilGroup.Ab K} {χ : Kˣ →* ℂˣ}
    {φ : WeilGroup K →* ℂˣ} (hφ : CharCorrespond K art χ φ) (h : χ * χ = 1) : φ * φ = 1 :=
  MonoidHom.ext fun w => by
    rw [MonoidHom.mul_apply, ← hφ (art.symm (QuotientGroup.mk w)) w (by simp), ← MonoidHom.mul_apply,
      h, MonoidHom.one_apply, MonoidHom.one_apply]

/-- A character of $W_K$ that corresponds to a nontrivial character is nontrivial. -/
theorem ne_one_of_charCorrespond {art : Kˣ ≃ₜ* WeilGroup.Ab K} {χ : Kˣ →* ℂˣ}
    {φ : WeilGroup K →* ℂˣ} (hφ : CharCorrespond K art χ φ) (h : χ ≠ 1) : φ ≠ 1 := by
  rintro rfl
  apply h
  refine MonoidHom.ext fun x => ?_
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (art x)
  simp [hφ x w hw]

namespace TamePair

/-- **The parameter of a pair is fixed by a character trivial on $W_L$.** Let $P = (L / K, \xi)$ and let $\varphi$ correspond to a smooth character $\chi$. If $W_L \le \ker \varphi$, then $\sigma(P) \otimes \varphi \cong \sigma(P)$. There is no hypothesis on $p$. -/
theorem isTwist_param_self_of_le (P : TamePair K) {art : Kˣ ≃ₜ* WeilGroup.Ab K}
    (hart : IsLocalArtinMap K art) {χ : Kˣ →* ℂˣ} (hχ : IsSmoothChar K χ)
    {φ : WeilGroup K →* ℂˣ} (hφ : CharCorrespond K art χ φ)
    (hL : restrictSubgroup K P.L ≤ φ.ker) :
    WDIso.IsTwist (WDIso.mk P.param) (WDIso.mk P.param) φ := by
  obtain ⟨ρ, ρ', h1, h2, h3, h4⟩ := tameParam_isTwist (artinCompat_holds K P.L).2.1 hart
    (isLocalArtinMap_artOf P.L) P.adm.smooth hχ hφ
  exact ⟨ρ, ρ', h1, h2.trans (mk_tameParam_congr (twistChar_eq_self_of_le hart hφ hL P.ξ) _ _),
    h3, h4⟩

/-- **The parameter determines a pair with a given field** (Bushnell and Henniart, 34.1). Let $P$ and $Q$ be admissible pairs with $W_{L_P} = W_{L_Q}$. Then $\sigma(P) \cong \sigma(Q)$ if and only if $P$ and $Q$ are $K$-isomorphic. There is no hypothesis on $p$ and none on the fields. -/
theorem mk_param_eq_iff_of_restrictSubgroup_eq {P Q : TamePair K}
    (hPQ : restrictSubgroup K P.L = restrictSubgroup K Q.L) :
    WDIso.mk P.param = WDIso.mk Q.param ↔ P.Iso Q := by
  rcases P with ⟨L, ξ, hξ⟩
  rcases Q with ⟨L', ξ', hξ'⟩
  have hL : L = L' := eq_of_restrictSubgroup_eq hPQ
  subst hL
  constructor
  · intro h
    exact exists_algEquiv_of_tameParam_iso (artinConjCompat_holds K L) (isLocalArtinMap_artOf L)
      hξ.smooth hξ'.smooth (Quotient.exact h)
  · rintro ⟨j, hj⟩
    exact Quotient.sound (tameParam_iso (artinConjCompat_holds K L) (isLocalArtinMap_artOf L)
      hξ.smooth hξ'.smooth j hj)

/-- **The parameter of a pair with $W_L = \ker \varphi_\kappa$.** Let $\kappa$ be a ramified quadratic character and let $P = (L / K, \xi)$ with $W_L$ the kernel of the character of $W_K$ that corresponds to $\kappa$. If $\sigma(P)$ is not unramified imprimitive, then its class is in `Langlands.LocalGL2.ramImprimitiveParams`. There is no hypothesis on $p$. -/
theorem param_mem_ramImprimitiveParams {art : Kˣ ≃ₜ* WeilGroup.Ab K} (hart : IsLocalArtinMap K art)
    {κ : Kˣ →* ℂˣ} (hκ : IsRamQuadChar K κ) (P : TamePair K)
    (hL : restrictSubgroup K P.L = (weilChar K art κ).ker)
    (hu : ¬ IsUnramImprimitive art (WDIso.mk P.param)) :
    WDIso.mk P.param ∈ ramImprimitiveParams K art κ := by
  have hφ := charCorrespond_weilChar K art κ
  have ht := P.isTwist_param_self_of_le hart hκ.1 hφ hL.le
  refine ⟨⟨⟨⟨⟨P.param, rfl, isIrreducible_tameParam (artinCompat_holds K P.L).1
    (isLocalArtinMap_artOf P.L) P.adm⟩, ?_⟩, weilChar K art κ, isOpen_ker_weilChar art hκ.1,
    ne_one_of_charCorrespond hφ hκ.2.1, mul_self_of_charCorrespond hφ hκ.2.2.1, ht⟩, hu⟩,
    hκ, weilChar K art κ, hφ, ht⟩
  rintro ⟨Q, hQ, hQP⟩
  exact hu (hQP ▸ Q.isUnramImprimitive_param hQ.1 hart)

end TamePair

/-- **The parameters fixed by a ramified quadratic character, at $p = 2$** (Bushnell and Henniart, 41.3). Let $2 = 0$ in $k_K$ and let $\kappa$ be a ramified quadratic character of $K^\times$. Each class in `Langlands.LocalGL2.ramImprimitiveParams` is $\sigma(P)$ for a pair $P = (L / K, \xi)$ with $W_L$ the kernel of the character of $W_K$ that corresponds to $\kappa$. -/
theorem exists_tamePair_of_mem_ramImprimitiveParams (h2 : (2 : 𝓀[K]) = 0)
    {art : Kˣ ≃ₜ* WeilGroup.Ab K} {κ : Kˣ →* ℂˣ} {y : WDIso K 2}
    (hy : y ∈ ramImprimitiveParams K art κ) :
    ∃ P : TamePair K, restrictSubgroup K P.L = (weilChar K art κ).ker ∧ WDIso.mk P.param = y := by
  obtain ⟨⟨⟨⟨⟨ρ, rfl, hirr⟩, -⟩, -⟩, -⟩, hκ, φ, hφ, ht⟩ := hy
  obtain rfl := eq_weilChar_of_charCorrespond art hφ
  obtain ⟨P, hPL, e⟩ := exists_tamePair_of_isTwist_self h2 ρ hirr (isOpen_ker_weilChar art hκ.1)
    (ne_one_of_charCorrespond hφ hκ.2.1) (mul_self_of_charCorrespond hφ hκ.2.2.1) ht
  exact ⟨P, hPL, (Quotient.sound e).symm⟩

/-- **The parameters fixed by a ramified quadratic character, as pairs.** At $p = 2$, a class $y$ is in `Langlands.LocalGL2.ramImprimitiveParams` if and only if $y = \sigma(P)$ for a pair $P$ with $W_L = \ker \varphi_\kappa$ such that $\sigma(P)$ is not unramified imprimitive. -/
theorem mem_ramImprimitiveParams_iff (h2 : (2 : 𝓀[K]) = 0) {art : Kˣ ≃ₜ* WeilGroup.Ab K}
    (hart : IsLocalArtinMap K art) {κ : Kˣ →* ℂˣ} (hκ : IsRamQuadChar K κ) (y : WDIso K 2) :
    y ∈ ramImprimitiveParams K art κ ↔ ∃ P : TamePair K,
      restrictSubgroup K P.L = (weilChar K art κ).ker ∧
        ¬ IsUnramImprimitive art (WDIso.mk P.param) ∧ WDIso.mk P.param = y := by
  constructor
  · intro hy
    obtain ⟨P, hPL, rfl⟩ := exists_tamePair_of_mem_ramImprimitiveParams h2 hy
    exact ⟨P, hPL, hy.1.2, rfl⟩
  · rintro ⟨P, hPL, hu, rfl⟩
    exact P.param_mem_ramImprimitiveParams hart hκ hPL hu

/-- **The field of a ramified quadratic character is ramified.** If $W_L$ is the kernel of the character of $W_K$ that corresponds to a ramified quadratic character, then $L / K$ is not unramified. -/
theorem not_isUnramifiedExt_of_restrictSubgroup_eq {L : IntermediateField K (AlgebraicClosure K)}
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] {art : Kˣ ≃ₜ* WeilGroup.Ab K}
    (hart : IsLocalArtinMap K art) {κ : Kˣ →* ℂˣ} (hκ : IsRamQuadChar K κ)
    (hL : restrictSubgroup K L = (weilChar K art κ).ker) : ¬ IsUnramifiedExt K L := by
  intro hu
  apply hκ.2.2.2
  have hφ := charCorrespond_weilChar K art κ
  have hsq := mul_self_of_charCorrespond hφ hκ.2.2.1
  refine MonoidHom.ext fun x => ?_
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (art x)
  rw [hφ x w hw, charCorrespond_weilChar K art (unramQuadChar K) x w hw,
    eq_signChar_of_charCorrespond hu hart (charCorrespond_weilChar K art _)]
  by_cases hwL : w ∈ restrictSubgroup K L
  · have h1 : weilChar K art κ w = 1 := by rw [hL] at hwL; exact hwL
    simp [signChar, hwL, h1]
  · have hne : weilChar K art κ w ≠ 1 := fun h => hwL (by rw [hL]; exact h)
    have hw2 : weilChar K art κ w * weilChar K art κ w = 1 := by
      simpa using congrArg (fun f : WeilGroup K →* ℂˣ => f w) hsq
    rw [(eq_one_or_eq_neg_one_of_mul_self hw2).resolve_left hne]
    simp [signChar, hwL]

end Params

end LocalGL2

end Langlands
