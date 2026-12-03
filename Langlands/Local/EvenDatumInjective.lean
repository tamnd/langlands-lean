/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.EvenDatumTame
import Langlands.Local.TypeNormalizerProps

/-!
# Injectivity on the pairs of even level

Let $p \ne 2$. This file shows that the representations of even data for two pairs $P$ and $Q$ are isomorphic only when $P \cong Q$. So the map `evenParam x₀` is injective on the pairs of positive even level that are not covered, and `withLevelZero (evenParam x₀)` satisfies `UncoveredInjective` (BH §15.7 and §20.2).

## Main results

* `Langlands.LocalGL2.EvenDatum.exists_eq_comp_of_iso_of_eq_basis`: for two even data on one extension with the same basis, $\pi_D \cong \pi_{D'}$ gives $\xi = \zeta \circ \sigma$ for a $K$-automorphism $\sigma$.
* `Langlands.LocalGL2.TamePair.iso_of_rep_iso`: $\pi_D \cong \pi_{D'}$ for even data of $P$ and $Q$ gives $P \cong Q$.
* `Langlands.LocalGL2.evenParam_eq_iff`: `evenParam x₀ P = evenParam x₀ Q` exactly when $P \cong Q$.
* `Langlands.LocalGL2.uncoveredInjective_evenParam`: the property `UncoveredInjective` for `withLevelZero (evenParam x₀)`.

## Proof notes

An isomorphism $\pi_D \cong \pi_{D'}$ gives $y$ and a nonzero linear form $T$ that intertwine the twisted types. Then $y$ intertwines $\psi_\alpha$ with $\psi_{\alpha'}$. So the orders and the levels agree, and $y$ normalizes the order. The congruence for the strata gives $\beta \in L$ near $\alpha$ or near its conjugate. In the first case $y \in J_\alpha$. In the second case $b y \in J_\alpha$, where $b$ is the change of basis from $v$ to the conjugate basis. Then the Schur lemma on $J_\alpha$ gives an isomorphism of the types, and the central character and the character on $U^{m}_L$ give $\xi = \zeta \circ \sigma$. For two pairs, both extensions are unramified, so they are equal, and we move $D'$ to the extension and the basis of $D$.

## Still open

* The exhaustion (BH §15.5 and §15.8).

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, §15.7 and §20.2.
-/

namespace Langlands.LocalGL2

open Langlands.WeilGroup Langlands.WeilGroup.FiniteExt ValuativeRel LocalGL1 SmoothRep ChainOrder

universe u

section Congruence

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The congruence of two intertwining strata** (BH 15.7). Let $(\mathfrak{A}, n, X)$ and $(\mathfrak{A}, n, X')$ be strata, and let $g \in \mathfrak{K}_{\mathfrak{A}}$ intertwine $\psi_X$ with $\psi'_{X'}$. Then there are a unit $u$ of $K$ and $c \in K$ with $u g^{-1} X' g - X - c \in \mathfrak{P}^{-[n/2]}_{\mathfrak{A}}$. -/
theorem IntertwinesPsi.exists_smul_conj_sub_mem {ψ ψ' : AddChar K ℂ} (hψ : IsConductor ψ (-1))
    (hψ' : IsConductor ψ' (-1)) {A : ChainOrder} {n : ℕ} {X X' : Matrix (Fin 2) (Fin 2) K}
    (hX : X ∈ radPow K A (-(n : ℤ))) (hX' : X' ∈ radPow K A (-(n : ℤ))) {g : GL (Fin 2) K}
    (hgN : g ∈ normalizer K A) (h : IntertwinesPsi K ψ ψ' A A n n X X' g) :
    ∃ u : K, u ≠ 0 ∧ ord K u = 0 ∧ ∃ c : K,
      u • (((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * X' * (g : Matrix (Fin 2) (Fin 2) K)) -
        X - c • (1 : Matrix (Fin 2) (Fin 2) K) ∈ radPow K A (1 - ((n / 2 + 1 : ℕ) : ℤ)) := by
  obtain ⟨u, hu0, huo, hu⟩ := exists_eq_psi_mul hψ hψ'
  set C := ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * X' *
    (g : Matrix (Fin 2) (Fin 2) K) with hC
  set Y := u • C - X with hYdef
  have hC' : C ∈ radPow K A (-(n : ℤ)) := inv_conj_mem_radPow_of_mem_normalizer hgN hX'
  have hY : Y ∈ radPow K A (1 - 2 * ((n / 2 + 1 : ℕ) : ℤ)) := by
    have h1 := smul_mem_radPow (mem_ordBall_of_le hu0 huo.ge) hC'
    rw [mul_zero, add_zero] at h1
    exact radPow_anti (by push_cast; omega) (sub_mem h1 hX)
  have key : ∀ x ∈ unitsFilt K A (n / 2 + 1),
      Matrix.GeneralLinearGroup.det x = 1 → psiAlphaFun K ψ Y x = 1 := by
    intro x hx hdet
    have hx' : g * x * g⁻¹ ∈ unitsFilt K A (n / 2 + 1) :=
      conj_mem_unitsFilt_of_mem_normalizer hgN (by omega) hx
    have e2 := h x hx hdet hx'
    rw [psiAlphaFun_conj_eq_conj] at e2
    unfold psiAlphaFun at e2 ⊢
    rw [hu, ← hC] at e2
    have hs : (Y * ((x : Matrix (Fin 2) (Fin 2) K) - 1)).trace =
        u * (C * ((x : Matrix (Fin 2) (Fin 2) K) - 1)).trace -
          (X * ((x : Matrix (Fin 2) (Fin 2) K) - 1)).trace := by
      rw [hYdef, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    rw [hs]
    have h3 : ψ (u * (C * ((x : Matrix (Fin 2) (Fin 2) K) - 1)).trace -
          (X * ((x : Matrix (Fin 2) (Fin 2) K) - 1)).trace) *
        ψ (X * ((x : Matrix (Fin 2) (Fin 2) K) - 1)).trace =
          ψ (u * (C * ((x : Matrix (Fin 2) (Fin 2) K) - 1)).trace) := by
      rw [← AddChar.map_add_eq_mul, sub_add_cancel]
    rw [e2] at h3
    exact (mul_eq_right₀ (addChar_ne_zero _ _)).1 h3
  exact ⟨u, hu0, huo, Y 1 1, sub_smul_one_mem_radPow_of_forall_psiAlphaFun hψ (by omega) hY key⟩

end Congruence

namespace EvenDatum

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
  {ξ : Lˣ →* ℂˣ} {L' : IntermediateField K (AlgebraicClosure K)}
  [Algebra.IsQuadraticExtension K L'] {ξ' : L'ˣ →* ℂˣ}

/-- **Intertwining of the strata of two even data.** Let $T \ne 0$ intertwine the twisted types of two even data through $y$. Then $y$ intertwines $\psi_\alpha$ with $\psi_{\alpha'}$. -/
theorem intertwinesPsi_of_intertwining (D : EvenDatum K L ξ) (D' : EvenDatum K L' ξ')
    {y : GL (Fin 2) K} {T : D.W →ₗ[ℂ] D'.W} (hT : T ≠ 0)
    (hyT : ∀ (x : D.J) (hx : y * x * y⁻¹ ∈ D'.J) (w : D.W),
      (detChar K 2 D.χ x : ℂ) • T (D.Λ₀ x w) = (detChar K 2 D'.χ x : ℂ) • D'.Λ₀ ⟨_, hx⟩ (T w)) :
    IntertwinesPsi K D.ψ D'.ψ D.A D'.A D.n D'.n (Algebra.leftMulMatrix D.v D.α)
      (Algebra.leftMulMatrix D'.v D'.α) y := by
  obtain ⟨w, hw⟩ : ∃ w, T w ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hT (LinearMap.ext hc)
  intro x hx hdet hx'
  have hxJ : x ∈ D.J := unitsFilt_le_jGroup D.hv _ (unitsFilt_anti (Nat.le_succ _) hx)
  have hyJ : y * x * y⁻¹ ∈ D'.J := unitsFilt_le_jGroup D'.hv _ (unitsFilt_anti (Nat.le_succ _) hx')
  have h := hyT ⟨x, hxJ⟩ hyJ w
  have e1 := D.theta.apply_unitsFilt ⟨x, hx⟩
  have e2 := D'.theta.apply_unitsFilt ⟨_, hx'⟩
  change D.Λ₀ ⟨x, hxJ⟩ = _ at e1
  change D'.Λ₀ ⟨_, hyJ⟩ = _ at e2
  rw [e1, e2] at h
  change ((detChar K 2 D.χ x : ℂˣ) : ℂ) • _ = ((detChar K 2 D'.χ x : ℂˣ) : ℂ) • _ at h
  rw [detChar_eq_one_of_det_eq_one _ hdet, detChar_eq_one_of_det_eq_one _ hdet, Units.val_one,
    one_smul, one_smul, LinearMap.smul_apply, LinearMap.smul_apply, one_apply_eq_self,
    one_apply_eq_self, map_smul] at h
  exact (smul_left_injective ℂ hw h).symm

/-- The dimension of the type of an even datum is a power of $p$. -/
theorem exists_finrank_eq_pow (D : EvenDatum K L ξ) :
    ∃ k : ℕ, Module.finrank ℂ D.W = ringChar 𝓀[K] ^ k := by
  obtain ⟨W, _, _, Λ₀, hfd, hirr, h1₀, hθ₀, hz₀, k, hk⟩ :=
    exists_evenType D.hv D.ψ D.hψ D.hα D.ξ₀ D.compat D.minElt D.even D.pos
  obtain ⟨-, T₀, -, -⟩ := evenType_iso_twist D.minElt D.even D.pos h1₀ hθ₀ D.theta hz₀ D.central
  exact ⟨k, by rw [← hk, T₀.finrank_eq]⟩

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra.IsQuadraticExtension K L] in
/-- The value of `detChar` at $\iota(z)$ is $\chi(N z)$. -/
theorem _root_.Langlands.LocalGL2.detChar_embGL (χ : Kˣ →* ℂˣ) (v : Module.Basis (Fin 2) K L)
    (z : Lˣ) : detChar K 2 χ (embGL v z) = χ (normUnits K L z) := by
  rw [detChar, MonoidHom.comp_apply, det_embGL_eq_normUnits]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The character `detChar` is invariant under conjugation. -/
theorem _root_.Langlands.LocalGL2.detChar_conj (χ : Kˣ →* ℂˣ) (b x : GL (Fin 2) K) :
    detChar K 2 χ (b⁻¹ * x * b) = detChar K 2 χ x := by
  rw [map_mul, map_mul, map_inv, mul_comm (detChar K 2 χ b)⁻¹, inv_mul_cancel_right]

/-- The character $\xi$ of an even datum is $\xi_0 \cdot (\chi \circ N)$. -/
theorem apply_eq (D : EvenDatum K L ξ) (z : Lˣ) : ξ z = D.ξ₀ z * D.χ (normUnits K L z) :=
  DFunLike.congr_fun D.eq z

/-- The determinant of the twisted type at $\iota(z)$ is $\xi(z)^d$, with $d$ the dimension of the type. -/
theorem det_twist_embGL (D : EvenDatum K L ξ) (z : Lˣ) :
    LinearMap.det ((detChar K 2 D.χ (embGL D.v z) : ℂ) •
      D.Λ₀ ⟨embGL D.v z, embGL_mem_jGroup D.hv _ z⟩) = (ξ z : ℂ) ^ Module.finrank ℂ D.W := by
  rw [LinearMap.det_smul, D.det z, detChar_embGL, D.apply_eq, Units.val_mul, mul_pow, mul_comm]

/-- On the elements $\iota(z)$ of $K^\times J^1$, the type acts by the scalar $\xi_0(z)$. -/
theorem Λ₀_embGL_of_mem_fJOne (D : EvenDatum K L ξ) {z : Lˣ}
    (hz : embGL D.v z ∈ fJOne D.hv (D.n / 2)) :
    D.Λ₀ ⟨embGL D.v z, embGL_mem_jGroup D.hv _ z⟩ = (D.ξ₀ z : ℂ) • 1 := by
  obtain ⟨c, u, hu, rfl⟩ := exists_mul_of_embGL_mem_fJOne D.hv hz
  have hu' : embGL D.v u ∈ unitsFilt K D.A 1 := (D.hv.embGL_mem_unitsFilt_iff 1 u).2 hu
  have e : (⟨embGL D.v (Units.map (algebraMap K L).toMonoidHom c * u),
      embGL_mem_jGroup D.hv _ _⟩ : D.J) = ⟨Langlands.scalarGL K 2 c, scalarGL_mem_jGroup D.hv _ c⟩ *
        ⟨embGL D.v u, embGL_mem_jGroup D.hv _ u⟩ :=
    Subtype.ext (by
      change embGL D.v (_ * u) = Langlands.scalarGL K 2 c * embGL D.v u
      rw [map_mul, embGL_algebraMap])
  have h3 := D.theta ⟨embGL D.v u, embGL_mem_jGroup D.hv _ u⟩ (embGL_mem_jGroup D.hv _ u) hu'
  have h4 := typeChar_apply_embGL D.hv D.ψ D.hψ D.n D.α D.hα D.ξ₀ D.compat u
  rw [h4] at h3
  rw [e, map_mul, D.central c, h3, smul_mul_smul_comm, mul_one, ← Units.val_mul, ← map_mul]

/-- On the elements $\iota(z)$ of $K^\times J^1$, the twisted type acts by the scalar $\xi(z)$. -/
theorem twist_embGL_of_mem_fJOne (D : EvenDatum K L ξ) {z : Lˣ}
    (hz : embGL D.v z ∈ fJOne D.hv (D.n / 2)) :
    (detChar K 2 D.χ (embGL D.v z) : ℂ) • D.Λ₀ ⟨embGL D.v z, embGL_mem_jGroup D.hv _ z⟩ =
      (ξ z : ℂ) • 1 := by
  rw [D.Λ₀_embGL_of_mem_fJOne hz, smul_smul, detChar_embGL, D.apply_eq, Units.val_mul, mul_comm]

/-- **Characters from an isomorphism of types** (BH 15.7 and 20.2). Let $D$ and $D'$ be even data for $(L/K, \xi)$ and $(L/K, \zeta)$ with the same chain order. Let $\sigma$ be a $K$-automorphism of $L$ and $b \in \mathfrak{K}_{\mathfrak{A}}$ with $b^{-1} \iota(z) b = \iota'(\sigma(z))$, and let $e$ be an isomorphism from the twisted type of $D$ to the twisted type of $D'$ conjugated by $b$. Then $\xi = \zeta \circ \sigma$. The characters $\xi$ and $\zeta \circ \sigma$ agree on $K^\times U^1_L$, because both types are scalar there. Their quotient has order prime to $p$ on $L^\times$, and the determinants show that its order divides the dimension $d$, a power of $p$. -/
theorem eq_comp_of_equiv (h2 : (2 : 𝓀[K]) ≠ 0) {ζ : Lˣ →* ℂˣ} (D : EvenDatum K L ξ)
    (D' : EvenDatum K L ζ) (hA : D'.A = D.A) (σ : L ≃ₐ[K] L) {b : GL (Fin 2) K}
    (hbN : b ∈ normalizer K D.A) (hb : ∀ z : Lˣ, b⁻¹ * embGL D.v z * b = embGL D'.v (unitsMap σ z))
    (hJ : ∀ x : D.J, b⁻¹ * x * b ∈ D'.J) (e : D.W ≃ₗ[ℂ] D'.W)
    (he : ∀ (x : D.J) (w : D.W), e ((detChar K 2 D.χ x : ℂ) • D.Λ₀ x w) =
      (detChar K 2 D'.χ x : ℂ) • D'.Λ₀ ⟨_, hJ x⟩ (e w)) :
    ξ = ζ.comp (unitsMap σ) := by
  have := nontrivial_of_isIrreducible D.Λ₀
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : D.W)
  have hew₀ : e w₀ ≠ 0 := (LinearEquiv.map_ne_zero_iff e).2 hw₀
  have hι : ∀ z : Lˣ, (⟨_, hJ ⟨embGL D.v z, embGL_mem_jGroup D.hv _ z⟩⟩ : D'.J) =
      ⟨embGL D'.v (unitsMap σ z), embGL_mem_jGroup D'.hv _ _⟩ := fun z => Subtype.ext (hb z)
  have hθ : ∀ z : Lˣ, detChar K 2 D'.χ (embGL D.v z) =
      detChar K 2 D'.χ (embGL D'.v (unitsMap σ z)) := fun z => by
    rw [← hb, detChar_conj]
  have hop : ∀ z : Lˣ, (e : D.W →ₗ[ℂ] D'.W) ∘ₗ ((detChar K 2 D.χ (embGL D.v z) : ℂ) •
      D.Λ₀ ⟨embGL D.v z, embGL_mem_jGroup D.hv _ z⟩) ∘ₗ (e.symm : D'.W →ₗ[ℂ] D.W) =
      (detChar K 2 D'.χ (embGL D'.v (unitsMap σ z)) : ℂ) •
        D'.Λ₀ ⟨embGL D'.v (unitsMap σ z), embGL_mem_jGroup D'.hv _ _⟩ := fun z => by
    ext w'
    have h := he ⟨embGL D.v z, embGL_mem_jGroup D.hv _ z⟩ (e.symm w')
    rw [hι, LinearEquiv.apply_symm_apply] at h
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe]
    rw [← hθ]
    exact h
  have hdet : ∀ z : Lˣ, ξ z ^ Module.finrank ℂ D.W = ζ (unitsMap σ z) ^ Module.finrank ℂ D.W :=
    fun z => by
      have h := congrArg LinearMap.det (hop z)
      rw [LinearMap.det_conj, D.det_twist_embGL, D'.det_twist_embGL, ← e.finrank_eq] at h
      exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, h])
  have hsc : ∀ z : Lˣ, embGL D.v z ∈ fJOne D.hv (D.n / 2) → ξ z = ζ (unitsMap σ z) := by
    intro z hz
    obtain ⟨c, hc⟩ := hz.2
    have hz' : embGL D'.v (unitsMap σ z) ∈ fJOne D'.hv (D'.n / 2) := by
      refine ⟨embGL_mem_jGroup D'.hv _ _, c, ?_⟩
      have hs := Subgroup.mem_center_iff.1
        (Subgroup.inv_mem _ (scalarGL_mem_center (F := K) c))
      have h1 := conj_mem_unitsFilt_of_mem_normalizer ((normalizer K D.A).inv_mem hbN)
        le_rfl hc
      rw [inv_inv] at h1
      rw [← hb, hA]
      convert h1 using 1
      rw [← mul_assoc b⁻¹, hs b⁻¹]
      simp only [mul_assoc]
    have h := hop z
    rw [D.twist_embGL_of_mem_fJOne hz, D'.twist_embGL_of_mem_fJOne hz'] at h
    have h' := LinearMap.congr_fun h (e w₀)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, one_apply_eq_self,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, map_smul] at h'
    exact Units.ext (smul_left_injective ℂ hew₀ h')
  set M := cycExp K L with hM
  have hpow : ∀ z : Lˣ, ξ z ^ M = ζ (unitsMap σ z) ^ M := fun z => by
    have h := pow_mem_fJOne D.hv D.pos ⟨embGL D.v z, embGL_mem_jGroup D.hv _ z⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_pow, ← map_pow] at h
    have := hsc _ h
    rwa [map_pow, map_pow, map_pow] at this
  obtain ⟨k, hk⟩ := D.exists_finrank_eq_pow
  have hcop : Nat.Coprime (Module.finrank ℂ D.W) M := by
    rw [hk]
    exact Nat.Coprime.pow_left k (coprime_ringChar K L (Or.inl h2))
  ext1 z
  set q := ξ z * (ζ (unitsMap σ z))⁻¹ with hq
  have hqd : q ^ Module.finrank ℂ D.W = 1 := by
    rw [hq, mul_pow, inv_pow, hdet, mul_inv_cancel]
  have hqM : q ^ M = 1 := by
    rw [hq, mul_pow, inv_pow, hpow, mul_inv_cancel]
  have h1 := pow_gcd_eq_one.2 ⟨hqd, hqM⟩
  rw [hcop.gcd_eq_one, pow_one] at h1
  exact mul_inv_eq_one.1 h1

/-- **An isomorphism of twisted types from an intertwining element** (BH 15.7). Let $b$ conjugate $J_\alpha$ of $D$ onto $J_\alpha$ of $D'$, and let $T \ne 0$ intertwine the twisted types through $y$, with $b y \in J_\alpha$. Then the Schur lemma gives an isomorphism from the twisted type of $D$ to the twisted type of $D'$ conjugated by $b$. -/
theorem exists_equiv_of_intertwining (D : EvenDatum K L ξ) (D' : EvenDatum K L' ξ')
    {b y : GL (Fin 2) K} (hJ : ∀ x, x ∈ D.J ↔ b⁻¹ * x * b ∈ D'.J) (hby : b * y ∈ D.J)
    {T : D.W →ₗ[ℂ] D'.W} (hT : T ≠ 0)
    (hyT : ∀ (x : D.J) (hx : y * x * y⁻¹ ∈ D'.J) (w : D.W),
      (detChar K 2 D.χ x : ℂ) • T (D.Λ₀ x w) = (detChar K 2 D'.χ x : ℂ) • D'.Λ₀ ⟨_, hx⟩ (T w)) :
    ∃ e : D.W ≃ₗ[ℂ] D'.W, ∀ (x : D.J) (w : D.W), e ((detChar K 2 D.χ x : ℂ) • D.Λ₀ x w) =
      (detChar K 2 D'.χ x : ℂ) • D'.Λ₀ ⟨_, (hJ x).1 x.2⟩ (e w) := by
  let φ : D.J →* D'.J :=
    { toFun := fun x => ⟨b⁻¹ * x * b, (hJ x).1 x.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x x' => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  have hφ : Function.Surjective φ := fun x' =>
    ⟨⟨b * x' * b⁻¹, (hJ _).2 (by convert x'.2 using 1; group)⟩,
      Subtype.ext (by change b⁻¹ * (b * x' * b⁻¹) * b = x'; group)⟩
  have := isIrreducible_comp_of_surjective D'.Λ₀ φ hφ
  have ha := isIrreducible_twistRepr D.Λ₀ ((detChar K 2 D.χ).comp D.J.subtype)
  have hb := isIrreducible_twistRepr (D'.Λ₀.comp φ) ((detChar K 2 D'.χ).comp D.J.subtype)
  have hI : IntertwinesRep₂ D.J (twistRepr D.Λ₀ ((detChar K 2 D.χ).comp D.J.subtype))
      (twistRepr (D'.Λ₀.comp φ) ((detChar K 2 D'.χ).comp D.J.subtype)) (b * y) := by
    refine ⟨T, hT, fun x hx => LinearMap.ext fun w => ?_⟩
    have hx' : y * x * y⁻¹ ∈ D'.J := by
      have := (hJ _).1 hx
      convert this using 1
      group
    have h := hyT x hx' w
    have e1 : detChar K 2 D'.χ (b * y * x * (b * y)⁻¹) = detChar K 2 D'.χ x := by
      have := detChar_conj D'.χ (b * y)⁻¹ x
      rwa [inv_inv] at this
    have e2 : φ ⟨b * y * x * (b * y)⁻¹, hx⟩ = ⟨y * x * y⁻¹, hx'⟩ :=
      Subtype.ext (by change b⁻¹ * (b * y * x * (b * y)⁻¹) * b = y * x * y⁻¹; group)
    simp only [LinearMap.comp_apply, twistRepr_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
      map_smul]
    rw [h, e2]
    change _ = ((detChar K 2 D'.χ (b * y * x * (b * y)⁻¹) : ℂˣ) : ℂ) • _
    rw [e1]
  obtain ⟨e, he⟩ := exists_equiv_of_intertwinesRep₂_of_mem hby hI
  exact ⟨e, fun x w => he x w⟩

/-- Membership in the group $J_\alpha$ of a datum depends only on the chain order, the basis and the level. -/
theorem mem_J_iff_of_eq {ζ : Lˣ →* ℂˣ} (D : EvenDatum K L ξ) (D' : EvenDatum K L ζ)
    (hA : D'.A = D.A) (hv : D'.v = D.v) (hn : D'.n = D.n) (x : GL (Fin 2) K) :
    x ∈ D'.J ↔ x ∈ D.J := by
  have key : ∀ (A' : ChainOrder) (v' : Module.Basis (Fin 2) K L) (h' : IsAdapted A' v') (m : ℕ),
      A' = D.A → v' = D.v → m = D.n / 2 → (x ∈ jGroup v' h' m ↔ x ∈ D.J) := by
    rintro A' v' h' m rfl rfl rfl
    rfl
  exact key D'.A D'.v D'.hv (D'.n / 2) hA hv (by rw [hn])

/-- **Injectivity for one basis** (BH 15.7 and 20.2). Let $p \ne 2$ and let $D$ and $D'$ be even data for $(L/K, \xi)$ and $(L/K, \zeta)$ with the same basis. If $\pi_D \cong \pi_{D'}$, then $\xi = \zeta \circ \sigma$ for a $K$-automorphism $\sigma$ of $L$. An isomorphism gives $y$ and $T \ne 0$ that intertwine the twisted types. Then $y$ intertwines the strata, so the orders and the levels agree and $y$ normalizes the order. The congruence gives $\beta \in L$ with $y^{-1} \beta y - \alpha \in \mathfrak{P}^{-m}_{\mathfrak{A}}$. If $\beta - \alpha \in \mathfrak{p}^{-m}_L$, then $y \in J_\alpha$. If $\beta - \sigma(\alpha) \in \mathfrak{p}^{-m}_L$, then $b y \in J_\alpha$ for the change of basis $b$ from $v$ to $\sigma^{-1}(v)$. In both cases the Schur lemma and the comparison of the characters finish the proof. -/
theorem exists_eq_comp_of_iso_of_eq_basis (h2 : (2 : 𝓀[K]) ≠ 0) [Algebra.IsSeparable K L]
    {ζ : Lˣ →* ℂˣ}
    (D : EvenDatum K L ξ) (D' : EvenDatum K L ζ) (hv : D'.v = D.v) (e : D.rep.Iso D'.rep) :
    ∃ σ : L ≃ₐ[K] L, ξ = ζ.comp (unitsMap σ) := by
  have := nontrivial_of_isIrreducible D.Λ₀
  obtain ⟨y, T, hT, hyT⟩ := exists_intertwining_of_iso_cIndRep (isOpen_jGroup D.hv _)
    D.theta.isOpen_ker (detChar K 2 D.χ) (isOpen_ker_detChar K 2 D.χ D.smooth) D'.Λ₀
    (detChar K 2 D'.χ) (isOpen_ker_detChar K 2 D'.χ D'.smooth) e
  have hm1 : 1 ≤ D.n / 2 := D.pos
  have hm1' : 1 ≤ D'.n / 2 := D'.pos
  have hI := D.intertwinesPsi_of_intertwining D' hT hyT
  obtain ⟨hA, hn, hyN⟩ := hI.A_eq_and_level_eq D.hψ D'.hψ D.hv D'.hv D.minElt D'.minElt D.hα
    D'.hα (by omega) (by omega)
  rw [hA, hn, hv] at hI
  have hX' := D'.hα
  rw [hA, hn, hv] at hX'
  obtain ⟨u, -, -, c, hmem⟩ := hI.exists_smul_conj_sub_mem D.hψ D'.hψ D.hα hX' hyN
  have hnm := D.even
  set m := D.n / 2 + 1 with hm
  set β : L := algebraMap K L u * D'.α - algebraMap K L c with hβ
  have hgi : ((y⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * (y : Matrix (Fin 2) (Fin 2) K) =
      1 := Units.inv_mul y
  have hZ : ((y⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * Algebra.leftMulMatrix D.v β *
      (y : Matrix (Fin 2) (Fin 2) K) - Algebra.leftMulMatrix D.v D.α ∈ radPow K D.A (1 - m) := by
    rw [hβ, leftMulMatrix_smul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hgi, sub_right_comm]
    exact hmem
  have hmn : m ≤ D.n + 1 := by omega
  have hjr : ((D.n / 2 : ℕ) : ℤ) - (D.n : ℤ) = 1 - m := by omega
  have hJJ := mem_J_iff_of_eq D D' hA hv hn
  rcases sub_mem_or_sub_galConj_mem (Or.inl h2) D.hv D.minElt hmn hZ with h | h
  · have hyJ : y ∈ D.J := by
      refine (D.hv.mem_jGroup_iff_conj_sub_mem D.minElt hm1 y).2 ⟨hyN, ?_⟩
      rw [hjr]
      have h1 : Algebra.leftMulMatrix D.v (D.α - β) ∈ radPow K D.A (1 - m) := by
        rw [D.hv.leftMulMatrix_mem_radPow_iff]
        have := neg_mem_ordBall h
        rwa [neg_sub] at this
      have h3 := add_mem (inv_conj_mem_radPow_of_mem_normalizer hyN h1) hZ
      rw [map_sub, Matrix.mul_sub, Matrix.sub_mul] at h3
      convert h3 using 1
      abel
    obtain ⟨e, he⟩ := D.exists_equiv_of_intertwining D' (b := 1)
      (fun x => by rw [inv_one, one_mul, mul_one, hJJ]) (by rwa [one_mul]) hT hyT
    refine ⟨AlgEquiv.refl, D.eq_comp_of_equiv h2 D' hA AlgEquiv.refl (one_mem _) (fun z => ?_)
      (fun x => (hJJ _).2 (by rw [inv_one, one_mul, mul_one]; exact x.2)) e he⟩
    rw [inv_one, one_mul, mul_one, hv]
    exact congrArg (embGL D.v) (Units.ext rfl)
  · set σ := galConj K L with hσ
    set w := D.v.map σ.symm.toLinearEquiv with hw
    have hwA : IsAdapted D.A w := D.hv.basis_map σ
    set b := basisChangeGL D.v w with hbdef
    have hb : b ∈ normalizer K D.A := basisChangeGL_mem_normalizer D.hv hwA
    have hbe : ∀ z : Lˣ, b⁻¹ * embGL D.v z * b = embGL D.v (unitsMap σ z) := fun z => by
      rw [← embGL_basisChange, hw, embGL_basis_map]
    have hbM : ∀ x : L, ((b⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
        Algebra.leftMulMatrix D.v x * (b : Matrix (Fin 2) (Fin 2) K) =
          Algebra.leftMulMatrix D.v (σ x) := fun x => by
      rw [hbdef, val_basisChangeGL_inv, val_basisChangeGL, ← leftMulMatrix_basisChange, hw,
        leftMulMatrix_basis_map]
    have hbJ : ∀ x, x ∈ D.J ↔ b⁻¹ * x * b ∈ D.J := fun x =>
      (mem_jGroup_basisChange_iff D.hv hwA _ x).trans (mem_jGroup_basis_map_iff D.hv σ _ _)
    have hbyJ : b * y ∈ D.J := by
      refine (D.hv.mem_jGroup_iff_conj_sub_mem D.minElt hm1 _).2
        ⟨(normalizer K D.A).mul_mem hb hyN, ?_⟩
      rw [hjr]
      have h1 : Algebra.leftMulMatrix D.v (σ D.α - β) ∈ radPow K D.A (1 - m) := by
        rw [D.hv.leftMulMatrix_mem_radPow_iff]
        have := neg_mem_ordBall h
        rwa [neg_sub] at this
      have h3 := add_mem (inv_conj_mem_radPow_of_mem_normalizer hyN h1) hZ
      rw [map_sub, Matrix.mul_sub, Matrix.sub_mul, ← hbM] at h3
      convert h3 using 1
      rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
      simp only [Matrix.mul_assoc]
      abel
    obtain ⟨e, he⟩ := D.exists_equiv_of_intertwining D' (b := b)
      (fun x => (hbJ x).trans (hJJ _).symm) hbyJ hT hyT
    refine ⟨σ, D.eq_comp_of_equiv h2 D' hA σ hb (fun z => ?_)
      (fun x => (hJJ _).2 ((hbJ x).1 x.2)) e he⟩
    rw [hbe, hv]

end EvenDatum

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

namespace TamePair

/-- **Isomorphic representations come from isomorphic pairs** (BH 15.7 and 20.2). Let $p \ne 2$, and let $D$ and $D'$ be even data for the pairs $P$ and $Q$. If $\pi_D \cong \pi_{D'}$, then $P \cong Q$. Both extensions are unramified, so they are equal. Transport $D'$ to $P.L$ and change its basis to the basis of $D$, then apply the result for one basis. -/
theorem iso_of_rep_iso (h2 : (2 : 𝓀[K]) ≠ 0) {P Q : TamePair K} (D : EvenDatum K P.L P.ξ)
    (D' : EvenDatum K Q.L Q.ξ) (e : D.rep.Iso D'.rep) : P.Iso Q := by
  have : Algebra.IsSeparable K P.L := P.sep
  have : Algebra.IsSeparable K Q.L := Q.sep
  have hev : ∀ {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
      {ξ : Lˣ →* ℂˣ} (D : EvenDatum K L ξ), IsUnramifiedExt K L := fun D =>
    IsMinimal.isUnramifiedExt_of_even h2 D.minimal
      (by rw [D.level_eq]; exact ⟨D.n / 2, by have := D.even; omega⟩)
  have hL : P.L = Q.L := uniqueUnramifiedQuad_holds P.L Q.L (hev D) (hev D')
  let j : P.L ≃ₐ[K] Q.L := IntermediateField.equivOfEq hL
  let D₁ := D'.transport j
  have hA : D₁.A = D.A := ChainOrder.eq_of_e_eq (D₁.hv.ramIdx_eq.symm.trans D.hv.ramIdx_eq)
  have hw : IsAdapted D₁.A D.v := by
    rw [hA]
    exact D.hv
  obtain ⟨σ, hσ⟩ := EvenDatum.exists_eq_comp_of_iso_of_eq_basis h2 D (D₁.rebase D.v hw) rfl
    (e.trans ((D'.transport_rep_iso j).trans (D₁.rebase_rep_iso D.v hw)))
  refine ⟨σ.trans j, ?_⟩
  rw [hσ]
  exact MonoidHom.ext fun z => congrArg Q.ξ (Units.ext rfl)

end TamePair

/-- **Injectivity of `evenParam`** (BH 20.2). Let $p \ne 2$, and let $P$ and $Q$ be pairs that are not covered and not of level zero. Then `evenParam x₀ P = evenParam x₀ Q` exactly when $P \cong Q$. -/
theorem evenParam_eq_iff (h2 : (2 : 𝓀[K]) ≠ 0) (x₀ : IrrSmooth (GL (Fin 2) K)) {P Q : TamePair K}
    (hP : ¬ Covered K P) (hQ : ¬ Covered K Q) (hP0 : ¬ P.IsLevelZero) (hQ0 : ¬ Q.IsLevelZero) :
    evenParam x₀ P = evenParam x₀ Q ↔ P.Iso Q := by
  have h := P.nonempty_evenDatum h2 hP hP0
  have h' := Q.nonempty_evenDatum h2 hQ hQ0
  rw [evenParam_of_nonempty x₀ h, evenParam_of_nonempty x₀ h']
  refine ⟨fun heq => ?_, fun hPQ => ?_⟩
  · exact TamePair.iso_of_rep_iso h2 h.some h'.some
      ((TamePair.mk_eq_evenClass_iff h2 h' h'.some (P.evenRep h)).1 heq)
  · exact (TamePair.mk_eq_evenClass_iff h2 h' h'.some (P.evenRep h)).2
      (EvenDatum.rep_iso_of_iso h2 hPQ h.some h'.some)

/-- **`UncoveredInjective` for the map of even level** (BH 20.2). Let $p \ne 2$. The map that is $\pi_\xi$ of level zero on the pairs of level zero and `evenParam x₀` on the other pairs is injective on the pairs that are not covered, and its classes are not the classes of tame data. -/
theorem uncoveredInjective_evenParam (h2 : (2 : 𝓀[K]) ≠ 0) (x₀ : IrrSmooth (GL (Fin 2) K)) :
    UncoveredInjective K (withLevelZero (evenParam x₀)) :=
  uncoveredInjective_withLevelZero h2
    (fun _ _ hP hQ hP0 hQ0 => evenParam_eq_iff h2 x₀ hP hQ hP0 hQ0)
    (fun P Q hQ hP hQ0 => by
      rw [evenParam_of_nonempty x₀ (Q.nonempty_evenDatum h2 hQ hQ0)]
      exact TamePair.evenClass_ne_levelZeroClass h2 hP _)
    (fun _ hP h0 π hπ Q D => not_iso_tameDatum_of_mk_eq_evenParam h2 x₀ hP h0 π hπ Q D)

end Langlands.LocalGL2
