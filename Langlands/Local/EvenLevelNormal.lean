/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.EvenLevelUnique
import Langlands.Local.EvenLevelDegree
import Langlands.Local.CIndRepTwist

/-!
# Normalized even level types

Let $\alpha$ be a minimal element of even level $n = 2m \ge 2$ and $\xi$ a character of $E^\times$ compatible with $\alpha$, with $E/F$ tamely ramified. For $p = 2$ this means that $E/F$ is unramified. The representations of $J_\alpha$ from `Langlands.LocalGL2.exists_evenType` are unique only up to a twist by a character of $J_\alpha / F^\times J^1$ (`Langlands.LocalGL2.evenType_iso_twist`). This file fixes the twist. Instead of the trace condition of BH 19.3 we ask that $\det \Lambda(x) = \xi(x)^{\dim \Lambda}$ for each $x \in E^\times$. This condition is respected by twists, Galois conjugation and contragredients, and it picks out a single $\Lambda$ up to isomorphism.

## Main definitions

* `Langlands.LocalGL2.IsDetNormal`: the determinant condition.

## Main results

* `Langlands.LocalGL2.coprime_ringChar`: $p$ is prime to the exponent $M$ of $E^\times / F^\times U^1_E$, when $E/F$ is tamely ramified.
* `Langlands.LocalGL2.pow_mem_fJOne`: $J_\alpha / F^\times J^1$ is killed by $M$.
* `Langlands.LocalGL2.exists_evenType_detNormal`: a normalized type exists.
* `Langlands.LocalGL2.evenType_equiv_of_detNormal`: it is unique up to isomorphism.
* `Langlands.LocalGL2.cIndRep_iso_of_detNormal`: so is the induced representation.

## Proof notes

Write $d = \dim \Lambda$, a power of $p$, and let $M$ be `Langlands.LocalGL2.cycExp`, that is $|k_E^\times|$ if $E/F$ is unramified and $2$ if $E/F$ is ramified. Then $d$ is prime to $M$. For existence, start from any $\Lambda_0$. The character $\beta(x) = \xi(x)^d \det \Lambda_0(x)^{-1}$ of $E^\times$ is trivial on $F^\times U^1_E$, so it factors through $E^\times / (E^\times \cap F^\times J^1) \cong J_\alpha / F^\times J^1$. This group is killed by $M$, so $\beta$ has a $d$-th root $\varphi$ there, and $\Lambda = \varphi \otimes \Lambda_0$ works. For uniqueness, $\Lambda' \cong \varphi \otimes \Lambda$ with $\varphi$ trivial on $F^\times J^1$. Comparing determinants gives $\varphi(x)^d = 1$ for $x \in E^\times$, and also $\varphi(x)^M = 1$, so $\varphi(x) = 1$. As $J_\alpha = E^\times F^\times J^1$, the character $\varphi$ is trivial.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, 15.6 and 19.3.
-/

namespace Langlands.LocalGL2

universe u v

open LocalGL1 ValuativeRel Matrix Heisenberg

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]
variable {A : ChainOrder} {v : Module.Basis (Fin 2) F E}

variable (F E) in
/-- The residue characteristic $p$ of $F$ is zero in the residue field of $E$. -/
theorem ringChar_eq_zero_residue : ((ringChar 𝓀[F] : ℕ) : 𝓀[E]) = 0 := by
  have hE : (((ringChar 𝓀[F] : ℕ) : 𝒪[E]) : E) ∈ ordBall E 1 := by
    have hF := ringChar_mem_ordBall_one (F := F)
    rw [show (((ringChar 𝓀[F] : ℕ) : 𝒪[E]) : E) = algebraMap F E (ringChar 𝓀[F] : ℕ) by simp]
    rcases hF with h0 | h1
    · left
      rw [h0, map_zero]
    · by_cases h0 : ((ringChar 𝓀[F] : ℕ) : F) = 0
      · left
        rw [h0, map_zero]
      right
      rw [ord_algebraMap_eq]
      have := ramIdx_pos (F := F) (E := E)
      nlinarith
  rw [← map_natCast (IsLocalRing.residue 𝒪[E]), IsLocalRing.residue_eq_zero_iff]
  exact (mem_ordBall_one_iff _).1 hE

variable (F E) in
/-- **The residue characteristic is prime to the exponent of $E^\times / F^\times U^1_E$.** If $E/F$ is tamely ramified, then $p$ is prime to `Langlands.LocalGL2.cycExp`. This holds also for $p = 2$ when $E/F$ is unramified, because $p$ never divides $|k_E^\times|$. -/
theorem coprime_ringChar (ht : IsTameQuadratic F E) :
    Nat.Coprime (ringChar 𝓀[F]) (cycExp F E) := by
  have hp : (ringChar 𝓀[F]).Prime := CharP.char_is_prime 𝓀[F] (ringChar 𝓀[F])
  have : Fact (ringChar 𝓀[F]).Prime := ⟨hp⟩
  have : CharP 𝓀[E] (ringChar 𝓀[F]) :=
    (CharP.charP_iff_prime_eq_zero hp).2 (ringChar_eq_zero_residue F E)
  unfold cycExp
  split_ifs with he
  swap
  · have h2 : (2 : 𝓀[F]) ≠ 0 :=
      Or.resolve_right ht fun hu => he (isUnramifiedExt_iff_ramIdx.1 hu)
    rw [Nat.coprime_two_right]
    refine hp.odd_of_ne_two fun h => h2 ?_
    have := ringChar.Nat.cast_ringChar (R := 𝓀[F])
    rwa [h, Nat.cast_ofNat] at this
  · rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (ringChar 𝓀[F]) hdvd
    have hx1 : x ^ ringChar 𝓀[F] = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
    have hx2 : (x : 𝓀[E]) = 1 := by
      have h := congrArg (fun z : 𝓀[E]ˣ => (z : 𝓀[E])) hx1
      simp only [Units.val_pow_eq_pow_val, Units.val_one] at h
      exact frobenius_inj 𝓀[E] (ringChar 𝓀[F]) (by simpa [frobenius_def] using h)
    have : x = 1 := Units.ext hx2
    rw [this, orderOf_one] at hx
    exact hp.one_lt.ne hx

variable [Algebra.IsQuadraticExtension F E]

/-- **$J_\alpha / F^\times J^1$ is killed by the exponent `Langlands.LocalGL2.cycExp`.** -/
theorem pow_mem_fJOne (hv : IsAdapted A v) {m : ℕ} (hm : 1 ≤ m) (g : jGroup v hv m) :
    g ^ cycExp F E ∈ (fJOne hv m).subgroupOf (jGroup v hv m) := by
  have := normal_fJOne hv m
  obtain ⟨y, d, -, hyd, hgen, -, hdM⟩ := exists_cyclic_generator hv hm
  obtain ⟨i, hi⟩ := hgen g
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    inv_mul_eq_one] at hi
  rw [← hi, QuotientGroup.mk_pow, ← pow_mul, mul_comm, pow_mul]
  obtain ⟨k, hk⟩ := hdM
  rw [hk, pow_mul, ← QuotientGroup.mk_pow, (QuotientGroup.eq_one_iff _).2 hyd, one_pow, one_pow]

omit [Algebra.IsQuadraticExtension F E] in
/-- Each $g \in J_\alpha$ lies in $y F^\times J^1$ for some $y \in E^\times$. -/
theorem exists_embGL_inv_mul_mem_fJOne (hv : IsAdapted A v) {m : ℕ} (hm : 1 ≤ m)
    (g : jGroup v hv m) : ∃ y : Eˣ, (⟨embGL v y, embGL_mem_jGroup hv m y⟩ : jGroup v hv m)⁻¹ * g ∈
      (fJOne hv m).subgroupOf (jGroup v hv m) := by
  obtain ⟨y, u, hu, hg⟩ := (mem_jGroup_iff_exists_mul hv m g).1 g.2
  refine ⟨y, ?_⟩
  have e : (((⟨embGL v y, embGL_mem_jGroup hv m y⟩ : jGroup v hv m)⁻¹ * g : jGroup v hv m) :
      GL (Fin 2) F) = u := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, hg]
    group
  rw [Subgroup.mem_subgroupOf]
  refine jOne_le_fJOne hv m ⟨Subtype.prop _, ?_⟩
  rw [e]
  exact unitsFilt_anti hm hu

omit [Algebra.IsQuadraticExtension F E] in
/-- An element $y \in E^\times$ with $y \in F^\times J^1$ lies in $F^\times U^1_E$. -/
theorem exists_mul_of_embGL_mem_fJOne (hv : IsAdapted A v) {m : ℕ} {y : Eˣ}
    (hy : embGL v y ∈ fJOne hv m) :
    ∃ c : Fˣ, ∃ u ∈ unitFilt E 1, y = Units.map (algebraMap F E).toMonoidHom c * u := by
  obtain ⟨-, c, hc⟩ := hy
  refine ⟨c, (Units.map (algebraMap F E).toMonoidHom c)⁻¹ * y, ?_, by group⟩
  rw [← hv.embGL_mem_unitsFilt_iff, map_mul, map_inv, embGL_algebraMap]
  exact hc

/-- The determinant of a scalar operator. -/
theorem det_smul_one {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (c : ℂ) :
    LinearMap.det (c • (1 : V →ₗ[ℂ] V)) = c ^ Module.finrank ℂ V := by
  rw [LinearMap.det_smul, map_one, mul_one]

/-- A representation $\Lambda$ of $J_\alpha$ is *determinant normalized* for a character $\xi$ of $E^\times$ if $\det \Lambda(x) = \xi(x)^{\dim \Lambda}$ for each $x \in E^\times$. This replaces the trace condition of BH 19.3. -/
def IsDetNormal {hv : IsAdapted A v} {m : ℕ} (ξ : Eˣ →* ℂˣ) {V : Type*} [AddCommGroup V]
    [Module ℂ V] (Λ : Representation ℂ (jGroup v hv m) V) : Prop :=
  ∀ x : Eˣ, LinearMap.det (Λ ⟨embGL v x, embGL_mem_jGroup hv m x⟩) =
    (ξ x : ℂ) ^ Module.finrank ℂ V

variable (hv : IsAdapted A v) (ψ : AddChar F ℂ) (hψ : IsConductor ψ (-1)) {n : ℕ} {α : E}
  (hαA : Algebra.leftMulMatrix v α ∈ radPow F A (-n)) (ξ : Eˣ →* ℂˣ) (hξ : IsCompatible ψ n α ξ)

/-- **Normalized types of even level** (BH 19.3). Let $E/F$ be tamely ramified, let $\alpha$ be minimal of even level $n = 2m \ge 2$ and $\xi$ compatible with $\alpha$. There is a finite-dimensional irreducible representation $\Lambda$ of $J_\alpha$ with $\Lambda|_{J^1}$ irreducible, $\theta$-scalar on $H^1$, $\xi$-scalar on $F^\times$ and determinant normalized for $\xi$. -/
theorem exists_evenType_detNormal (ht : IsTameQuadratic F E) (hα : IsMinimalElt F n α)
    (hn : 2 * (n / 2) = n) (hm : 1 ≤ n / 2) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module ℂ W)
      (Λ : Representation ℂ (jGroup v hv (n / 2)) W),
      FiniteDimensional ℂ W ∧ Representation.IsIrreducible Λ ∧
      Representation.IsIrreducible
        (Λ.comp ((jOne hv (n / 2)).subgroupOf (jGroup v hv (n / 2))).subtype) ∧
      IsThetaScalar hv ψ hψ hαA ξ hξ Λ ∧
      (∀ c : Fˣ, Λ ⟨Langlands.scalarGL F 2 c, scalarGL_mem_jGroup hv _ c⟩ =
        (ξ (Units.map (algebraMap F E).toMonoidHom c) : ℂ) • 1) ∧
      IsDetNormal ξ Λ := by
  obtain ⟨W, _, _, Λ₀, hfd, -, h1, hθ, hz, k, hk⟩ := exists_evenType hv ψ hψ hαA ξ hξ hα hn hm
  have := normal_fJOne hv (n / 2)
  let N := (fJOne hv (n / 2)).subgroupOf (jGroup v hv (n / 2))
  let H := (jOne hv (n / 2)).subgroupOf (jGroup v hv (n / 2))
  have hHN : ∀ g ∈ H, g ∈ N := fun g hg => jOne_le_fJOne hv _ hg
  let ι : Eˣ →* jGroup v hv (n / 2) :=
    (embGL v).codRestrict (jGroup v hv (n / 2)) (fun y => embGL_mem_jGroup hv _ y)
  let π : Eˣ →* jGroup v hv (n / 2) ⧸ N := (QuotientGroup.mk' N).comp ι
  have hπ : Function.Surjective π := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨y, hy⟩ := exists_embGL_inv_mul_mem_fJOne hv hm g
      exact ⟨y, (QuotientGroup.eq).2 hy⟩
  let d := Module.finrank ℂ W
  let δ : jGroup v hv (n / 2) →* ℂˣ :=
    (Units.map (LinearMap.det : (W →ₗ[ℂ] W) →* ℂ)).comp Λ₀.asGroupHom
  have hδ : ∀ g, (δ g : ℂ) = LinearMap.det (Λ₀ g) := fun g => by
    simp [δ, Representation.asGroupHom_apply]
  have hδs : ∀ g (c : ℂˣ), Λ₀ g = (c : ℂ) • 1 → δ g = c ^ d := fun g c hg => by
    ext
    rw [hδ, hg, det_smul_one, Units.val_pow_eq_pow_val]
  let β : Eˣ →* ℂˣ := ξ ^ d * (δ.comp ι)⁻¹
  have hβ : ∀ x, β x * δ (ι x) = ξ x ^ d := fun x => by
    simp [β]
  have hker : π.ker ≤ β.ker := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    have hxN : ι x ∈ N := (QuotientGroup.eq_one_iff _).1 hx
    obtain ⟨c, u, hu, rfl⟩ := exists_mul_of_embGL_mem_fJOne hv hxN
    have hc : δ (ι (Units.map (algebraMap F E).toMonoidHom c)) =
        ξ (Units.map (algebraMap F E).toMonoidHom c) ^ d := by
      refine hδs _ _ ?_
      rw [← hz c]
      congr 1
      exact Subtype.ext (embGL_algebraMap c)
    have hu1 : δ (ι u) = ξ u ^ d := by
      have hu' : embGL v u ∈ unitsFilt F A 1 := (hv.embGL_mem_unitsFilt_iff 1 u).2 hu
      refine hδs _ _ ?_
      rw [hθ (ι u) (embGL_mem_jGroup hv _ u) hu']
      congr 2
      exact typeChar_apply_embGL hv ψ hψ n α hαA ξ hξ u
    have e1 := hβ (Units.map (algebraMap F E).toMonoidHom c)
    have e2 := hβ u
    rw [hc, mul_eq_right] at e1
    rw [hu1, mul_eq_right] at e2
    rw [map_mul, e1, e2, one_mul]
  let e := QuotientGroup.quotientKerEquivOfSurjective π hπ
  let ψ' : jGroup v hv (n / 2) ⧸ N →* ℂˣ :=
    (QuotientGroup.lift π.ker β hker).comp e.symm.toMonoidHom
  have hψ' : ∀ x, ψ' (π x) = β x := fun x => by
    have : e.symm (π x) = QuotientGroup.mk x := e.symm_apply_eq.2 rfl
    simp only [ψ', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, this, QuotientGroup.lift_mk]
  set M := cycExp F E with hMdef
  have hψM : ∀ q, ψ' q ^ M = 1 := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [← map_pow, ← QuotientGroup.mk_pow, (QuotientGroup.eq_one_iff _).2 (pow_mem_fJOne hv hm g),
        map_one]
  have hcop : Nat.Coprime d M := by
    change Nat.Coprime (Module.finrank ℂ W) M
    rw [hk]
    exact Nat.Coprime.pow_left k (coprime_ringChar F E ht)
  have ha : ∃ a : ℕ, ∀ q, ψ' q ^ (d * a) = ψ' q := by
    by_cases hM : 1 < M
    · obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hM
      refine ⟨a, fun q => ?_⟩
      rw [← Nat.div_add_mod (d * a) M, ha, pow_add, pow_mul, hψM, one_pow, one_mul, pow_one]
    · have hM1 : M = 1 := by
        have : 0 < M := cycExp_pos
        omega
      refine ⟨0, fun q => ?_⟩
      have h := hψM q
      rw [hM1, pow_one] at h
      rw [mul_zero, pow_zero, h]
  obtain ⟨a, ha⟩ := ha
  let φ : jGroup v hv (n / 2) →* ℂˣ := (ψ' ^ a).comp (QuotientGroup.mk' N)
  have hφN : ∀ g ∈ N, φ g = 1 := fun g hg => by
    simp [φ, (QuotientGroup.eq_one_iff _).2 hg]
  have hφd : ∀ x, φ (ι x) ^ d = β x := fun x => by
    have h' : φ (ι x) = ψ' (π x) ^ a := rfl
    rw [h', ← pow_mul, mul_comm, ha, hψ']
  let Λ := twistRepr Λ₀ φ
  have hΛ : ∀ g, g ∈ N → Λ g = Λ₀ g := fun g hg => by
    change (φ g : ℂ) • Λ₀ g = Λ₀ g
    rw [hφN g hg, Units.val_one, one_smul]
  have hres : Λ.comp H.subtype = Λ₀.comp H.subtype := by
    ext g : 1
    exact hΛ g (hHN g g.2)
  have h1' : Representation.IsIrreducible (Λ.comp H.subtype) := by
    rw [hres]
    exact h1
  refine ⟨W, inferInstance, inferInstance, Λ, hfd, CyclicExt.isIrreducible_of_restrict Λ H.subtype,
    h1', fun g hg hg1 => ?_, fun c => ?_, fun x => ?_⟩
  · rw [hΛ g (hHN g ⟨g.2, hg1⟩)]
    exact hθ g hg hg1
  · rw [hΛ _ (scalarGL_mem_fJOne hv _ c)]
    exact hz c
  · change LinearMap.det ((φ (ι x) : ℂ) • Λ₀ (ι x)) = _
    rw [LinearMap.det_smul, ← hδ, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, hφd,
      ← Units.val_mul, hβ]

variable {hv ψ hψ hαA ξ hξ}

/-- **Normalized even level types are unique** (BH 19.3). Let $E/F$ be tamely ramified and let $\alpha$ be minimal of even level $n \ge 2$. Let $\Lambda$ and $\Lambda'$ be finite-dimensional irreducible representations of $J_\alpha$, both $\theta$-scalar on $H^1$, $\xi$-scalar on $F^\times$ and determinant normalized for $\xi$, with $\Lambda|_{J^1}$ irreducible. Then $\Lambda' \cong \Lambda$. -/
theorem evenType_equiv_of_detNormal (ht : IsTameQuadratic F E) (hα : IsMinimalElt F n α)
    (hn : 2 * (n / 2) = n) (hm : 1 ≤ n / 2)
    {V V' : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V']
    [Module ℂ V'] [FiniteDimensional ℂ V']
    {Λ : Representation ℂ (jGroup v hv (n / 2)) V} {Λ' : Representation ℂ (jGroup v hv (n / 2)) V'}
    [Λ.IsIrreducible] [Λ'.IsIrreducible]
    (h1 : Representation.IsIrreducible
      (Λ.comp ((jOne hv (n / 2)).subgroupOf (jGroup v hv (n / 2))).subtype))
    (hθ : IsThetaScalar hv ψ hψ hαA ξ hξ Λ) (hθ' : IsThetaScalar hv ψ hψ hαA ξ hξ Λ')
    (hz : ∀ c : Fˣ, Λ ⟨Langlands.scalarGL F 2 c, scalarGL_mem_jGroup hv _ c⟩ =
      (ξ (Units.map (algebraMap F E).toMonoidHom c) : ℂ) • 1)
    (hz' : ∀ c : Fˣ, Λ' ⟨Langlands.scalarGL F 2 c, scalarGL_mem_jGroup hv _ c⟩ =
      (ξ (Units.map (algebraMap F E).toMonoidHom c) : ℂ) • 1)
    (hd : IsDetNormal ξ Λ) (hd' : IsDetNormal ξ Λ') :
    ∃ T : V' ≃ₗ[ℂ] V, ∀ g w, T (Λ' g w) = Λ g (T w) := by
  -- the dimension of `Λ` is a power of `p`
  obtain ⟨W, _, _, Λ₀, hfd, hirr, h1₀, hθ₀, hz₀, k, hk⟩ :=
    exists_evenType hv ψ hψ hαA ξ hξ hα hn hm
  obtain ⟨-, T₀, -, -⟩ := evenType_iso_twist hα hn hm h1₀ hθ₀ hθ hz₀ hz
  obtain ⟨φ, T, hφN, hT⟩ := evenType_iso_twist hα hn hm h1 hθ hθ' hz hz'
  have hdV : Module.finrank ℂ V = ringChar 𝓀[F] ^ k := by
    rw [← hk, T₀.finrank_eq]
  have hdV' : Module.finrank ℂ V' = Module.finrank ℂ V := T.finrank_eq
  let ι : Eˣ → jGroup v hv (n / 2) := fun x => ⟨embGL v x, embGL_mem_jGroup hv _ x⟩
  have hconj : ∀ g, Λ' g = (T.symm : V →ₗ[ℂ] V') ∘ₗ ((φ g : ℂ) • Λ g) ∘ₗ
      (T.symm.symm : V' →ₗ[ℂ] V) := fun g => LinearMap.ext fun w => by
    rw [LinearEquiv.symm_symm]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply, ← hT,
      LinearEquiv.symm_apply_apply]
  have hφd : ∀ x, φ (ι x) ^ Module.finrank ℂ V = 1 := fun x => by
    have e := hd' x
    rw [hconj, LinearMap.det_conj, LinearMap.det_smul, hd x, hdV'] at e
    have hne : (ξ x : ℂ) ^ Module.finrank ℂ V ≠ 0 := pow_ne_zero _ (ξ x).ne_zero
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact (mul_eq_right₀ hne).1 e
  have hφM : ∀ x, φ (ι x) ^ cycExp F E = 1 := fun x => by
    rw [← map_pow]
    exact hφN _ (pow_mem_fJOne hv hm _)
  have hcop : Nat.Coprime (Module.finrank ℂ V) (cycExp F E) := by
    rw [hdV]
    exact Nat.Coprime.pow_left k (coprime_ringChar F E ht)
  have hφι : ∀ x, φ (ι x) = 1 := fun x => by
    have := pow_gcd_eq_one.2 ⟨hφd x, hφM x⟩
    rwa [hcop.gcd_eq_one, pow_one] at this
  have hφ : ∀ g, φ g = 1 := fun g => by
    obtain ⟨y, hy⟩ := exists_embGL_inv_mul_mem_fJOne hv hm g
    have e : g = ι y * ((ι y)⁻¹ * g) := by group
    rw [e, map_mul, hφι, hφN _ hy, one_mul]
  refine ⟨T, fun g w => ?_⟩
  rw [hT, hφ, Units.val_one, one_smul]

/-- **The normalized even level type determines the representation** (BH 19.3). Under the hypotheses of `Langlands.LocalGL2.evenType_equiv_of_detNormal`, the induced representations $c\text{-}\mathrm{Ind}\,\Lambda'$ and $c\text{-}\mathrm{Ind}\,\Lambda$ are isomorphic. -/
theorem cIndRep_iso_of_detNormal (ht : IsTameQuadratic F E) (hα : IsMinimalElt F n α)
    (hn : 2 * (n / 2) = n) (hm : 1 ≤ n / 2)
    {V V' : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V']
    [Module ℂ V'] [FiniteDimensional ℂ V']
    {Λ : Representation ℂ (jGroup v hv (n / 2)) V} {Λ' : Representation ℂ (jGroup v hv (n / 2)) V'}
    [Λ.IsIrreducible] [Λ'.IsIrreducible]
    (h1 : Representation.IsIrreducible
      (Λ.comp ((jOne hv (n / 2)).subgroupOf (jGroup v hv (n / 2))).subtype))
    (hθ : IsThetaScalar hv ψ hψ hαA ξ hξ Λ) (hθ' : IsThetaScalar hv ψ hψ hαA ξ hξ Λ')
    (hz : ∀ c : Fˣ, Λ ⟨Langlands.scalarGL F 2 c, scalarGL_mem_jGroup hv _ c⟩ =
      (ξ (Units.map (algebraMap F E).toMonoidHom c) : ℂ) • 1)
    (hz' : ∀ c : Fˣ, Λ' ⟨Langlands.scalarGL F 2 c, scalarGL_mem_jGroup hv _ c⟩ =
      (ξ (Units.map (algebraMap F E).toMonoidHom c) : ℂ) • 1)
    (hd : IsDetNormal ξ Λ) (hd' : IsDetNormal ξ Λ') :
    (SmoothRep.cIndRep (jGroup v hv (n / 2)) Λ').Iso (SmoothRep.cIndRep (jGroup v hv (n / 2)) Λ) := by
  obtain ⟨T, hT⟩ := evenType_equiv_of_detNormal ht hα hn hm h1 hθ hθ' hz hz' hd hd'
  exact SmoothRep.cIndRep_iso_of_equiv T hT

end Langlands.LocalGL2
