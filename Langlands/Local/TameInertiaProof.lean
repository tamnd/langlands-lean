/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.WeilGroupOpen

/-!
# The tame inertia group is procyclic

This file proves `Langlands.LocalGL2.TameInertiaProcyclic` (Serre, Local fields, Chapter IV, Section 2, Corollary 1 to Proposition 7): there is $t \in I_K$ such that each $i \in I_K$ lies in $n t^k U$ for some $n \in P_K$, some $k \in \mathbb{Z}$ and each open subgroup $U$ of $W_K$.

For a finite normal extension $E$ of $K$ in $\bar K$ with uniformizer $\varpi$, the tame character $\theta_E : I_K \to k_E^\times$ sends $w$ to the residue of $w(\varpi) / \varpi$ (`ticChar`). It is a homomorphism, because $I_K$ acts trivially on $k_E$. Its kernel acts on $\mathcal{O}_E$ near the identity, $w(x) - x \in \mathfrak{m}_E x$ (`ticNear_of_ticChar`).

* An element near the identity on $\mathcal{O}_E$ of order $p^b m$ in $\mathrm{Gal}(E/K)$, with $p \nmid m$, has order dividing $p^b$ (`tic_pow_eq_one`). With the Chinese remainder theorem, an element of $I_K$ near the identity on $E$ agrees on $E$ with an element near the identity on a larger $E'$ (`tic_lift_step`). By compactness of $I_K$, it agrees on $E$ with an element of the generating set of $P_K$ (`tic_lift`).
* The image of $\theta_E$ is cyclic, because $k_E^\times$ is. A preimage $t_E$ of a generator works for the open subgroup $W_E$ (`tic_exists_gen`). A second use of compactness of $I_K$ gives one $t$ for all finite extensions at once.

## Main results

* `Langlands.LocalGL2.tameInertiaProcyclic_holds`: the fact `Langlands.LocalGL2.TameInertiaProcyclic`.
-/
universe u

namespace Langlands.LocalGL2

open Langlands.WeilGroup Langlands.LocalField ValuativeRel IsLocalRing
open Langlands.WeilGroup.FiniteExt

attribute [-instance]
  RamificationTheory.Field.absoluteGaloisGroup.absoluteGaloisGroupMulSemiringActionAlgebraicClosure

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

section Finite

variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]

/-- An automorphism of $E$ over $K$ maps $\mathcal{O}_E$ into itself. -/
theorem tic_mem_integer (τ : E ≃ₐ[K] E) {x : E} (hx : x ∈ 𝒪[E]) : τ x ∈ 𝒪[E] := by
  rw [mem_integer_iff_isIntegral] at hx ⊢
  exact hx.map (τ.toAlgHom.restrictScalars 𝒪[K])

/-- An automorphism of `E` over `K` as a ring automorphism of `𝒪[E]`. -/
noncomputable def ticInt (τ : E ≃ₐ[K] E) : 𝒪[E] ≃+* 𝒪[E] where
  toFun x := ⟨τ (x : E), tic_mem_integer E τ x.2⟩
  invFun x := ⟨τ.symm (x : E), tic_mem_integer E τ.symm x.2⟩
  left_inv x := Subtype.ext (τ.symm_apply_apply (x : E))
  right_inv x := Subtype.ext (τ.apply_symm_apply (x : E))
  map_mul' x y := Subtype.ext (map_mul τ (x : E) (y : E))
  map_add' x y := Subtype.ext (map_add τ (x : E) (y : E))

/-- The value of `ticInt` in $E$. -/
@[simp]
theorem coe_ticInt (τ : E ≃ₐ[K] E) (x : 𝒪[E]) : (ticInt E τ x : E) = τ (x : E) := rfl

/-- The map `ticInt` is multiplicative in the automorphism. -/
theorem ticInt_mul (τ σ : E ≃ₐ[K] E) (x : 𝒪[E]) : ticInt E (τ * σ) x = ticInt E τ (ticInt E σ x) :=
  rfl

/-- The inclusion of `𝒪[E]` in the integral closure of `𝒪[K]` in `K̄`. -/
noncomputable def ticToInt : 𝒪[E] →+* integers K where
  toFun x := ⟨((x : E) : AlgebraicClosure K), by
    have h := (mem_integer_iff_isIntegral K E (x : E)).1 x.2
    exact (isIntegral_algHom_iff ((IsScalarTower.toAlgHom K E (AlgebraicClosure K)).restrictScalars
      𝒪[K]) (algebraMap E (AlgebraicClosure K)).injective).2 h⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The value of `ticToInt` in $\bar K$. -/
@[simp]
theorem coe_ticToInt (x : 𝒪[E]) : (ticToInt E x : AlgebraicClosure K) = ((x : E) : AlgebraicClosure K) :=
  rfl

/-- The inclusion `ticToInt` is injective. -/
theorem ticToInt_injective : Function.Injective (ticToInt E) := fun x y h => by
  have h' := congrArg (fun z : integers K => (z : AlgebraicClosure K)) h
  exact Subtype.ext (Subtype.ext h')

/-- An element of `𝒪[E]` is in `𝓂[E]` exactly when it is in the maximal ideal of `integers K`. -/
theorem tic_mem_maximalIdeal_iff (y : 𝒪[E]) : y ∈ 𝓂[E] ↔ ticToInt E y ∈ prime K := by
  rw [prime_eq_maximalIdeal, mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff,
    mem_nonunits_iff, not_iff_not]
  constructor
  · intro h
    exact h.map _
  · rintro ⟨v, hv⟩
    have hmul : ((y : E) : AlgebraicClosure K) * ((v⁻¹ : (integers K)ˣ) : AlgebraicClosure K) = 1 := by
      have := congrArg (fun z : integers K => (z : AlgebraicClosure K)) v.mul_inv
      simpa [hv] using this
    have hy0 : (y : E) ≠ 0 := by
      intro h0
      have h1 : ((y : E) : AlgebraicClosure K) = 0 := by rw [h0]; rfl
      rw [h1, zero_mul] at hmul
      exact zero_ne_one hmul
    have hinv : ((y : E)⁻¹ : E) ∈ 𝒪[E] := by
      rw [mem_integer_iff_isIntegral]
      have h := (v⁻¹ : (integers K)ˣ).1.2
      have heq : ((v⁻¹ : (integers K)ˣ) : AlgebraicClosure K) =
          algebraMap E (AlgebraicClosure K) ((y : E)⁻¹) := by
        rw [map_inv₀]
        exact eq_inv_of_mul_eq_one_right hmul
      rw [heq] at h
      exact (isIntegral_algHom_iff ((IsScalarTower.toAlgHom K E (AlgebraicClosure K)).restrictScalars
        𝒪[K]) (algebraMap E (AlgebraicClosure K)).injective).1 h
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hy0)⟩

/-- A uniformizer of `𝒪[E]`. -/
noncomputable def ticPi : 𝒪[E] :=
  (IsDiscreteValuationRing.exists_irreducible 𝒪[E]).choose

/-- The element `ticPi` is a uniformizer. -/
theorem irreducible_ticPi : Irreducible (ticPi E) :=
  (IsDiscreteValuationRing.exists_irreducible 𝒪[E]).choose_spec

/-- The uniformizer `ticPi` is not zero. -/
theorem ticPi_ne_zero : ticPi E ≠ 0 := (irreducible_ticPi E).ne_zero

/-- For an automorphism $\tau$ of $E$ over $K$, the quotient $\tau(\varpi) / \varpi$ is a unit of $\mathcal{O}_E$. -/
theorem exists_ticUnit (τ : E ≃ₐ[K] E) : ∃ v : 𝒪[E]ˣ, ticInt E τ (ticPi E) = ticPi E * v := by
  have h : Irreducible (ticInt E τ (ticPi E)) :=
    (MulEquiv.irreducible_iff (ticInt E τ).toMulEquiv).2 (irreducible_ticPi E)
  obtain ⟨v, hv⟩ := IsDiscreteValuationRing.associated_of_irreducible 𝒪[E] (irreducible_ticPi E) h
  exact ⟨v, hv.symm⟩

/-- The unit `τ ϖ / ϖ` of `𝒪[E]`. -/
noncomputable def ticUnit (τ : E ≃ₐ[K] E) : 𝒪[E]ˣ :=
  (exists_ticUnit E τ).choose

/-- The defining property $\tau(\varpi) = \varpi u_\tau$ of `ticUnit`. -/
theorem ticUnit_spec (τ : E ≃ₐ[K] E) : ticInt E τ (ticPi E) = ticPi E * ticUnit E τ :=
  (exists_ticUnit E τ).choose_spec

/-- The cocycle identity $u_{\tau \sigma} = u_\tau \tau(u_\sigma)$. -/
theorem ticUnit_mul (τ σ : E ≃ₐ[K] E) :
    (ticUnit E (τ * σ) : 𝒪[E]) = ticUnit E τ * ticInt E τ (ticUnit E σ) := by
  have h := ticUnit_spec E (τ * σ)
  rw [ticInt_mul, ticUnit_spec, map_mul, ticUnit_spec] at h
  have h2 : ticPi E * (ticUnit E (τ * σ) : 𝒪[E]) =
      ticPi E * (ticUnit E τ * ticInt E τ (ticUnit E σ)) := by
    rw [← h]; ring
  exact mul_left_cancel₀ (ticPi_ne_zero E) h2

/-- The unit of the identity is $1$. -/
theorem ticUnit_one : (ticUnit E 1 : 𝒪[E]) = 1 := by
  have h := ticUnit_spec E 1
  have h2 : ticPi E * (ticUnit E 1 : 𝒪[E]) = ticPi E * 1 := by
    rw [← h, mul_one]; rfl
  exact mul_left_cancel₀ (ticPi_ne_zero E) h2


/-- `Gal(E/K)` acts on `𝒪[E]`. -/
@[instance_reducible]
noncomputable def ticAction : MulSemiringAction (E ≃ₐ[K] E) 𝒪[E] where
  smul τ x := ticInt E τ x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero τ := map_zero (ticInt E τ)
  smul_add τ := map_add (ticInt E τ)
  smul_one τ := map_one (ticInt E τ)
  smul_mul τ := map_mul (ticInt E τ)

attribute [local instance] ticAction

/-- The action of $\mathrm{Gal}(E/K)$ on $\mathcal{O}_E$ is `ticInt`. -/
theorem tic_smul_def (τ : E ≃ₐ[K] E) (x : 𝒪[E]) : τ • x = ticInt E τ x := rfl

/-- An automorphism that fixes `𝒪[E]` is the identity. -/
theorem tic_eq_one_of_fix (g : E ≃ₐ[K] E) (h : ∀ y : 𝒪[E], ticInt E g y = y) : g = 1 := by
  refine AlgEquiv.ext fun z => ?_
  change g z = z
  rcases (valuation E).valuationSubring.mem_or_inv_mem z with hz | hz
  · exact congrArg Subtype.val (h ⟨z, hz⟩)
  · have h1 : g z⁻¹ = z⁻¹ := congrArg Subtype.val (h ⟨z⁻¹, hz⟩)
    rw [map_inv₀] at h1
    simpa using congrArg (·⁻¹) h1

/-- The residue characteristic `p` of `K` is zero in `𝓀[E]`. -/
theorem tic_char_eq_zero : ((ringChar 𝓀[K] : ℕ) : 𝓀[E]) = 0 := by
  have h1 : ((ringChar 𝓀[K] : ℕ) : 𝒪[K]) ∈ 𝓂[K] := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact ringChar.Nat.cast_ringChar
  have h2 : ((ringChar 𝓀[K] : ℕ) : integers K) ∈ prime K := by
    rw [Ideal.mem_of_liesOver (prime K) 𝓂[K], map_natCast] at h1
    exact h1
  have h3 : ((ringChar 𝓀[K] : ℕ) : 𝒪[E]) ∈ 𝓂[E] := by
    rw [tic_mem_maximalIdeal_iff, map_natCast]
    exact h2
  rw [← map_natCast (IsLocalRing.residue 𝒪[E]), IsLocalRing.residue_eq_zero_iff]
  exact h3

/-- The residue field of $E$ has characteristic $p$, the residue characteristic of $K$. -/
theorem tic_charP : CharP 𝓀[E] (ringChar 𝓀[K]) :=
  (CharP.charP_iff_prime_eq_zero (ringChar_residue_prime (K := K))).2 (tic_char_eq_zero E)

/-- A natural number prime to $p$ is a unit of $\mathcal{O}_E$. -/
theorem tic_isUnit_natCast {m : ℕ} (hm : ¬ ringChar 𝓀[K] ∣ m) : IsUnit (m : 𝒪[E]) := by
  by_contra hnu
  have h1 : (m : 𝒪[E]) ∈ 𝓂[E] := hnu
  rw [← IsLocalRing.residue_eq_zero_iff, map_natCast] at h1
  have := tic_charP E
  exact hm ((CharP.cast_eq_zero_iff 𝓀[E] (ringChar 𝓀[K]) m).1 h1)

/-- In `𝓀[E]ˣ`, a `p`-power root of unity is trivial. -/
theorem tic_units_eq_one_of_pow (x : 𝓀[E]ˣ) (b : ℕ) (h : x ^ (ringChar 𝓀[K]) ^ b = 1) : x = 1 := by
  have := tic_charP E
  have : Fact (ringChar 𝓀[K]).Prime := ⟨ringChar_residue_prime (K := K)⟩
  have h1 : ((x : 𝓀[E]) - 1) ^ (ringChar 𝓀[K]) ^ b = 0 := by
    rw [sub_pow_char_pow, one_pow, ← Units.val_pow_eq_pow_val, h, Units.val_one, sub_self]
  exact Units.ext (sub_eq_zero.1 ((pow_eq_zero_iff (pow_ne_zero _
    (ringChar_residue_prime (K := K)).ne_zero)).1 h1))

/-- The near-identity subgroup of `Gal(E/K)`. -/
noncomputable abbrev ticNear : Subgroup (E ≃ₐ[K] E) := wgoNearId (E ≃ₐ[K] E) 𝒪[E]

/-- Near-identity elements of order `p^b m` with `p ∤ m` have order dividing `p^b`. -/
theorem tic_pow_eq_one (g : E ≃ₐ[K] E) (hg : g ∈ ticNear E) {b m : ℕ}
    (hm : ¬ ringChar 𝓀[K] ∣ m) (h : g ^ (ringChar 𝓀[K] ^ b * m) = 1) :
    g ^ ringChar 𝓀[K] ^ b = 1 := by
  apply tic_eq_one_of_fix
  intro y
  have hg' : g ^ ringChar 𝓀[K] ^ b ∈ ticNear E := Subgroup.pow_mem _ hg _
  have hfix : (g ^ ringChar 𝓀[K] ^ b) ^ m • y = y := by
    rw [← pow_mul, h, one_smul]
  exact wgo_smul_eq_of_pow_smul_eq hg' (tic_isUnit_natCast E hm) hfix

end Finite

section Normal

variable (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] [Normal K E]

attribute [local instance] ticAction

/-- The restriction of $w$ to $E$ is compatible with the action of $w$ on the integral closure. -/
theorem ticToInt_ticInt_restrict (w : WeilGroup K) (x : 𝒪[E]) :
    ticToInt E (ticInt E (restrict K E w) x) = toGalois K w • ticToInt E x :=
  Subtype.ext (AlgEquiv.restrictNormal_commutes _ E (x : E))

/-- An element of $I_K$ acts trivially on the residue field of $\bar K$. -/
theorem tic_inertia_sub_mem {w : WeilGroup K} (hw : w ∈ inertia K) (ζ : integers K) :
    toGalois K w • ζ - ζ ∈ prime K := by
  have h1 : residueAut K (toGalois K w) = 1 := by
    have : toGalois K w ∈ Set.range (fun x : inertia K => toGalois K x) := ⟨⟨w, hw⟩, rfl⟩
    rw [range_toGalois_inertia] at this
    exact this
  rw [← Ideal.Quotient.eq, ← residueAut_mk, h1]
  rfl

/-- An element of $I_K$ acts trivially on the residue field of $E$. -/
theorem residue_ticInt_restrict {w : WeilGroup K} (hw : w ∈ inertia K) (x : 𝒪[E]) :
    IsLocalRing.residue 𝒪[E] (ticInt E (restrict K E w) x) = IsLocalRing.residue 𝒪[E] x := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, tic_mem_maximalIdeal_iff,
    map_sub, ticToInt_ticInt_restrict]
  exact tic_inertia_sub_mem hw _

/-- The tame character `I_K → 𝓀[E]ˣ`, `w ↦ w(ϖ)/ϖ mod 𝓂[E]`. -/
noncomputable def ticChar : inertia K →* 𝓀[E]ˣ where
  toFun w := Units.map (IsLocalRing.residue 𝒪[E]).toMonoidHom (ticUnit E (restrict K E w))
  map_one' := by
    ext
    simp [ticUnit_one]
  map_mul' a b := by
    ext
    simp only [Subgroup.coe_mul, map_mul, Units.coe_map, Units.val_mul]
    rw [ticUnit_mul, map_mul]
    congr 1
    exact residue_ticInt_restrict E a.2 _

/-- The value of the tame character in the residue field of $E$. -/
theorem ticChar_val (w : inertia K) :
    (ticChar E w : 𝓀[E]) = IsLocalRing.residue 𝒪[E] (ticUnit E (restrict K E w)) := rfl

/-- The kernel of the tame character is near the identity. -/
theorem ticNear_of_ticChar (w : inertia K) (h : ticChar E w = 1) :
    restrict K E (w : WeilGroup K) ∈ ticNear E := by
  intro x
  set τ := restrict K E (w : WeilGroup K)
  have hv : IsLocalRing.residue 𝒪[E] (ticUnit E τ) = 1 := by
    have := congrArg Units.val h
    rwa [ticChar_val, Units.val_one] at this
  by_cases hx : x = 0
  · exact ⟨0, zero_mem _, by rw [hx, smul_zero, sub_zero, mul_zero]⟩
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx (irreducible_ticPi E)
  refine ⟨(ticInt E τ u * (ticUnit E τ : 𝒪[E]) ^ n - u) * ((u⁻¹ : 𝒪[E]ˣ) : 𝒪[E]), ?_, ?_⟩
  · apply Ideal.mul_mem_right
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_mul, map_pow, hv, one_pow, mul_one,
      residue_ticInt_restrict E w.2, sub_self]
  · have hu : (u : 𝒪[E]) * ((u⁻¹ : 𝒪[E]ˣ) : 𝒪[E]) = 1 := u.mul_inv
    rw [tic_smul_def, map_mul, map_pow, ticUnit_spec]
    linear_combination (-(ticInt E τ u * (ticUnit E τ : 𝒪[E]) ^ n - u) * ticPi E ^ n) * hu

end Normal


section Lift

open scoped Pointwise

attribute [local instance] ticAction

/-- The tame character of $E$ is trivial on the elements that fix $E$. -/
theorem ticChar_eq_one_of_restrict (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    [Normal K E] (w : inertia K) (h : restrict K E (w : WeilGroup K) = 1) : ticChar E w = 1 := by
  ext
  rw [ticChar_val, h, ticUnit_one, map_one, Units.val_one]

/-- An element of $W_K$ restricts to the identity of $E$ exactly when it lies in $W_E$. -/
theorem tic_restrict_eq_one_iff (E : IntermediateField K (AlgebraicClosure K)) [Normal K E]
    (w : WeilGroup K) : restrict K E w = 1 ↔ w ∈ restrictSubgroup K E := by
  rw [restrictSubgroup_eq_ker]
  rfl

/-- The subgroup $W_E$ shrinks when $E$ grows. -/
theorem tic_restrictSubgroup_anti {E E' : IntermediateField K (AlgebraicClosure K)} (h : E ≤ E') :
    restrictSubgroup K E' ≤ restrictSubgroup K E := fun w hw => by
  rw [mem_restrictSubgroup] at hw ⊢
  exact fun x hx => hw x (h hx)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- A finite normal extension containing `E` and a finite set. -/
theorem tic_exists_normal (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    (s : Finset (AlgebraicClosure K)) :
    ∃ E' : IntermediateField K (AlgebraicClosure K), ∃ (_ : FiniteDimensional K E')
      (_ : Normal K E'), E ≤ E' ∧ ∀ x ∈ s, x ∈ E' := by
  have : FiniteDimensional K (IntermediateField.adjoin K (s : Set (AlgebraicClosure K))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  set L := E ⊔ IntermediateField.adjoin K (s : Set (AlgebraicClosure K))
  refine ⟨IntermediateField.normalClosure K L (AlgebraicClosure K), inferInstance, inferInstance,
    le_trans le_sup_left (IntermediateField.le_normalClosure L), fun x hx => ?_⟩
  apply IntermediateField.le_normalClosure L
  exact le_sup_right (a := E) (IntermediateField.subset_adjoin K _ hx)

/-- Near-identity on `𝒪[E']` gives the near-identity condition on the elements of `E'`. -/
theorem tic_near_integers (E' : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E']
    [Normal K E'] (w : WeilGroup K) (hw : restrict K E' w ∈ ticNear E') (x : integers K)
    (hx : (x : AlgebraicClosure K) ∈ E') :
    ∃ m ∈ prime K, (toGalois K w : Field.absoluteGaloisGroup K) • (x : AlgebraicClosure K) - x =
      m * x := by
  have hy : (⟨x, hx⟩ : E') ∈ 𝒪[E'] := by
    rw [mem_integer_iff_isIntegral]
    exact (isIntegral_algHom_iff ((IsScalarTower.toAlgHom K E' (AlgebraicClosure K)).restrictScalars
      𝒪[K]) (algebraMap E' (AlgebraicClosure K)).injective).1 x.2
  set y : 𝒪[E'] := ⟨⟨x, hx⟩, hy⟩
  obtain ⟨a, ha, hay⟩ := hw y
  have hyx : ticToInt E' y = x := Subtype.ext rfl
  refine ⟨ticToInt E' a, (tic_mem_maximalIdeal_iff E' a).1 ha, ?_⟩
  have h := congrArg (fun z => ((ticToInt E' z : integers K) : AlgebraicClosure K)) hay
  simp only [map_sub, map_mul, tic_smul_def, ticToInt_ticInt_restrict, hyx] at h
  exact h

/-- **Lifting.** An element of `I_K` near the identity on `E` agrees on `E` with an element near
the identity on a larger `E'`. -/
theorem tic_lift_step (E E' : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    [Normal K E] [FiniteDimensional K E'] [Normal K E'] (hEE : E ≤ E') {σ : WeilGroup K}
    (hσ : σ ∈ inertia K) (hσE : restrict K E σ ∈ ticNear E) :
    ∃ σ' ∈ inertia K, σ⁻¹ * σ' ∈ restrictSubgroup K E ∧ restrict K E' σ' ∈ ticNear E' := by
  set p := ringChar 𝓀[K]
  have hp : p.Prime := ringChar_residue_prime (K := K)
  set N := orderOf (restrict K E' σ)
  have hN0 : N ≠ 0 := (orderOf_pos _).ne'
  obtain ⟨b, m, hpm, hN⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 p hp.ne_one
  have hσN : σ ^ N ∈ restrictSubgroup K E' := by
    rw [← tic_restrict_eq_one_iff, map_pow]
    exact pow_orderOf_eq_one _
  have hσNE : restrict K E σ ^ (p ^ b * m) = 1 := by
    rw [← map_pow, ← hN, tic_restrict_eq_one_iff]
    exact tic_restrictSubgroup_anti hEE hσN
  have hσb : σ ^ p ^ b ∈ restrictSubgroup K E := by
    rw [← tic_restrict_eq_one_iff, map_pow]
    exact tic_pow_eq_one E _ hσE hpm hσNE
  have co : Nat.Coprime (p ^ b) m := Nat.Coprime.pow_left b ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  obtain ⟨e, he1, he0⟩ := Nat.chineseRemainder co 1 0
  obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd.1 he1.symm)
  obtain ⟨j, rfl⟩ := Nat.modEq_zero_iff_dvd.1 he0
  refine ⟨σ ^ (m * j), (inertia K).pow_mem hσ _, ?_, ?_⟩
  · have h1 : σ⁻¹ * σ ^ (m * j) = (σ ^ p ^ b) ^ c := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_neg_one, ← zpow_add]
      congr 1
    rw [h1]
    exact Subgroup.zpow_mem _ hσb _
  · set x := ticChar E' ⟨σ, hσ⟩
    have hxN : x ^ N = 1 := by
      rw [← map_pow]
      apply ticChar_eq_one_of_restrict
      change restrict K E' (σ ^ N) = 1
      rw [map_pow]
      exact pow_orderOf_eq_one _
    have hxm : x ^ m = 1 := by
      apply tic_units_eq_one_of_pow E' _ b
      rw [← pow_mul, mul_comm, ← hN, hxN]
    apply ticNear_of_ticChar E' ⟨σ ^ (m * j), (inertia K).pow_mem hσ _⟩
    change ticChar E' (⟨σ, hσ⟩ ^ (m * j)) = 1
    rw [map_pow, pow_mul, hxm, one_pow]

/-- The left coset invariance gives closed sets. -/
theorem tic_isClosed_of_mul_mem {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) (hH : IsOpen (H : Set G)) (A : Set G) (hA : ∀ a ∈ A, ∀ h ∈ H, a * h ∈ A) :
    IsClosed A := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro b hb
  refine ⟨b • (H : Set G), ?_, hH.smul b, ⟨1, H.one_mem, by simp⟩⟩
  rintro _ ⟨h, hh, rfl⟩ hbh
  apply hb
  have := hA _ hbh h⁻¹ (H.inv_mem hh)
  simpa [smul_eq_mul, mul_assoc] using this

/-- For a finite extension $E$, the subgroup $W_E \cap I_K$ is open. -/
theorem tic_isOpen_inter (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    IsOpen ((restrictSubgroup K E ⊓ inertia K : Subgroup (WeilGroup K)) : Set (WeilGroup K)) :=
  (isOpen_restrictSubgroup K E).inter (isOpen_inertia K)

/-- **Compactness, first use.** An element of `I_K` near the identity on `E` agrees on `E` with
an element near the identity on all of `integers K`. -/
theorem tic_lift (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    [Normal K E] {σ : WeilGroup K} (hσ : σ ∈ inertia K) (hσE : restrict K E σ ∈ ticNear E) :
    ∃ n, (n ∈ inertia K ∧ ∀ x : integers K, ∃ m ∈ prime K,
      (toGalois K n : Field.absoluteGaloisGroup K) • (x : AlgebraicClosure K) - x = m * x) ∧
      σ⁻¹ * n ∈ restrictSubgroup K E := by
  let C : Finset (AlgebraicClosure K) → Set (WeilGroup K) := fun s =>
    {w | w ∈ inertia K ∧ σ⁻¹ * w ∈ restrictSubgroup K E ∧ ∀ x : integers K,
      (x : AlgebraicClosure K) ∈ s → ∃ m ∈ prime K,
        (toGalois K w : Field.absoluteGaloisGroup K) • (x : AlgebraicClosure K) - x = m * x}
  have hanti : Antitone C := fun s t hst w hw =>
    ⟨hw.1, hw.2.1, fun x hx => hw.2.2 x (hst hx)⟩
  have hne : ∀ s, (C s).Nonempty := by
    intro s
    obtain ⟨E', _, _, hEE, hs⟩ := tic_exists_normal E s
    obtain ⟨σ', hσ'I, hσ'E, hσ'N⟩ := tic_lift_step E E' hEE hσ hσE
    exact ⟨σ', hσ'I, hσ'E, fun x hx => tic_near_integers E' σ' hσ'N x (hs _ hx)⟩
  have hcl : ∀ s, IsClosed (C s) := by
    intro s
    obtain ⟨E', _, _, hEE, hs⟩ := tic_exists_normal E s
    refine tic_isClosed_of_mul_mem _ (tic_isOpen_inter E') _ ?_
    rintro w ⟨hwI, hwE, hwx⟩ h ⟨hhE, hhI⟩
    refine ⟨(inertia K).mul_mem hwI hhI, ?_, fun x hx => ?_⟩
    · rw [← mul_assoc]
      exact (restrictSubgroup K E).mul_mem hwE (tic_restrictSubgroup_anti hEE hhE)
    · obtain ⟨m, hm, hmx⟩ := hwx x hx
      refine ⟨m, hm, ?_⟩
      rw [map_mul, mul_smul, (mem_restrictSubgroup K E' h).1 hhE _ (hs _ hx)]
      exact hmx
  have hcpt : ∀ s, IsCompact (C s) := fun s =>
    (isCompact_inertia K).of_isClosed_subset (hcl s) fun w hw => hw.1
  obtain ⟨n, hn⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    hanti.directed_ge hne hcpt hcl
  rw [Set.mem_iInter] at hn
  refine ⟨n, ⟨(hn ∅).1, fun x => (hn {(x : AlgebraicClosure K)}).2.2 x (Finset.mem_singleton_self _)⟩,
    (hn ∅).2.1⟩

/-- **Cyclicity at a finite level.** -/
theorem tic_exists_gen (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    [Normal K E] : ∃ t ∈ inertia K, ∀ i ∈ inertia K, ∃ n ∈ wildInertia K, ∃ k : ℤ,
      (n * t ^ k)⁻¹ * i ∈ restrictSubgroup K E := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ticChar E).range)
  obtain ⟨t0, ht0⟩ := MonoidHom.mem_range.1 g.2
  refine ⟨t0, t0.2, fun i hi => ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨ticChar E ⟨i, hi⟩, MonoidHom.mem_range.2 ⟨_, rfl⟩⟩)
  have hk' : ticChar E t0 ^ k = ticChar E ⟨i, hi⟩ := by
    rw [ht0]
    exact congrArg Subtype.val hk
  set σI : inertia K := ⟨i, hi⟩ * (t0 ^ k)⁻¹
  have hσ : ticChar E σI = 1 := by
    rw [map_mul, map_inv, map_zpow, hk', mul_inv_cancel]
  obtain ⟨n, hnS, hnE⟩ := tic_lift E σI.2 (ticNear_of_ticChar E σI hσ)
  refine ⟨n, Subgroup.subset_normalClosure hnS, k, ?_⟩
  have hN : (restrictSubgroup K E).Normal := inferInstance
  have h1 := hN.conj_mem _ (Subgroup.inv_mem _ hnE) ((t0 : WeilGroup K) ^ k)⁻¹
  convert h1 using 1
  simp only [σI, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow]
  group

/-- An open subgroup contains `W_E ∩ I_K` for a finite extension `E`. -/
theorem tic_exists_finite_sub (U : Subgroup (WeilGroup K)) (hU : IsOpen (U : Set (WeilGroup K))) :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∀ w ∈ restrictSubgroup K E, w ∈ inertia K → w ∈ U := by
  have hU1 : (U : Set (WeilGroup K)) ∈ nhds (1 : WeilGroup K) := hU.mem_nhds U.one_mem
  rw [nhds_eq, Filter.mem_inf_iff] at hU1
  obtain ⟨t1, ht1, t2, ht2, hUt⟩ := hU1
  rw [Filter.mem_comap, map_one] at ht1
  obtain ⟨V, hV, hVt⟩ := ht1
  obtain ⟨E, hE, hEV⟩ := (krullTopology_mem_nhds_one_iff K (AlgebraicClosure K) V).1 hV
  rw [Filter.mem_comap] at ht2
  obtain ⟨t3, ht3, ht3t⟩ := ht2
  refine ⟨E, hE, fun w hw hwI => ?_⟩
  rw [← SetLike.mem_coe, hUt]
  refine ⟨hVt (hEV hw), ht3t ?_⟩
  change toResidue K w ∈ t3
  rw [show toResidue K w = 1 from hwI, ← map_one (toResidue K)]
  exact Filter.mem_pure.1 ht3

end Lift

variable (K) in
/-- **The tame inertia group is procyclic** (`Langlands.LocalGL2.TameInertiaProcyclic`). -/
theorem tameInertiaProcyclic_holds : TameInertiaProcyclic K := by
  let W : Finset (AlgebraicClosure K) → Subgroup (WeilGroup K) := fun s =>
    restrictSubgroup K (IntermediateField.adjoin K (s : Set (AlgebraicClosure K)))
  let G : Finset (AlgebraicClosure K) → Set (WeilGroup K) := fun s =>
    {t | t ∈ inertia K ∧ ∀ i ∈ inertia K, ∃ n ∈ wildInertia K, ∃ k : ℤ, (n * t ^ k)⁻¹ * i ∈ W s}
  have hW : ∀ s (E' : IntermediateField K (AlgebraicClosure K)), (∀ x ∈ s, x ∈ E') →
      restrictSubgroup K E' ≤ W s := fun s E' hs =>
    tic_restrictSubgroup_anti (IntermediateField.adjoin_le_iff.2 fun x hx => hs x hx)
  have hanti : Antitone G := by
    intro s t hst w ⟨hwI, hw⟩
    refine ⟨hwI, fun i hi => ?_⟩
    obtain ⟨n, hn, k, hk⟩ := hw i hi
    exact ⟨n, hn, k, hW s _ (fun x hx => IntermediateField.subset_adjoin K _ (hst hx)) hk⟩
  have hne : ∀ s, (G s).Nonempty := by
    intro s
    obtain ⟨E', _, _, -, hs⟩ := tic_exists_normal ⊥ s
    obtain ⟨t, ht, h⟩ := tic_exists_gen E'
    refine ⟨t, ht, fun i hi => ?_⟩
    obtain ⟨n, hn, k, hk⟩ := h i hi
    exact ⟨n, hn, k, hW s E' hs hk⟩
  have hcl : ∀ s, IsClosed (G s) := by
    intro s
    obtain ⟨E', _, _, -, hs⟩ := tic_exists_normal ⊥ s
    refine tic_isClosed_of_mul_mem _ (tic_isOpen_inter E') _ ?_
    rintro t ⟨htI, ht⟩ u ⟨huE, huI⟩
    refine ⟨(inertia K).mul_mem htI huI, fun i hi => ?_⟩
    obtain ⟨n, hn, k, hk⟩ := ht i hi
    refine ⟨n, hn, k, ?_⟩
    have hq : (QuotientGroup.mk (t * u) : WeilGroup K ⧸ restrictSubgroup K E') = QuotientGroup.mk t := by
      rw [QuotientGroup.eq]
      simpa using (restrictSubgroup K E').inv_mem huE
    have hv : (t ^ k)⁻¹ * (t * u) ^ k ∈ restrictSubgroup K E' := by
      rw [← QuotientGroup.eq]
      change QuotientGroup.mk' _ (t ^ k) = QuotientGroup.mk' _ ((t * u) ^ k)
      rw [map_zpow, map_zpow]
      exact congrArg (· ^ k) hq.symm
    have h2 := (W s).mul_mem (hW s E' hs ((restrictSubgroup K E').inv_mem hv)) hk
    convert h2 using 1
    group
  have hcpt : ∀ s, IsCompact (G s) := fun s =>
    (isCompact_inertia K).of_isClosed_subset (hcl s) fun w hw => hw.1
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed G
    hanti.directed_ge hne hcpt hcl
  rw [Set.mem_iInter] at ht
  refine ⟨t, (ht ∅).1, fun U hU i hi => ?_⟩
  obtain ⟨E, hE, hsub⟩ := tic_exists_finite_sub U hU
  obtain ⟨s, hs⟩ := IntermediateField.fg_of_fg_toSubalgebra E
    (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.1 hE))
  obtain ⟨n, hn, k, hk⟩ := (ht s).2 i hi
  refine ⟨n, hn, k, hsub _ ?_ ?_⟩
  · rw [← hs]
    exact hk
  · have hnI := wildInertia_le_inertia K hn
    exact (inertia K).mul_mem ((inertia K).inv_mem ((inertia K).mul_mem hnI
      ((inertia K).zpow_mem (ht ∅).1 k))) hi

end Langlands.LocalGL2
