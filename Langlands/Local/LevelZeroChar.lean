/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.MinimalPairs

/-!
# Characters of level zero and their reductions

A character $\xi$ of $E^\times$ that is trivial on $U^1_E$ factors through the reduction map $U^0_E \to k_E^\times$. This file builds that map and the induced character of $k_E^\times$.

For a quadratic unramified extension $L / K$, the Galois conjugation of $L$ reduces to the Frobenius of $k_L / k_K$. We prove that a character of $U^0_L / U^1_L$ that does not factor through the norm reduces to a regular character of $k_L^\times$. This holds in every residue characteristic.

## Main definitions

* `residueUnits`: the reduction map $U^0_E \to k_E^\times$.
* `residueChar`: the character of $k_E^\times$ induced by a character trivial on $U^1_E$.
* `residueAlgEquiv`: the automorphism of $k_E$ induced by an automorphism of $E / F$.

## Main results

* `residueChar_residueUnits`: the induced character agrees with $\xi$ on $U^0_E$.
* `residueChar_ne_comp_frob`: the reduction of a level zero character that does not factor through the norm is regular.
-/

namespace Langlands.LocalGL2

open LocalGL1 ValuativeRel

section Residue

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

/-- An element of $U^0_E$ lies in $\mathcal{O}_E$. -/
theorem mem_integer_of_mem_unitFilt_zero {x : Eˣ} (hx : x ∈ unitFilt E 0) : (x : E) ∈ 𝒪[E] := by
  rw [← SetLike.mem_coe, ← ordBall_zero_eq_integer]
  exact mem_ordBall_of_le x.ne_zero hx.1.ge

/-- An element of $E^\times$ lies in $U^0_E$ exactly when it has order $0$. -/
theorem mem_unitFilt_zero_iff {x : Eˣ} : x ∈ unitFilt E 0 ↔ ord E (x : E) = 0 := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rw [Nat.cast_zero, ordBall_zero_eq_integer]
  refine sub_mem ?_ (one_mem _)
  rw [← SetLike.mem_coe, ← ordBall_zero_eq_integer]
  exact mem_ordBall_of_le x.ne_zero h.ge

/-- The inverse of an element of $U^0_E$ lies in $\mathcal{O}_E$. -/
theorem inv_mem_integer_of_mem_unitFilt_zero {x : Eˣ} (hx : x ∈ unitFilt E 0) :
    ((x⁻¹ : Eˣ) : E) ∈ 𝒪[E] :=
  mem_integer_of_mem_unitFilt_zero (inv_mem hx)

/-- The map $U^0_E \to \mathcal{O}_E^\times$. -/
noncomputable def toIntegerUnits : unitFilt E 0 →* 𝒪[E]ˣ where
  toFun x := ⟨⟨((x : Eˣ) : E), mem_integer_of_mem_unitFilt_zero x.2⟩,
    ⟨(x⁻¹ : Eˣ), inv_mem_integer_of_mem_unitFilt_zero x.2⟩,
    Subtype.ext (Units.mul_inv _), Subtype.ext (Units.inv_mul _)⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

/-- The reduction map $U^0_E \to k_E^\times$. -/
noncomputable def residueUnits : unitFilt E 0 →* 𝓀[E]ˣ :=
  (Units.map (IsLocalRing.residue 𝒪[E] : 𝒪[E] →* 𝓀[E])).comp toIntegerUnits

/-- The value of the reduction map is the residue class. -/
theorem val_residueUnits (x : unitFilt E 0) :
    ((residueUnits x : 𝓀[E]ˣ) : 𝓀[E]) =
      IsLocalRing.residue 𝒪[E] ⟨((x : Eˣ) : E), mem_integer_of_mem_unitFilt_zero x.2⟩ := rfl

/-- An element of $\mathcal{O}_E$ outside $\mathfrak{p}_E$ has order $0$. -/
theorem ord_eq_zero_of_not_mem {a : 𝒪[E]} (ha : a ∉ 𝓂[E]) : ord E (a : E) = 0 := by
  have ha0 : (a : E) ≠ 0 := fun h => ha (by
    rw [show a = 0 from Subtype.ext h]; exact zero_mem _)
  have h0 : (a : E) ∈ ordBall E 0 := by
    rw [ordBall_zero_eq_integer]; exact a.2
  rw [mem_ordBall_of_ne_zero ha0] at h0
  have h1 : ¬ (a : E) ∈ ordBall E 1 := fun h => ha ((mem_ordBall_one_iff a).1 h)
  rw [mem_ordBall_of_ne_zero ha0] at h1
  omega

/-- The reduction map $U^0_E \to k_E^\times$ is surjective. -/
theorem residueUnits_surjective : Function.Surjective (residueUnits (E := E)) := by
  intro z
  obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (z : 𝓀[E])
  have hm : a ∉ 𝓂[E] := by
    rw [← IsLocalRing.residue_eq_zero_iff, ha]; exact z.ne_zero
  have ha0 : (a : E) ≠ 0 := fun h => hm (by
    rw [show a = 0 from Subtype.ext h]; exact zero_mem _)
  have hord := ord_eq_zero_of_not_mem hm
  have hx : Units.mk0 (a : E) ha0 ∈ unitFilt E 0 := mem_unitFilt_zero_iff.2 hord
  refine ⟨⟨_, hx⟩, Units.ext ?_⟩
  rw [val_residueUnits, ← ha]
  rfl

/-- The kernel of the reduction map is $U^1_E$. -/
theorem residueUnits_eq_one_iff (x : unitFilt E 0) :
    residueUnits x = 1 ↔ (x : Eˣ) ∈ unitFilt E 1 := by
  rw [← Units.val_eq_one, val_residueUnits, ← sub_eq_zero, ← map_one (IsLocalRing.residue 𝒪[E]),
    ← map_sub, IsLocalRing.residue_eq_zero_iff, ← mem_ordBall_one_iff, mem_unitFilt]
  exact ⟨fun h => ⟨x.2.1, h⟩, fun h => h.2⟩

/-- The kernel of the reduction map is $U^1_E$. -/
theorem ker_residueUnits :
    (residueUnits (E := E)).ker = (unitFilt E 1).subgroupOf (unitFilt E 0) := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, residueUnits_eq_one_iff]

variable (ξ : Eˣ →* ℂˣ)

/-- **The character of $k_E^\times$ of a character of level zero.** If $\xi$ is trivial on $U^1_E$, then $\xi$ on $U^0_E$ factors through $U^0_E / U^1_E = k_E^\times$. -/
noncomputable def residueChar (h : unitFilt E 1 ≤ ξ.ker) : 𝓀[E]ˣ →* ℂˣ :=
  (QuotientGroup.lift _ (ξ.comp (unitFilt E 0).subtype) (by
    intro x hx
    rw [MonoidHom.mem_ker, residueUnits_eq_one_iff] at hx
    exact h hx)).comp
    (QuotientGroup.quotientKerEquivOfSurjective _ residueUnits_surjective).symm.toMonoidHom

/-- The character of $k_E^\times$ at the residue class of $x \in U^0_E$ is $\xi(x)$. -/
theorem residueChar_residueUnits (h : unitFilt E 1 ≤ ξ.ker) (x : unitFilt E 0) :
    residueChar ξ h (residueUnits x) = ξ x := by
  have he : (QuotientGroup.quotientKerEquivOfSurjective _ residueUnits_surjective).symm
      (residueUnits x) = (x : unitFilt E 0 ⧸ (residueUnits (E := E)).ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  simp only [residueChar, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom, he]
  rfl

end Residue

section Conj

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Valuation.HasExtension (valuation F) (valuation E)]

/-- The restriction of an $F$-automorphism $j$ of $E$ to $\mathcal{O}_E$. -/
noncomputable def integerEquiv (j : E ≃ₐ[F] E) : 𝒪[E] ≃+* 𝒪[E] where
  toFun x := ⟨j (x : E), map_mem_integer j x.2⟩
  invFun x := ⟨j.symm (x : E), map_mem_integer j.symm x.2⟩
  left_inv x := Subtype.ext (j.symm_apply_apply (x : E))
  right_inv x := Subtype.ext (j.apply_symm_apply (x : E))
  map_mul' x y := Subtype.ext (map_mul j (x : E) y)
  map_add' x y := Subtype.ext (map_add j (x : E) y)


/-- **The reduction of an automorphism.** An $F$-automorphism $j$ of $E$ induces a $k_F$-automorphism $\bar j$ of $k_E$. -/
noncomputable def residueAlgEquiv (j : E ≃ₐ[F] E) : 𝓀[E] ≃ₐ[𝓀[F]] 𝓀[E] :=
  { IsLocalRing.ResidueField.mapEquiv (integerEquiv j) with
    commutes' := by
      intro c
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
      change IsLocalRing.ResidueField.map (integerEquiv j : 𝒪[E] →+* 𝒪[E])
        (IsLocalRing.residue 𝒪[E] (algebraMap 𝒪[F] 𝒪[E] a)) = _
      rw [IsLocalRing.ResidueField.map_residue]
      have h : (integerEquiv j : 𝒪[E] →+* 𝒪[E]) (algebraMap 𝒪[F] 𝒪[E] a) =
          algebraMap 𝒪[F] 𝒪[E] a :=
        Subtype.ext (j.commutes (a : F))
      rw [h]
      rfl }

/-- The reduction of $j$ at a residue class is the residue class of $j$. -/
theorem residueAlgEquiv_residue (j : E ≃ₐ[F] E) (x : 𝒪[E]) :
    residueAlgEquiv j (IsLocalRing.residue 𝒪[E] x) =
      IsLocalRing.residue 𝒪[E] ⟨j (x : E), map_mem_integer j x.2⟩ := rfl

end Conj

section Regular

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [Valuation.HasExtension (valuation F) (valuation E)]

/-- If a character $\theta$ of $k_E^\times$ is invariant under the Frobenius of $k_E / k_F$, then it is invariant under each $k_F$-automorphism of $k_E$. -/
theorem apply_map_eq_of_frob [Fintype 𝓀[F]] (θ : 𝓀[E]ˣ →* ℂˣ)
    (hθ : θ = θ.comp (Units.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[F] 𝓀[E] : 𝓀[E] →* 𝓀[E])))
    (τ : 𝓀[E] ≃ₐ[𝓀[F]] 𝓀[E]) (z : 𝓀[E]ˣ) : θ (Units.map (τ : 𝓀[E] →* 𝓀[E]) z) = θ z := by
  obtain ⟨n, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow 𝓀[F] 𝓀[E]).2 τ
  dsimp only
  induction (n : ℕ) generalizing z with
  | zero => rfl
  | succ m ih =>
    set f := FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[F] 𝓀[E]
    have h := DFunLike.congr_fun hθ z
    rw [MonoidHom.comp_apply] at h
    calc θ (Units.map ((f ^ (m + 1) : 𝓀[E] ≃ₐ[𝓀[F]] 𝓀[E]) : 𝓀[E] →* 𝓀[E]) z)
        = θ (Units.map ((f ^ m : 𝓀[E] ≃ₐ[𝓀[F]] 𝓀[E]) : 𝓀[E] →* 𝓀[E])
            (Units.map (f : 𝓀[E] →* 𝓀[E]) z)) := by
          congr 1
      _ = θ (Units.map (f : 𝓀[E] →* 𝓀[E]) z) := ih _
      _ = θ z := h.symm

/-- **Level zero minimal characters give regular characters** (BH 19.1). Let $E/F$ be unramified and let $\xi$ be a character of $E^\times$ that is trivial on $U^1_E$ and whose restriction to $U^0_E$ does not factor through $N_{E/F}$. Then the character $\theta$ of $k_E^\times$ of $\xi$ is not invariant under the Frobenius of $k_E / k_F$. -/
theorem residueChar_ne_comp_frob [Fintype 𝓀[F]] (hu : IsUnramifiedExt F E) {ξ : Eˣ →* ℂˣ}
    (h1 : unitFilt E 1 ≤ ξ.ker)
    (hmin : ¬ ∃ φ : Fˣ →* ℂˣ, ∀ u ∈ unitFilt E 0, ξ u = φ (normUnits F E u)) :
    residueChar ξ h1 ≠ (residueChar ξ h1).comp (Units.map
      (FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[F] 𝓀[E] : 𝓀[E] →* 𝓀[E])) := by
  intro hθ
  apply hmin
  refine (exists_factor_iff (unitFilt E 0) ξ).2 fun u _ hN => ?_
  obtain ⟨y, rfl⟩ := exists_eq_div_galConj hN
  set π : Eˣ := Units.map (algebraMap F E : F →* E) (unif F) with hπ
  set y0 : Eˣ := y * π ^ (-ord E (y : E)) with hy0
  have hσπ : galConjUnits F E π = π := Units.ext ((galConj F E).commutes _)
  have hdiv : y / galConjUnits F E y = y0 / galConjUnits F E y0 := by
    rw [hy0, map_mul, map_zpow, hσπ, mul_div_mul_right_eq_div]
  have hπo : ord E (π : E) = 1 := by
    change ord E (algebraMap F E (unif F : F)) = 1
    rw [hu, ord_unif]
  have hm0 : y0 ∈ unitFilt E 0 := by
    rw [mem_unitFilt_zero_iff, hy0, Units.val_mul, Units.val_zpow_eq_zpow_val,
      ord_mul y.ne_zero (zpow_ne_zero _ π.ne_zero), ord_zpow, hπo]
    ring
  have hm1 : galConjUnits F E y0 ∈ unitFilt E 0 := (unitsMap_mem_unitFilt_iff _ _ _).2 hm0
  have hres : residueUnits ⟨galConjUnits F E y0, hm1⟩ =
      Units.map ((residueAlgEquiv (galConj F E) : 𝓀[E] ≃ₐ[𝓀[F]] 𝓀[E]) : 𝓀[E] →* 𝓀[E])
        (residueUnits ⟨y0, hm0⟩) := Units.ext rfl
  have hξ0 := residueChar_residueUnits ξ h1 ⟨y0, hm0⟩
  have hξ1 := residueChar_residueUnits ξ h1 ⟨_, hm1⟩
  rw [hres, apply_map_eq_of_frob _ hθ, hξ0] at hξ1
  rw [hdiv, map_div, ← hξ1, div_self']

end Regular

end Langlands.LocalGL2
