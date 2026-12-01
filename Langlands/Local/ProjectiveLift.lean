/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Transfer
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Lifting a projective action to a linear one

Let $\rho$ be an irreducible representation of a group $H$ on a finite dimensional complex space $V$ of dimension $N$, and let a group $G$ act on $H$ by automorphisms. Suppose that each $g \in G$ has an intertwiner $T_g$, that is $T_g \rho(h) = \rho(g h) T_g$. By Schur's lemma $T_g$ is unique up to a scalar, so $g \mapsto T_g$ is a projective representation. This file proves that it lifts to a linear representation $\omega$ of $G$ when it lifts on a subgroup $P$ of index prime to $N$.

## Main definitions

* `Langlands.ProjectiveLift.scal`: the scalar operators, as units of $\mathrm{End}(V)$.
* `Langlands.ProjectiveLift.Intw`: the property that $T$ is an intertwiner for $g$, that is $T \rho(h) = \rho(g h) T$ for all $h$.
* `Langlands.ProjectiveLift.hatG`: the group $\hat G$ of pairs $(g, T)$ with $T$ an intertwiner for $g$ and $\det T = 1$.
* `Langlands.ProjectiveLift.phi`: the character $(g, T) \mapsto T \tau(g)^{-1}$ of the preimage of $P$ in $\hat G$.

## Main results

* `Langlands.ProjectiveLift.exists_scalar`: Schur's lemma, in the form that an operator that commutes with $\rho$ is a scalar.
* `Langlands.ProjectiveLift.exists_rep`: if there is an intertwiner for each $g \in G$, and a representation of a subgroup $P$ of index prime to $N$ by intertwiners, then there is a representation $\omega$ of $G$ by intertwiners.

## Proof notes

Let $\hat G$ be the group of pairs $(g, T)$ with $T$ an intertwiner for $g$ and $\det T = 1$. It maps onto $G$, and by Schur's lemma the kernel is the group of scalars $\zeta$ with $\zeta^N = 1$. Over $P$ the given representation $\tau$ gives a homomorphism $\phi$ from the preimage of $P$ to $\mathbb{C}^\times$: the scalar $T \tau(g)^{-1}$. Its transfer $\hat G \to \mathbb{C}^\times$ sends a central scalar $\zeta$ to $\zeta^{[G : P]}$. Since $[G : P]$ is prime to $N$, a power $c$ of the transfer is the identity on the kernel. Then $(g, T) \mapsto c(g, T)^{-1} T$ is trivial on the kernel, so it factors through $G$.

## Still open

* Nothing in this file.

## References

* I. M. Isaacs, Character theory of finite groups, Academic Press (1976), Chapter 11 (projective representations).
* P. Gérardin, Weil representations associated to finite fields, J. Algebra 46 (1977).
-/

namespace Langlands

namespace ProjectiveLift

open Module

variable {H G V : Type*} [Group H] [Group G] [AddCommGroup V] [Module ℂ V]

/-- The scalar $c$ as a unit of $\mathrm{End}(V)$. -/
noncomputable def scal : ℂˣ →* (Module.End ℂ V)ˣ :=
  Units.map (algebraMap ℂ (Module.End ℂ V)).toMonoidHom

/-- The operator `scal c` is $c$ times the identity. -/
@[simp] theorem coe_scal (c : ℂˣ) : ((scal c : (Module.End ℂ V)ˣ) : Module.End ℂ V) = (c : ℂ) • 1 := by
  simp [scal, Algebra.algebraMap_eq_smul_one]

/-- A scalar operator commutes with each operator. -/
theorem scal_comm (c : ℂˣ) (T : Module.End ℂ V) :
    ((scal c : (Module.End ℂ V)ˣ) : Module.End ℂ V) * T = T * (scal c : (Module.End ℂ V)ˣ) := by
  simp

/-- On a nonzero space, distinct scalars give distinct operators. -/
theorem scal_injective [Nontrivial V] : Function.Injective (scal : ℂˣ → (Module.End ℂ V)ˣ) := by
  intro a b h
  have h' := congrArg (fun u : (Module.End ℂ V)ˣ => (u : Module.End ℂ V)) h
  simp only [scal, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] at h'
  exact Units.ext ((algebraMap ℂ (Module.End ℂ V)).injective h')

variable (ρ : Representation ℂ H V) (act : G →* MulAut H)

/-- $T$ intertwines $\rho$ with $\rho \circ g$: $T \rho(h) = \rho(g h) T$ for all $h$. -/
def Intw (g : G) (T : (Module.End ℂ V)ˣ) : Prop :=
  ∀ h, (T : Module.End ℂ V) * ρ h = ρ (act g h) * T

variable {ρ act}

/-- The product of intertwiners for $g$ and $g'$ is an intertwiner for $g g'$. -/
theorem Intw.mul {g g' : G} {T T' : (Module.End ℂ V)ˣ} (hT : Intw ρ act g T)
    (hT' : Intw ρ act g' T') : Intw ρ act (g * g') (T * T') := by
  intro h
  rw [Units.val_mul, mul_assoc, hT' h, ← mul_assoc, hT, map_mul, MulAut.mul_apply, mul_assoc]

/-- The inverse of an intertwiner for $g$ is an intertwiner for $g^{-1}$. -/
theorem Intw.inv {g : G} {T : (Module.End ℂ V)ˣ} (hT : Intw ρ act g T) :
    Intw ρ act g⁻¹ T⁻¹ := by
  intro h
  have e := hT (act g⁻¹ h)
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at e
  calc (↑T⁻¹ : Module.End ℂ V) * ρ h = ↑T⁻¹ * (ρ h * ↑T) * ↑T⁻¹ := by
        rw [mul_assoc _ (ρ h * ↑T), mul_assoc (ρ h), Units.mul_inv, mul_one]
    _ = ↑T⁻¹ * (↑T * ρ (act g⁻¹ h)) * ↑T⁻¹ := by rw [e]
    _ = ρ (act g⁻¹ h) * ↑T⁻¹ := by rw [← mul_assoc, Units.inv_mul, one_mul]

/-- A scalar multiple of an intertwiner for $g$ is an intertwiner for $g$. -/
theorem Intw.scal {g : G} {T : (Module.End ℂ V)ˣ} (hT : Intw ρ act g T) (c : ℂˣ) :
    Intw ρ act g (scal c * T) := by
  intro h
  rw [Units.val_mul, mul_assoc, hT h, ← mul_assoc, ← mul_assoc, scal_comm]

/-- An intertwiner for $1$ is an operator that commutes with $\rho$. -/
theorem intw_one_iff {T : (Module.End ℂ V)ˣ} :
    Intw ρ act 1 T ↔ ∀ h, (T : Module.End ℂ V) * ρ h = ρ h * T := by
  simp [Intw]

variable [FiniteDimensional ℂ V]

/-- **Schur's lemma.** An invertible operator that commutes with an irreducible $\rho$ is a nonzero scalar. -/
theorem exists_scalar (hρ : ρ.IsIrreducible) {T : (Module.End ℂ V)ˣ}
    (hT : ∀ h, (T : Module.End ℂ V) * ρ h = ρ h * T) : ∃ c : ℂˣ, T = scal c := by
  have := hρ
  let f : Representation.IntertwiningMap ρ ρ :=
    { toLinearMap := (T : Module.End ℂ V)
      isIntertwining' := hT }
  obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 f
  have hTc : (T : Module.End ℂ V) = c • 1 := by
    ext v
    have := congrArg (fun F : Representation.IntertwiningMap ρ ρ => F v) hc
    simpa [f] using this.symm
  have hV : Nontrivial V := by
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
    exact Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hTc
  exact ⟨Units.mk0 c hc0, Units.ext (by simp [hTc])⟩

omit [FiniteDimensional ℂ V] in
/-- A scalar unit commutes with each unit of $\mathrm{End}(V)$. -/
theorem scal_comm_units (c : ℂˣ) (T : (Module.End ℂ V)ˣ) : scal c * T = T * scal c :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, scal_comm])

omit [FiniteDimensional ℂ V] in
/-- The determinant of the scalar $c$ is $c^N$. -/
theorem det_scal (c : ℂˣ) :
    LinearMap.det ((scal c : (Module.End ℂ V)ˣ) : Module.End ℂ V) = (c : ℂ) ^ finrank ℂ V := by
  rw [coe_scal, LinearMap.det_smul, Module.End.one_eq_id, LinearMap.det_id, mul_one]

variable (ρ act) in
/-- The group $\hat G$ of pairs $(g, T)$ with $T$ an intertwiner for $g$ and $\det T = 1$. -/
def hatG : Subgroup (G × (Module.End ℂ V)ˣ) where
  carrier := {x | Intw ρ act x.1 x.2 ∧ LinearMap.det (x.2 : Module.End ℂ V) = 1}
  one_mem' := ⟨fun h => by simp, by simp⟩
  mul_mem' := fun {x y} hx hy => ⟨hx.1.mul hy.1, by
    change LinearMap.det ((x.2 * y.2 : (Module.End ℂ V)ˣ) : Module.End ℂ V) = 1
    rw [Units.val_mul, map_mul, hx.2, hy.2, one_mul]⟩
  inv_mem' := fun {x} hx => ⟨hx.1.inv, by
    change LinearMap.det ((x.2⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) = 1
    have := congrArg LinearMap.det (Units.val_mul x.2 x.2⁻¹).symm
    rw [mul_inv_cancel, Units.val_one, map_one, map_mul, hx.2, one_mul] at this
    exact this⟩

variable (ρ act) in
/-- The projection $\hat G \to G$. -/
def proj : hatG ρ act →* G := (MonoidHom.fst _ _).comp (hatG ρ act).subtype

omit [FiniteDimensional ℂ V] in
/-- The formula for `proj`. -/
theorem proj_apply (x : hatG ρ act) : proj ρ act x = (x : G × (Module.End ℂ V)ˣ).1 := rfl

omit [FiniteDimensional ℂ V] in
/-- An irreducible representation acts on a nonzero space. -/
theorem nontrivial_of_irreducible (hρ : ρ.IsIrreducible) : Nontrivial V := by
  by_contra hV
  rw [not_nontrivial_iff_subsingleton] at hV
  apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
  exact Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)

/-- The projection $\hat G \to G$ is onto when each $g$ has an intertwiner. -/
theorem proj_surjective (hρ : ρ.IsIrreducible)
    (hT : ∀ g, ∃ T : (Module.End ℂ V)ˣ, Intw ρ act g T) : Function.Surjective (proj ρ act) := by
  have := nontrivial_of_irreducible (ρ := ρ) hρ
  intro g
  obtain ⟨T, hT⟩ := hT g
  have hd : LinearMap.det (T : Module.End ℂ V) ≠ 0 := by
    intro h0
    have := congrArg LinearMap.det (Units.val_mul T T⁻¹).symm
    rw [mul_inv_cancel, Units.val_one, map_one, map_mul, h0, zero_mul] at this
    exact zero_ne_one this
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (LinearMap.det (T : Module.End ℂ V))⁻¹
    (Module.finrank_pos (R := ℂ) (M := V))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (Module.finrank_pos (R := ℂ) (M := V)).ne'] at hc
    exact inv_ne_zero hd hc.symm
  refine ⟨⟨(g, scal (Units.mk0 c hc0) * T), hT.scal _, ?_⟩, rfl⟩
  rw [Units.val_mul, map_mul, det_scal, Units.val_mk0, hc, inv_mul_cancel₀ hd]

/-- An element of $\hat G$ over $1$ is a scalar $\zeta$ with $\zeta^N = 1$. -/
theorem exists_root (hρ : ρ.IsIrreducible) {x : G × (Module.End ℂ V)ˣ} (hx : x ∈ hatG ρ act)
    (h1 : x.1 = 1) : ∃ ζ : ℂˣ, x.2 = scal ζ ∧ ζ ^ finrank ℂ V = 1 := by
  have h := hx.1
  rw [h1] at h
  obtain ⟨ζ, hζ⟩ := exists_scalar hρ (intw_one_iff.1 h)
  refine ⟨ζ, hζ, Units.ext ?_⟩
  have := hx.2
  rw [hζ, det_scal] at this
  simpa using this

/-- An element of $\hat G$ over $1$ is central. -/
theorem commute_of_fst_eq_one (hρ : ρ.IsIrreducible) (x y : hatG ρ act)
    (h1 : (x : G × (Module.End ℂ V)ˣ).1 = 1) : Commute y x := by
  obtain ⟨ζ, hζ, -⟩ := exists_root hρ x.2 h1
  apply Subtype.ext
  apply Prod.ext
  · change (y : G × (Module.End ℂ V)ˣ).1 * (x : G × (Module.End ℂ V)ˣ).1 =
      (x : G × (Module.End ℂ V)ˣ).1 * (y : G × (Module.End ℂ V)ˣ).1
    rw [h1, mul_one, one_mul]
  · change (y : G × (Module.End ℂ V)ˣ).2 * (x : G × (Module.End ℂ V)ˣ).2 =
      (x : G × (Module.End ℂ V)ˣ).2 * (y : G × (Module.End ℂ V)ˣ).2
    rw [hζ, scal_comm_units]

variable {P : Subgroup G} {τ : P →* Module.End ℂ V}

variable (P) in
/-- The preimage of $P$ in $\hat G$. -/
def hatP : Subgroup (hatG ρ act) := P.comap (proj ρ act)

omit [FiniteDimensional ℂ V] in
/-- For $(g, T)$ over $P$, the operator $T \tau(g)^{-1}$ commutes with $\rho$. -/
theorem intw_div (hτ : ∀ (g : P) h, τ g * ρ h = ρ (act g h) * τ g) (y : hatP (ρ := ρ) (act := act) P) :
    Intw ρ act 1 (((y : hatG ρ act) : G × (Module.End ℂ V)ˣ).2 *
      (τ.toHomUnits ⟨((y : hatG ρ act) : G × (Module.End ℂ V)ˣ).1, y.2⟩)⁻¹) := by
  have h1 : Intw ρ act (y : hatG ρ act).1.1 (y : hatG ρ act).1.2 := (y : hatG ρ act).2.1
  have h2 : Intw ρ act (y : hatG ρ act).1.1
      (τ.toHomUnits ⟨((y : hatG ρ act) : G × (Module.End ℂ V)ˣ).1, y.2⟩) := fun h =>
    hτ ⟨_, y.2⟩ h
  have := h1.mul h2.inv
  rwa [mul_inv_cancel] at this

variable (hρ : ρ.IsIrreducible) (hτ : ∀ (g : P) h, τ g * ρ h = ρ (act g h) * τ g)

/-- The scalar $T \tau(g)^{-1}$ of $(g, T)$ in the preimage of $P$. -/
noncomputable def phiFun (y : hatP (ρ := ρ) (act := act) P) : ℂˣ :=
  Classical.choose (exists_scalar hρ (intw_one_iff.1 (intw_div hτ y)))

/-- The scalar `phiFun y` is $T \tau(g)^{-1}$ for $y = (g, T)$. -/
theorem scal_phiFun (y : hatP (ρ := ρ) (act := act) P) :
    scal (phiFun hρ hτ y) = ((y : hatG ρ act) : G × (Module.End ℂ V)ˣ).2 *
      (τ.toHomUnits ⟨((y : hatG ρ act) : G × (Module.End ℂ V)ˣ).1, y.2⟩)⁻¹ :=
  (Classical.choose_spec (exists_scalar hρ (intw_one_iff.1 (intw_div hτ y)))).symm

/-- The homomorphism $(g, T) \mapsto T \tau(g)^{-1}$ from the preimage of $P$ to $\mathbb{C}^\times$. -/
noncomputable def phi : hatP (ρ := ρ) (act := act) P →* ℂˣ where
  toFun := phiFun hρ hτ
  map_one' := by
    have := nontrivial_of_irreducible (ρ := ρ) hρ
    apply scal_injective (V := V)
    rw [scal_phiFun, map_one]
    change (1 : (Module.End ℂ V)ˣ) * (τ.toHomUnits 1)⁻¹ = 1
    rw [map_one, inv_one, one_mul]
  map_mul' y y' := by
    have := nontrivial_of_irreducible (ρ := ρ) hρ
    apply scal_injective (V := V)
    rw [map_mul, scal_phiFun, scal_phiFun, scal_phiFun]
    change ((y : hatG ρ act).1.2 * (y' : hatG ρ act).1.2) *
      (τ.toHomUnits (⟨(y : hatG ρ act).1.1, y.2⟩ * ⟨(y' : hatG ρ act).1.1, y'.2⟩))⁻¹ = _
    rw [map_mul, mul_inv_rev, mul_assoc, ← mul_assoc (y' : hatG ρ act).1.2, ← scal_phiFun hρ hτ y',
      ← mul_assoc, ← scal_comm_units, mul_assoc, ← scal_phiFun hρ hτ y, scal_comm_units]

/-- On an element of $\hat P$ over $1$, `phi` is the scalar of the element. -/
theorem scal_phi_of_fst_eq_one (y : hatP (ρ := ρ) (act := act) P)
    (h1 : ((y : hatG ρ act) : G × (Module.End ℂ V)ˣ).1 = 1) :
    scal (phi hρ hτ y) = ((y : hatG ρ act) : G × (Module.End ℂ V)ˣ).2 := by
  change scal (phiFun hρ hτ y) = _
  rw [scal_phiFun]
  have : (⟨((y : hatG ρ act) : G × (Module.End ℂ V)ˣ).1, y.2⟩ : P) = 1 := Subtype.ext h1
  rw [this, map_one, inv_one, mul_one]

omit [FiniteDimensional ℂ V] in
/-- The index of $\hat P$ in $\hat G$ is the index of $P$ in $G$. -/
theorem index_hatP (hsurj : Function.Surjective (proj ρ act)) :
    (hatP (ρ := ρ) (act := act) P).index = P.index :=
  P.index_comap_of_surjective hsurj

/-- The transfer of `phi` sends an element over $1$ with scalar $\zeta$ to $\zeta^{[G : P]}$. -/
theorem transfer_phi_of_fst_eq_one [(hatP (ρ := ρ) (act := act) P).FiniteIndex]
    (hsurj : Function.Surjective (proj ρ act))
    (x : hatG ρ act) (h1 : (x : G × (Module.End ℂ V)ˣ).1 = 1) (ζ : ℂˣ)
    (hζ : (x : G × (Module.End ℂ V)ˣ).2 = scal ζ) :
    (phi hρ hτ).transfer x = ζ ^ P.index := by
  have := nontrivial_of_irreducible (ρ := ρ) hρ
  rw [MonoidHom.transfer_eq_pow (phi hρ hτ) x (fun k g₀ _ => by
    rw [mul_assoc, ← ((commute_of_fst_eq_one hρ x g₀ h1).pow_right k).eq, ← mul_assoc,
      inv_mul_cancel, one_mul])]
  apply scal_injective (V := V)
  rw [scal_phi_of_fst_eq_one]
  · change (x : G × (Module.End ℂ V)ˣ).2 ^ _ = _
    rw [hζ, index_hatP hsurj, map_pow]
  · change (x : G × (Module.End ℂ V)ˣ).1 ^ _ = 1
    rw [h1, one_pow]

omit [FiniteDimensional ℂ V] in
/-- A homomorphism $x \mapsto \mathrm{scal}(c(x))^{-1} T_x$ on $\hat G$, for a character $c$ of $\hat G$. -/
noncomputable def twist (c : hatG ρ act →* ℂˣ) : hatG ρ act →* (Module.End ℂ V)ˣ where
  toFun x := (scal (c x))⁻¹ * (x : G × (Module.End ℂ V)ˣ).2
  map_one' := by simp
  map_mul' x y := by
    change (scal (c (x * y)))⁻¹ * ((x : G × (Module.End ℂ V)ˣ).2 * (y : G × (Module.End ℂ V)ˣ).2) =
      (scal (c x))⁻¹ * (x : G × (Module.End ℂ V)ˣ).2 * ((scal (c y))⁻¹ * (y : G × (Module.End ℂ V)ˣ).2)
    rw [map_mul c, map_mul scal, mul_inv_rev, ← map_inv scal (c y),
      scal_comm_units (c y)⁻¹ (scal (c x))⁻¹, mul_assoc, mul_assoc]
    congr 1
    rw [← mul_assoc, ← mul_assoc, scal_comm_units]

include hρ hτ in
/-- **The lift of a projective representation.** Let $\rho$ be an irreducible representation of $H$ and let $G$ act on $H$. Suppose each $g \in G$ has an intertwiner $T$ from $\rho$ to $\rho \circ g$, and that a subgroup $P$ of finite index prime to $\dim V$ has such intertwiners forming a representation $\tau$. Then there is a representation $\omega$ of $G$ on $V$ with $\omega(g) \rho(h) = \rho(g h) \omega(g)$. -/
theorem exists_rep (hT : ∀ g, ∃ T : (Module.End ℂ V)ˣ, Intw ρ act g T) [P.FiniteIndex]
    (hP : Nat.Coprime P.index (Module.finrank ℂ V)) :
    ∃ ω : Representation ℂ G V, ∀ g h, ω g * ρ h = ρ (act g h) * ω g := by
  have := nontrivial_of_irreducible (ρ := ρ) hρ
  have hsurj := proj_surjective hρ hT
  have : (hatP (ρ := ρ) (act := act) P).FiniteIndex :=
    ⟨by rw [index_hatP hsurj]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  let c : hatG ρ act →* ℂˣ :=
    (zpowGroupHom (Nat.gcdA P.index (Module.finrank ℂ V))).comp (phi hρ hτ).transfer
  have hc : ∀ x : hatG ρ act, (x : G × (Module.End ℂ V)ˣ).1 = 1 →
      (x : G × (Module.End ℂ V)ˣ).2 = scal (c x) := by
    intro x h1
    obtain ⟨ζ, hζ, hN⟩ := exists_root hρ x.2 h1
    have hg := Nat.gcd_eq_gcd_ab P.index (Module.finrank ℂ V)
    rw [hP.gcd_eq_one] at hg
    have e : (P.index : ℤ) * Nat.gcdA P.index (Module.finrank ℂ V) =
        1 - Module.finrank ℂ V * Nat.gcdB P.index (Module.finrank ℂ V) := by
      push_cast at hg
      linarith
    have : c x = ζ := by
      change ((phi hρ hτ).transfer x) ^ Nat.gcdA P.index (Module.finrank ℂ V) = ζ
      rw [transfer_phi_of_fst_eq_one hρ hτ hsurj x h1 ζ hζ, ← zpow_natCast, ← zpow_mul, e,
        zpow_sub, zpow_one, zpow_mul, zpow_natCast, hN, one_zpow, inv_one, mul_one]
    rw [hζ, this]
  have hker : (proj ρ act).ker ≤ (twist c).ker := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    change (scal (c x))⁻¹ * (x : G × (Module.End ℂ V)ˣ).2 = 1
    rw [hc x hx, inv_mul_cancel]
  let ωU : G →* (Module.End ℂ V)ˣ := (QuotientGroup.lift _ (twist c) hker).comp
    (QuotientGroup.quotientKerEquivOfSurjective (proj ρ act) hsurj).symm.toMonoidHom
  refine ⟨(Units.coeHom (Module.End ℂ V)).comp ωU, fun g h => ?_⟩
  obtain ⟨x, rfl⟩ := hsurj g
  have hx : ωU (proj ρ act x) = twist c x := by
    change QuotientGroup.lift _ (twist c) hker
      ((QuotientGroup.quotientKerEquivOfSurjective (proj ρ act) hsurj).symm (proj ρ act x)) = _
    have e1 : (QuotientGroup.quotientKerEquivOfSurjective (proj ρ act) hsurj).symm (proj ρ act x) =
        ((x : hatG ρ act) : hatG ρ act ⧸ (proj ρ act).ker) :=
      (MulEquiv.symm_apply_eq _).2 rfl
    rw [e1]
    rfl
  change ((ωU (proj ρ act x) : (Module.End ℂ V)ˣ) : Module.End ℂ V) * ρ h =
    ρ (act (proj ρ act x) h) * ((ωU (proj ρ act x) : (Module.End ℂ V)ˣ) : Module.End ℂ V)
  rw [hx]
  exact (x.2.1.scal (c x)⁻¹) h

end ProjectiveLift

end Langlands
