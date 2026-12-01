/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.EvenLevelDegree
import Langlands.Statements.HeisenbergWeil

/-!
# The theorem of Stone and von Neumann over a finite field

Let $F$ be a finite field of odd characteristic, $B$ a nondegenerate alternating form on a finite dimensional $F$-space $W$, and $\psi$ a nontrivial character of $F$. This file proves that the Heisenberg group `Langlands.HeisenbergWeil.Heis B` has an irreducible representation on which the center acts by $\psi$, that its dimension $d$ satisfies $d^2 = |W|$, and that it is unique up to isomorphism. These are parts 1 and 3 of `Langlands.HeisenbergWeilFinite`.

## Main definitions

* `Langlands.HeisenbergWeil.centerSubgroup`: the center $\{0\} \times F$ of `Heis B`.
* `Langlands.HeisenbergWeil.IsLagrangian`: a subspace $L$ with $L^\perp = L$.
* `Langlands.HeisenbergWeil.lagSubgroup`: the subgroup $L \times F$ of `Heis B`.
* `Langlands.HeisenbergWeil.lagChar`: the character $(l, a) \mapsto \psi(a)$ of $L \times F$.
* `Langlands.HeisenbergWeil.svnRep`: the Schrödinger model, the representation of `Heis B` induced from `lagChar`.

## Main results

* `Langlands.HeisenbergWeil.exists_isLagrangian`: an alternating form has a Lagrangian subspace.
* `Langlands.HeisenbergWeil.card_quotient_sq`: $|W / L|^2 = |W|$ for a Lagrangian $L$ of a nondegenerate form.
* `Langlands.HeisenbergWeil.isHeisenbergDatum`: $(\{0\} \times F, L \times F, \psi)$ is a Heisenberg datum in the sense of `Langlands.Heisenberg.IsHeisenbergDatum`.
* `Langlands.HeisenbergWeil.isHeisenbergRep_svnRep`: the Schrödinger model is a Heisenberg representation with central character $\psi$.
* `Langlands.HeisenbergWeil.finrank_svnRep_sq`: its dimension $d$ satisfies $d^2 = |W|$.
* `Langlands.HeisenbergWeil.exists_equiv_svnRep`: each Heisenberg representation with central character $\psi$ is isomorphic to it.
* `Langlands.HeisenbergWeil.stoneVonNeumann`: parts 1 and 3 of `Langlands.HeisenbergWeilFinite`.

## Proof notes

The commutator of $x$ and $y$ in `Heis B` is $(0, 2 B(x, y))$. A maximal isotropic subspace $L$ is Lagrangian: if $w \in L^\perp$ is not in $L$, then $L + F w$ is isotropic. The subgroup $L \times F$ is abelian, so $\psi$ of the second coordinate is a character of it. Since $2 \ne 0$ and $\psi \ne 1$, the pairing $\psi(2 B(\cdot, \cdot))$ is nondegenerate on $W / L \times L$, and we apply `Langlands.Heisenberg`. The map $w \mapsto B(w, \cdot)|_L$ identifies $W / L$ with the dual of $L$, so $|W / L| = |L|$ and $|W| = |W/L|^2$.

## Still open

* Part 2 of `Langlands.HeisenbergWeilFinite`, the extension of the Heisenberg representation to the symplectic group (the Weil representation).

## References

* P. Gérardin, Weil representations associated to finite fields, J. Algebra 46 (1977), section 1.
* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, 15.6 and 16.
-/

universe u v w

namespace Langlands.HeisenbergWeil

open Heisenberg

open scoped commutatorElement

variable {F : Type u} {W : Type v} [Field F] [AddCommGroup W] [Module F W]
  {B : LinearMap.BilinForm F W}

section Group

/-- The first coordinate of a product. -/
@[simp] theorem mul_w (x y : Heis B) : (x * y).w = x.w + y.w := rfl

/-- The second coordinate of a product. -/
@[simp] theorem mul_z (x y : Heis B) : (x * y).z = x.z + y.z + B x.w y.w := rfl

/-- The first coordinate of $1$. -/
@[simp] theorem one_w : (1 : Heis B).w = 0 := rfl

/-- The second coordinate of $1$. -/
@[simp] theorem one_z : (1 : Heis B).z = 0 := rfl

/-- The first coordinate of an inverse. -/
@[simp] theorem inv_w (x : Heis B) : x⁻¹.w = -x.w := rfl

/-- The second coordinate of an inverse. -/
@[simp] theorem inv_z (x : Heis B) : x⁻¹.z = -x.z + B x.w x.w := rfl

/-- The first coordinate of a commutator is $0$. -/
@[simp] theorem commutator_w (x y : Heis B) : ⁅x, y⁆.w = 0 := by
  rw [commutatorElement_def]
  simp only [mul_w, inv_w]
  abel

/-- The second coordinate of a commutator is $B(x, y) - B(y, x)$. -/
theorem commutator_z (x y : Heis B) : ⁅x, y⁆.z = B x.w y.w - B y.w x.w := by
  rw [commutatorElement_def]
  simp only [mul_z, mul_w, inv_z, inv_w, map_add, map_neg, LinearMap.add_apply,
    LinearMap.neg_apply]
  ring

/-- For an alternating form the second coordinate of a commutator is $2 B(x, y)$. -/
theorem commutator_z_of_isAlt (hB : B.IsAlt) (x y : Heis B) :
    ⁅x, y⁆.z = 2 * B x.w y.w := by
  rw [commutator_z, ← hB.neg_eq]
  ring

/-- The Heisenberg group of a finite space over a finite field is finite. -/
instance [Finite F] [Finite W] : Finite (Heis B) :=
  Finite.of_injective (fun x : Heis B => (x.w, x.z)) fun x y h => by
    ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

variable (B) in
/-- The center $\{0\} \times F$ of `Heis B`. -/
def centerSubgroup : Subgroup (Heis B) where
  carrier := {x | x.w = 0}
  one_mem' := rfl
  mul_mem' {x y} hx hy := by
    change x.w + y.w = 0
    rw [hx, hy, add_zero]
  inv_mem' {x} hx := by
    change -x.w = 0
    rw [hx, neg_zero]

/-- Membership in the center. -/
theorem mem_centerSubgroup {x : Heis B} : x ∈ centerSubgroup B ↔ x.w = 0 := Iff.rfl

/-- The element `center a` lies in the center. -/
theorem center_mem (a : F) : (center a : Heis B) ∈ centerSubgroup B := rfl

/-- An element of the center commutes with everything. -/
theorem conj_of_mem_center (a : Heis B) {b : Heis B} (hb : b ∈ centerSubgroup B) :
    a * b * a⁻¹ = b := by
  rw [mem_centerSubgroup] at hb
  ext
  · simp [hb]
  · simp only [mul_z, mul_w, inv_z, inv_w, hb, map_zero, map_neg, add_zero]
    ring

instance : (centerSubgroup B).Normal :=
  ⟨fun b hb a => by rw [conj_of_mem_center a hb]; exact hb⟩

end Group

section Lagrangian

variable (B) in
/-- A subspace $L$ of $W$ is Lagrangian for $B$ if $w \in L$ exactly when $B(w, l) = 0$ for all $l \in L$, that is $L^\perp = L$. -/
def IsLagrangian (L : Submodule F W) : Prop :=
  ∀ w, w ∈ L ↔ ∀ l ∈ L, B w l = 0

/-- **Lagrangian subspaces exist.** An alternating form on a finite dimensional space has a Lagrangian subspace: a maximal isotropic subspace. -/
theorem exists_isLagrangian [FiniteDimensional F W] (hB : B.IsAlt) :
    ∃ L : Submodule F W, IsLagrangian B L := by
  let S : Set (Submodule F W) := {L | ∀ x ∈ L, ∀ y ∈ L, B x y = 0}
  have h0 : (⊥ : Submodule F W) ∈ S := fun x hx y _ => by
    rw [(Submodule.mem_bot F).1 hx, map_zero, LinearMap.zero_apply]
  obtain ⟨L, hL, hmax⟩ := (wellFounded_gt (α := Submodule F W)).has_min S ⟨⊥, h0⟩
  refine ⟨L, fun w => ⟨fun hw l hl => hL w hw l hl, fun hw => ?_⟩⟩
  by_contra hwL
  refine hmax (L ⊔ F ∙ w) (fun x hx y hy => ?_) ?_
  · obtain ⟨l, hl, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨l', hl', z', hz', rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hz'
    have h1 : B l w = 0 := by rw [← hB.neg_eq, hw l hl, neg_zero]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hL l hl l' hl',
      h1, hw l' hl', hB.self_eq_zero, smul_zero, add_zero]
  · exact lt_of_le_of_ne le_sup_left fun h => hwL (h ▸ Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self w))

/-- On a Lagrangian subspace the form vanishes. -/
theorem IsLagrangian.apply_eq_zero {L : Submodule F W} (hL : IsLagrangian B L) {x y : W}
    (hx : x ∈ L) (hy : y ∈ L) : B x y = 0 :=
  (hL x).1 hx y hy

/-- **The size of $W / L$.** For a Lagrangian subspace $L$ of a nondegenerate form on a finite space, $|W / L|^2 = |W|$. -/
theorem card_quotient_sq [Finite F] [FiniteDimensional F W] (hnd : B.Nondegenerate)
    {L : Submodule F W} (hL : IsLagrangian B L) : Nat.card (W ⧸ L) ^ 2 = Nat.card W := by
  have : Finite W := Module.finite_of_finite F
  let φ : W →ₗ[F] Module.Dual F L := L.subtype.dualMap ∘ₗ B
  have hker : LinearMap.ker φ = L := by
    ext w
    rw [LinearMap.mem_ker, hL w]
    constructor
    · intro h l hl
      exact LinearMap.congr_fun h ⟨l, hl⟩
    · intro h
      ext l
      exact h l l.2
  let B' : W →ₗ[F] Module.Dual F W := B
  have hBinj : Function.Injective B' := by
    rw [← LinearMap.ker_eq_bot]
    exact LinearMap.separatingLeft_iff_ker_eq_bot.1 hnd.1
  have hfr : Module.finrank F W = Module.finrank F (Module.Dual F W) :=
    Subspace.dual_finrank_eq.symm
  have hBsurj : Function.Surjective B' :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hBinj
  have hφ : Function.Surjective φ :=
    (LinearMap.dualMap_surjective_of_injective (f := L.subtype) Subtype.val_injective).comp hBsurj
  let e₁ : (W ⧸ L) ≃ₗ[F] Module.Dual F L :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hφ)
  let e₂ : Module.Dual F L ≃ₗ[F] L :=
    LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq
  have hc : Nat.card (W ⧸ L) = Nat.card L := Nat.card_congr (e₁.trans e₂).toEquiv
  rw [Submodule.card_eq_card_quotient_mul_card L, sq, ← hc]

end Lagrangian

section Datum

variable {L : Submodule F W}

variable (B L) in
/-- The subgroup $L \times F$ of `Heis B`. -/
def lagSubgroup : Subgroup (Heis B) where
  carrier := {x | x.w ∈ L}
  one_mem' := L.zero_mem
  mul_mem' hx hy := L.add_mem hx hy
  inv_mem' hx := L.neg_mem hx

/-- Membership in `lagSubgroup`. -/
theorem mem_lagSubgroup {x : Heis B} : x ∈ lagSubgroup B L ↔ x.w ∈ L := Iff.rfl

/-- The value $\psi(a)$ as a unit. -/
def unitOf (ψ : AddChar F ℂ) (a : F) : ℂˣ :=
  ⟨ψ a, ψ (-a), by rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one],
    by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]⟩

/-- The value of `unitOf`. -/
@[simp] theorem coe_unitOf (ψ : AddChar F ℂ) (a : F) : (unitOf ψ a : ℂ) = ψ a := rfl

/-- The character $(l, a) \mapsto \psi(a)$ of $L \times F$ for a Lagrangian $L$. -/
def lagChar (hL : IsLagrangian B L) (ψ : AddChar F ℂ) : lagSubgroup B L →* ℂˣ where
  toFun x := unitOf ψ (x : Heis B).z
  map_one' := Units.ext (AddChar.map_zero_eq_one ψ)
  map_mul' x y := Units.ext <| by
    simp only [Subgroup.coe_mul, mul_z, Units.val_mul, coe_unitOf,
      hL.apply_eq_zero x.2 y.2, add_zero, AddChar.map_add_eq_mul]

/-- The value of `lagChar`. -/
@[simp] theorem coe_lagChar (hL : IsLagrangian B L) (ψ : AddChar F ℂ) (x : lagSubgroup B L) :
    (lagChar hL ψ x : ℂ) = ψ (x : Heis B).z := rfl

/-- If $\psi \ne 1$ and $u \ne 0$, then $\psi(s u) \ne 1$ for some $s$. -/
theorem exists_ne_one {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {u : F} (hu : u ≠ 0) :
    ∃ s : F, ψ (s * u) ≠ 1 := by
  obtain ⟨t, ht⟩ := AddChar.ne_one_iff.1 hψ
  exact ⟨t * u⁻¹, by rwa [mul_assoc, inv_mul_cancel₀ hu, mul_one]⟩

/-- **The Heisenberg datum.** For a Lagrangian $L$ and $\psi \ne 1$, the triple $(\{0\} \times F, L \times F, \psi)$ satisfies the hypotheses of `Langlands.Heisenberg.IsHeisenbergDatum`. -/
theorem isHeisenbergDatum (h2 : (2 : F) ≠ 0) (hB : B.IsAlt) (hnd : B.Nondegenerate)
    (hL : IsLagrangian B L) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    IsHeisenbergDatum (centerSubgroup B) (lagSubgroup B L) (lagChar hL ψ) where
  le x hx := by
    rw [mem_lagSubgroup, (mem_centerSubgroup.1 hx)]
    exact L.zero_mem
  comm_mem x y := commutator_w x y
  conj_eq a b hb := congrArg (lagChar hL ψ) (Subtype.ext (conj_of_mem_center a hb))
  max a ha := by
    by_contra haL
    obtain ⟨l, hl, hal⟩ : ∃ l ∈ L, B a.w l ≠ 0 := by
      by_contra hc
      push Not at hc
      exact haL ((hL a.w).2 hc)
    obtain ⟨s, hs⟩ := exists_ne_one hψ (mul_ne_zero h2 hal)
    have := congrArg Units.val (ha ⟨⟨s • l, 0⟩, L.smul_mem s hl⟩)
    rw [coe_lagChar, Units.val_one] at this
    apply hs
    rw [← this]
    change ψ (s * (2 * B a.w l)) = ψ ⁅a, (⟨s • l, 0⟩ : Heis B)⁆.z
    rw [commutator_z_of_isAlt hB, map_smul, smul_eq_mul]
    ring_nf
  nondeg c hc := by
    rw [mem_centerSubgroup]
    by_contra hc0
    obtain ⟨v, hv⟩ : ∃ v, B (c : Heis B).w v ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hc0 (hnd.1 _ h')
    have hv' : B v (c : Heis B).w ≠ 0 := by
      rw [← hB.neg_eq]
      exact neg_ne_zero.2 hv
    obtain ⟨s, hs⟩ := exists_ne_one hψ (mul_ne_zero h2 hv')
    have := congrArg Units.val (hc ⟨s • v, 0⟩)
    rw [coe_lagChar, Units.val_one] at this
    apply hs
    rw [← this]
    change ψ (s * (2 * B v (c : Heis B).w)) = ψ ⁅(⟨s • v, 0⟩ : Heis B), (c : Heis B)⁆.z
    rw [commutator_z_of_isAlt hB, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring_nf

/-- The index of $L \times F$ in `Heis B` is $|W / L|$. -/
theorem index_lagSubgroup : (lagSubgroup B L).index = Nat.card (W ⧸ L) := by
  let f : Heis B →* Multiplicative (W ⧸ L) :=
    { toFun := fun x => Multiplicative.ofAdd (L.mkQ x.w)
      map_one' := by simp
      map_mul' := fun x y => by simp [← ofAdd_add] }
  have hf : Function.Surjective f := fun q => by
    obtain ⟨w, hw⟩ := L.mkQ_surjective (Multiplicative.toAdd q)
    refine ⟨⟨w, 0⟩, ?_⟩
    change Multiplicative.ofAdd (L.mkQ w) = q
    rw [hw]
    rfl
  have hk : f.ker = lagSubgroup B L := by
    ext x
    rw [MonoidHom.mem_ker, mem_lagSubgroup]
    simp [f, ← ofAdd_zero, Submodule.Quotient.mk_eq_zero]
  rw [Subgroup.index, ← hk, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv]
  rfl

end Datum

/-- An irreducible representation acts on a nonzero space. -/
theorem nontrivial_of_isIrreducible {V : Type*} [AddCommGroup V] [Module ℂ V] {G : Type*}
    [Monoid G] {ρ : Representation ℂ G V} (hρ : ρ.IsIrreducible) : Nontrivial V := by
  by_contra hV
  rw [not_nontrivial_iff_subsingleton] at hV
  apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
  exact Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)

section Model

variable [Finite F] [Finite W] {L : Submodule F W}

instance : (centerSubgroup B).FiniteIndex := Subgroup.finiteIndex_of_finite

variable (hL : IsLagrangian B L) (ψ : AddChar F ℂ)

/-- **The Schrödinger model.** The representation of `Heis B` induced from the character `lagChar` of $L \times F$. -/
noncomputable def svnRep : Representation ℂ (Heis B) (Heisenberg.indSpace (lagChar hL ψ)) :=
  indRep (lagChar hL ψ)

variable {hL ψ}
variable (h2 : (2 : F) ≠ 0) (hB : B.IsAlt) (hnd : B.Nondegenerate) (hψ : ψ ≠ 1)
include h2 hB hnd hψ

/-- The Schrödinger model is a Heisenberg representation with central character $\psi$. -/
theorem isHeisenbergRep_svnRep : IsHeisenbergRep ψ (svnRep hL ψ) := by
  have hd := isHeisenbergDatum h2 hB hnd hL hψ
  refine ⟨hd.isIrreducible_indRep, fun a => ?_⟩
  rw [svnRep, hd.indRep_of_mem (center a) (center_mem a)]
  rfl

/-- The dimension $d$ of the Schrödinger model satisfies $d^2 = |W|$, so $d = q^n$ when $\dim W = 2n$. -/
theorem finrank_svnRep_sq :
    Module.finrank ℂ (Heisenberg.indSpace (lagChar hL ψ)) ^ 2 = Nat.card W := by
  have : FiniteDimensional F W := Module.Finite.of_finite
  rw [(isHeisenbergDatum h2 hB hnd hL hψ).finrank_indSpace, index_lagSubgroup,
    card_quotient_sq hnd hL]

/-- **Uniqueness (Stone and von Neumann).** Each Heisenberg representation with central character $\psi$ is isomorphic to the Schrödinger model. -/
theorem exists_equiv_svnRep {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Heis B) V} (hρ : IsHeisenbergRep ψ ρ) :
    ∃ e : Heisenberg.indSpace (lagChar hL ψ) ≃ₗ[ℂ] V,
      ∀ (h : Heis B) (v : Heisenberg.indSpace (lagChar hL ψ)), e (svnRep hL ψ h v) = ρ h (e v) := by
  have hd := isHeisenbergDatum h2 hB hnd hL hψ
  have := nontrivial_of_isIrreducible hρ.1
  have := hρ.1
  have := hd.isIrreducible_indRep
  obtain ⟨T, hT⟩ := hd.exists_intertwiningMap_ne_zero ρ fun b hb => by
    have hb' : b = center b.z := by
      ext
      · exact hb
      · rfl
    rw [show ρ b = ρ (center b.z) from congrArg ρ hb', hρ.2 b.z]
    rfl
  have hbij : Function.Bijective T := by
    refine (Representation.IsIrreducible.bijective_or_eq_zero T).resolve_right fun h0 => hT ?_
    rw [h0]
    rfl
  let e := LinearEquiv.ofBijective T.toLinearMap hbij
  refine ⟨e.symm, fun h v => ?_⟩
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  change svnRep hL ψ h v = T (ρ h (e.symm v))
  rw [T.isIntertwining]
  change svnRep hL ψ h v = svnRep hL ψ h (e (e.symm v))
  rw [LinearEquiv.apply_symm_apply]

end Model

/-- **Stone and von Neumann over a finite field** (parts 1 and 3 of `Langlands.HeisenbergWeilFinite`). Let $F$ be a finite field of odd characteristic, $B$ a nondegenerate alternating form on a finite dimensional $F$-space $W$, and $\psi \ne 1$ a character of $F$. Then `Heis B` has a Heisenberg representation $\rho$ with central character $\psi$, its dimension $d$ satisfies $d^2 = |W|$, and each Heisenberg representation with central character $\psi$ is isomorphic to $\rho$. -/
theorem stoneVonNeumann [Finite F] [FiniteDimensional F W] (hF : ringChar F ≠ 2) (hB : B.IsAlt)
    (hnd : B.Nondegenerate) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module ℂ V)
      (ρ : Representation ℂ (Heis B) V),
      IsHeisenbergRep ψ ρ ∧ Module.finrank ℂ V ^ 2 = Nat.card W ∧
      ∀ (V' : Type w) [AddCommGroup V'] [Module ℂ V'] (ρ' : Representation ℂ (Heis B) V'),
        IsHeisenbergRep ψ ρ' → ∃ e : V ≃ₗ[ℂ] V', ∀ (h : Heis B) (v : V), e (ρ h v) = ρ' h (e v) := by
  have : Finite W := Module.finite_of_finite F
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  obtain ⟨L, hL⟩ := exists_isLagrangian hB
  exact ⟨Heisenberg.indSpace (lagChar hL ψ), inferInstance, inferInstance, svnRep hL ψ,
    isHeisenbergRep_svnRep h2 hB hnd hψ, finrank_svnRep_sq h2 hB hnd hψ,
    fun _ _ _ _ hρ' => exists_equiv_svnRep h2 hB hnd hψ hρ'⟩

end Langlands.HeisenbergWeil
