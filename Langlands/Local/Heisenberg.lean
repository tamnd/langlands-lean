/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.IntegralDomain
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Langlands.Local.CIndAdmissible

/-!
# Heisenberg representations

Let $A$ be a group with subgroups $B \le C$, where $B$ is normal of finite index and contains every commutator. Let $\chi$ be a character of $C$ whose restriction to $B$ is invariant under conjugation by $A$. Assume that the pairing $(a, c) \mapsto \chi([a, c])$ is nondegenerate on $A/C \times C/B$: if $\chi([a, c]) = 1$ for all $c \in C$ then $a \in C$, and if $\chi([a, c]) = 1$ for all $a \in A$ then $c \in B$. So $C$ is a polarization of $A/B$ for the commutator pairing of $\chi|_B$.

This file proves that the representation $\eta = \mathrm{Ind}_C^A \chi$ is irreducible, and that each representation of $A$ on which $B$ acts through $\chi|_B$ has a nonzero $A$-map to $\eta$. This is the Heisenberg representation of [BH, 15.6] in the form needed for simple types of even level.

## Main definitions

* `Langlands.Heisenberg.IsHeisenbergDatum`: the hypotheses on $(B, C, \chi)$.
* `Langlands.Heisenberg.IsHeisenbergDatum.pair`: the commutator pairing $(a, c) \mapsto \chi([a, c])$.
* `Langlands.Heisenberg.indSpace`: the space of functions $f$ on $A$ with $f(c x) = \chi(c) f(x)$.
* `Langlands.Heisenberg.indRep`: the action of $A$ on `indSpace` by right translation.
* `Langlands.Heisenberg.toInd`: the $A$-map $w \mapsto (x \mapsto \mu(\rho(x) w))$ attached to a $\chi$-eigenform $\mu$.

## Main results

* `Langlands.Heisenberg.exists_extend`: a character of $B$ that is trivial on the commutators of $C$ extends to $C$.
* `Langlands.Heisenberg.IsHeisenbergDatum.exists_eigenForm`: if $B$ acts on $W \neq 0$ through $\chi|_B$, then $W$ has a nonzero linear form $\mu$ with $\mu(\rho(c) w) = \chi(c) \mu(w)$ for $c \in C$.
* `Langlands.Heisenberg.IsHeisenbergDatum.isIrreducible_indRep`: $\eta$ is irreducible.
* `Langlands.Heisenberg.IsHeisenbergDatum.finiteDimensional_indSpace`: $\eta$ has finite dimension.
* `Langlands.Heisenberg.IsHeisenbergDatum.finrank_indSpace`: $\dim \eta = [A : C]$.
* `Langlands.Heisenberg.IsHeisenbergDatum.indRep_of_mem`: $B$ acts on $\eta$ through $\chi|_B$.
* `Langlands.Heisenberg.IsHeisenbergDatum.exists_intertwiningMap_ne_zero`: each representation on which $B$ acts through $\chi|_B$ has a nonzero $A$-map to $\eta$.

## Proof notes

For a representation $\rho$ on which $B$ acts through $\chi$, put $T(c) = \chi(c)^{-1} \rho(c)$. This is a representation of the finite group $C/B$, and $P = \sum_{q \in C/B} T(q)$ satisfies $P T(c) = P$. Conjugation by $\rho(a)$ multiplies $T(c)$ by $\chi([a, c])$. If $P = 0$, then $\sum_q \chi([a, q]) T(q) = 0$ for each $a$. Summing over $a \in A/C$ kills every $q \neq 1$ by the nondegeneracy and the orthogonality of characters, and leaves $[A : C] \cdot 1 = 0$. So $P \neq 0$ and $\mu \circ P$ is a nonzero eigenform for a suitable linear form $\mu$.

On $\eta$ itself, $(P f)(x) = f(x) \sum_{q} \chi([x, q])$. By the maximality of $C$ this vanishes for $x \notin C$, so $P f = [C : B] f(1) f_0$ where $f_0$ is supported on $C$. Each nonzero subrepresentation thus contains $f_0$, and the translates of $f_0$ span $\eta$.

## Still open

The extension of $\eta$ to a larger group is not proved here. For the Heisenberg group of a symplectic space over a finite field, `Langlands.HeisenbergWeil` proves the uniqueness of $\eta$.

## References

* [C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*][BH], 15.6 and 16.
-/

namespace Langlands.Heisenberg

open scoped BigOperators commutatorElement

section Extend

variable {A : Type*} [Group A]

/-- **Extension of characters.** Let $B \le C$ be subgroups and $\theta$ a character of $B$. If each commutator $[c, c']$ of $C$ lies in $B$ and $\theta([c, c']) = 1$, then $\theta$ extends to a character of $C$. -/
theorem exists_extend {B C : Subgroup A} (hBC : B ≤ C) (θ : B →* ℂˣ)
    (hcomm : ∀ c ∈ C, ∀ c' ∈ C, ∃ h : ⁅c, c'⁆ ∈ B, θ ⟨⁅c, c'⁆, h⟩ = 1) :
    ∃ χ : C →* ℂˣ, ∀ (b : A) (hb : b ∈ B), χ ⟨b, hBC hb⟩ = θ ⟨b, hb⟩ := by
  classical
  let B' : Subgroup C := B.subgroupOf C
  let e : B' →* B :=
    { toFun := fun b => ⟨(b : C), b.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let θ₁ : B' →* ℂˣ := θ.comp e
  let ϕ : B' →* Group.Abelianization C := Group.Abelianization.of.comp B'.subtype
  have hker : ϕ.ker ≤ θ₁.ker := by
    intro b hb
    have hb' : ((b : C)) ∈ commutator C := by
      have : Group.Abelianization.of (b : C) = 1 := hb
      exact (QuotientGroup.eq_one_iff _).1 this
    let K : Subgroup C := (θ.ker.map B.subtype).subgroupOf C
    have hK : commutator C ≤ K := by
      rw [commutator_def, Subgroup.commutator_le]
      rintro c - c' -
      obtain ⟨h, hθ⟩ := hcomm c c.2 c' c'.2
      refine Subgroup.mem_subgroupOf.2 ⟨⟨_, h⟩, hθ, ?_⟩
      simp [commutatorElement_def]
    obtain ⟨b₀, hb₀, he⟩ := Subgroup.mem_subgroupOf.1 (hK hb')
    have : e b = b₀ := Subtype.ext he.symm
    rw [MonoidHom.mem_ker]
    change θ (e b) = 1
    rw [this]
    exact hb₀
  let θ₂ : ϕ.range →* ℂˣ :=
    (QuotientGroup.lift ϕ.ker θ₁ hker).comp (QuotientGroup.quotientKerEquivRange ϕ).symm.toMonoidHom
  obtain ⟨χ₀, hχ₀⟩ := exists_monoidHom_extend ϕ.range θ₂
  refine ⟨χ₀.comp Group.Abelianization.of, fun b hb => ?_⟩
  have h1 := hχ₀ ⟨ϕ ⟨⟨b, hBC hb⟩, hb⟩, ⟨_, rfl⟩⟩
  have h2 : (QuotientGroup.quotientKerEquivRange ϕ).symm ⟨ϕ ⟨⟨b, hBC hb⟩, hb⟩, ⟨_, rfl⟩⟩ =
      (⟨⟨b, hBC hb⟩, hb⟩ : B') := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  simp only [MonoidHom.coe_comp, Function.comp_apply]
  exact h1.trans (by simp only [θ₂, MonoidHom.coe_comp, Function.comp_apply,
    MulEquiv.coe_toMonoidHom, h2, QuotientGroup.lift_mk]; rfl)

end Extend

variable {A : Type*} [Group A] {B C : Subgroup A} [B.Normal] {χ : C →* ℂˣ}

/-- The hypotheses on $(B, C, \chi)$ for a Heisenberg representation. The subgroup $B$ is normal, contained in $C$, and contains all commutators. The restriction of $\chi$ to $B$ is invariant under conjugation. The pairing $(a, c) \mapsto \chi([a, c])$ is nondegenerate on $A/C \times C/B$. -/
structure IsHeisenbergDatum (B C : Subgroup A) [hB : B.Normal] (χ : C →* ℂˣ) : Prop where
  le : B ≤ C
  comm_mem : ∀ a a' : A, ⁅a, a'⁆ ∈ B
  conj_eq : ∀ (a b : A) (hb : b ∈ B),
    χ ⟨a * b * a⁻¹, le (hB.conj_mem b hb a)⟩ = χ ⟨b, le hb⟩
  max : ∀ a : A, (∀ c : C, χ ⟨⁅a, (c : A)⁆, le (comm_mem a c)⟩ = 1) → a ∈ C
  nondeg : ∀ c : C, (∀ a : A, χ ⟨⁅a, (c : A)⁆, le (comm_mem a c)⟩ = 1) → (c : A) ∈ B

variable (χ) in
/-- The space of functions $f : A \to \mathbb{C}$ with $f(c x) = \chi(c) f(x)$ for $c \in C$. -/
def indSpace : Submodule ℂ (A → ℂ) where
  carrier := {f | ∀ (c : C) (x : A), f (c * x) = χ c * f x}
  add_mem' := fun {f g} hf hg c x => by simp [hf c x, hg c x, mul_add]
  zero_mem' := fun c x => by simp
  smul_mem' := fun r f hf c x => by simp [hf c x, mul_left_comm]

variable (χ) in
/-- The action of $A$ on `Langlands.Heisenberg.indSpace` by right translation, $(a f)(x) = f(x a)$. -/
def indRep : Representation ℂ A (indSpace χ) where
  toFun a :=
    { toFun := fun f => ⟨fun x => (f : A → ℂ) (x * a), fun c x => by
        simpa [mul_assoc] using f.2 c (x * a)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun x => by simp)
  map_mul' := fun a a' => LinearMap.ext fun f => Subtype.ext (funext fun x => by
    simp [mul_assoc])

/-- The formula for `Langlands.Heisenberg.indRep`. -/
@[simp]
theorem indRep_apply (a : A) (f : indSpace χ) (x : A) :
    ((indRep χ a f : indSpace χ) : A → ℂ) x = (f : A → ℂ) (x * a) := rfl

/-- The equivariance of a vector of `Langlands.Heisenberg.indSpace` under $C$. -/
theorem indSpace_mul (f : indSpace χ) (c : C) (x : A) :
    (f : A → ℂ) (c * x) = χ c * (f : A → ℂ) x := f.2 c x

namespace IsHeisenbergDatum

variable (h : IsHeisenbergDatum B C χ)
include h

/-- The commutator pairing $(a, c) \mapsto \chi([a, c])$. -/
def pair (a : A) (c : C) : ℂˣ := χ ⟨⁅a, (c : A)⁆, h.le (h.comm_mem a c)⟩

/-- The subgroup $C$ is normal, because it contains all commutators. -/
theorem conj_mem (a : A) {c : A} (hc : c ∈ C) : a * c * a⁻¹ ∈ C := by
  have : a * c * a⁻¹ = ⁅a, c⁆ * c := by simp [commutatorElement_def]
  rw [this]
  exact C.mul_mem (h.le (h.comm_mem a c)) hc

/-- The subgroup $C$ is normal. -/
theorem normal_C : C.Normal := ⟨fun _ hc a => h.conj_mem a hc⟩

/-- Conjugation multiplies $\chi$ by the commutator pairing: $\chi(a c a^{-1}) = \chi([a, c]) \chi(c)$. -/
theorem χ_conj (a : A) (c : C) : χ ⟨a * c * a⁻¹, h.conj_mem a c.2⟩ = h.pair a c * χ c := by
  rw [pair, ← map_mul]
  congr 1
  ext
  simp [commutatorElement_def]

/-- The pairing is trivial on $B$ in the second variable. -/
theorem pair_of_mem (a : A) (c : C) (hc : (c : A) ∈ B) : h.pair a c = 1 := by
  have h1 := (h.χ_conj a c).symm.trans (h.conj_eq a c hc)
  exact mul_eq_right.1 h1

/-- The pairing is trivial on $C$ in the first variable. -/
theorem pair_of_mem_left {a : A} (ha : a ∈ C) (c : C) : h.pair a c = 1 := by
  have : (⟨⁅a, (c : A)⁆, h.le (h.comm_mem a c)⟩ : C) = ⁅(⟨a, ha⟩ : C), c⁆ := by
    ext
    simp [commutatorElement_def]
  rw [pair, this, map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact Commute.all _ _

/-- The pairing is multiplicative in the second variable. -/
theorem pair_mul_right (a : A) (c c' : C) : h.pair a (c * c') = h.pair a c * h.pair a c' := by
  have e : ∀ d : C, h.pair a d = χ ⟨a * d * a⁻¹, h.conj_mem a d.2⟩ / χ d := fun d => by
    rw [h.χ_conj, mul_div_cancel_right]
  rw [e, e, e, map_mul,
    show (⟨a * ↑(c * c') * a⁻¹, h.conj_mem a (c * c').2⟩ : C) =
      ⟨a * c * a⁻¹, h.conj_mem a c.2⟩ * ⟨a * c' * a⁻¹, h.conj_mem a c'.2⟩ from by
        ext; simp [mul_assoc], map_mul]
  exact mul_div_mul_comm _ _ _ _

/-- The pairing is multiplicative in the first variable. -/
theorem pair_mul_left (a a' : A) (c : C) : h.pair (a * a') c = h.pair a c * h.pair a' c := by
  let d : C := ⟨a' * c * a'⁻¹, h.conj_mem a' c.2⟩
  have hd : d = ⟨⁅a', (c : A)⁆, h.le (h.comm_mem a' c)⟩ * c := by
    ext
    simp [d, commutatorElement_def]
  have h1 : h.pair a d = h.pair a c := by
    rw [hd, h.pair_mul_right, h.pair_of_mem a _ (h.comm_mem a' c), one_mul]
  have h2 : χ ⟨a * a' * c * (a * a')⁻¹, h.conj_mem (a * a') c.2⟩ =
      χ ⟨a * d * a⁻¹, h.conj_mem a d.2⟩ := by
    congr 1
    ext
    simp [d, mul_assoc]
  rw [h.χ_conj, h.χ_conj, h1, h.χ_conj] at h2
  rw [← mul_left_inj (χ c), h2, mul_assoc]

/-- The character $c \mapsto \chi([a, c])$ of $C$. -/
def pairLeft (a : A) : C →* ℂˣ where
  toFun c := h.pair a c
  map_one' := h.pair_of_mem a 1 B.one_mem
  map_mul' := h.pair_mul_right a

/-- The character $c \mapsto \chi([a, c])$ is trivial on $B$. -/
theorem le_ker_pairLeft (a : A) : B.subgroupOf C ≤ (h.pairLeft a).ker := fun c hc =>
  h.pair_of_mem a c (Subgroup.mem_subgroupOf.1 hc)

/-- The character $q \mapsto \chi([a, q])$ of $C/B$. -/
def pairBar (a : A) : C ⧸ B.subgroupOf C →* ℂˣ :=
  QuotientGroup.lift _ (h.pairLeft a) (h.le_ker_pairLeft a)

/-- The value of `pairBar` on a class. -/
theorem pairBar_mk (a : A) (c : C) : h.pairBar a (c : C ⧸ B.subgroupOf C) = h.pair a c := rfl

/-- The pairing on $C/B$ is multiplicative in the first variable. -/
theorem pairBar_mul (a a' : A) (q : C ⧸ B.subgroupOf C) :
    h.pairBar (a * a') q = h.pairBar a q * h.pairBar a' q := by
  induction q using QuotientGroup.induction_on with
  | H c => exact h.pair_mul_left a a' c

/-- The pairing on $C/B$ is trivial for $a \in C$. -/
theorem pairBar_of_mem {a : A} (ha : a ∈ C) (q : C ⧸ B.subgroupOf C) : h.pairBar a q = 1 := by
  induction q using QuotientGroup.induction_on with
  | H c => exact h.pair_of_mem_left ha c

/-- The character $a \mapsto \chi([a, q])$ of $A/C$, for $q \in C/B$. -/
def pairRight [C.Normal] (q : C ⧸ B.subgroupOf C) : A ⧸ C →* ℂˣ :=
  QuotientGroup.lift C
    { toFun := fun a => h.pairBar a q
      map_one' := h.pairBar_of_mem C.one_mem q
      map_mul' := fun a a' => h.pairBar_mul a a' q }
    (fun _ ha => h.pairBar_of_mem ha q)

/-- The value of `pairRight` at a representative. -/
theorem pairRight_out [C.Normal] (q : C ⧸ B.subgroupOf C) (x : A ⧸ C) :
    h.pairRight q x = h.pairBar (Quotient.out x) q := by
  conv_lhs => rw [← QuotientGroup.out_eq' x]
  rfl

/-- The nondegeneracy on the side of $C/B$: `pairRight q` is nontrivial for $q \neq 1$. -/
theorem pairRight_ne_one [C.Normal] {q : C ⧸ B.subgroupOf C} (hq : q ≠ 1) : h.pairRight q ≠ 1 := by
  intro h1
  induction q using QuotientGroup.induction_on with
  | H c =>
    apply hq
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    refine h.nondeg c fun a => ?_
    have := DFunLike.congr_fun h1 (a : A ⧸ C)
    exact this

section Proj

variable {W : Type*} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ A W)

omit h in
variable (χ) in
/-- The operator $T(c) = \chi(c)^{-1} \rho(c)$. -/
noncomputable def tw (c : C) : Module.End ℂ W := ((χ c : ℂ)⁻¹) • ρ c

omit h in
variable (χ) in
/-- The operators $T(c)$ form a representation of $C$. -/
noncomputable def twHom : C →* Module.End ℂ W where
  toFun c := tw χ ρ c
  map_one' := by simp [tw]
  map_mul' c c' := by
    simp only [tw, Subgroup.coe_mul, map_mul, Units.val_mul, mul_inv, smul_mul_smul_comm]

variable {ρ}
variable (hρ : ∀ (b : A) (hb : b ∈ B), ρ b = (χ ⟨b, h.le hb⟩ : ℂ) • LinearMap.id)

include hρ in
/-- The operators $T(c)$ are trivial on $B$. -/
theorem le_ker_twHom : B.subgroupOf C ≤ (twHom χ ρ).ker := by
  intro c hc
  rw [MonoidHom.mem_ker]
  change tw χ ρ c = 1
  rw [tw, hρ c (Subgroup.mem_subgroupOf.1 hc), smul_smul, inv_mul_cancel₀ (Units.ne_zero _),
    one_smul, Module.End.one_eq_id]

/-- The representation $q \mapsto T(q)$ of $C/B$. -/
noncomputable def twBar : C ⧸ B.subgroupOf C →* Module.End ℂ W :=
  QuotientGroup.lift _ (twHom χ ρ) (h.le_ker_twHom hρ)

/-- The value of `twBar` on a class. -/
theorem twBar_mk (c : C) : h.twBar hρ (c : C ⧸ B.subgroupOf C) = tw χ ρ c := rfl

variable [B.FiniteIndex]

/-- The projector $P = \sum_{q \in C/B} T(q)$. -/
noncomputable def proj : Module.End ℂ W :=
  haveI : Fintype (C ⧸ B.subgroupOf C) := Fintype.ofFinite _
  ∑ q, h.twBar hρ q

/-- $P T(c) = P$. -/
theorem proj_mul_tw (c : C) : h.proj hρ * tw χ ρ c = h.proj hρ := by
  classical
  let : Fintype (C ⧸ B.subgroupOf C) := Fintype.ofFinite _
  rw [proj, Finset.sum_mul, ← h.twBar_mk hρ c]
  simp_rw [← map_mul]
  exact Fintype.sum_equiv (Equiv.mulRight _) _ _ fun _ => rfl

omit [B.FiniteIndex] in
/-- Conjugation by $\rho(a)$ multiplies $T(q)$ by $\chi([a, q])$. -/
theorem conj_twBar (a : A) (q : C ⧸ B.subgroupOf C) :
    ρ a * h.twBar hρ q * ρ a⁻¹ = ((h.pairBar a q : ℂˣ) : ℂ) • h.twBar hρ q := by
  induction q using QuotientGroup.induction_on with
  | H c =>
    rw [h.twBar_mk, h.pairBar_mk, tw, mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul,
      smul_comm]
    congr 1
    have e : a * (c : A) * a⁻¹ = ⁅a, (c : A)⁆ * c := by simp [commutatorElement_def]
    rw [e, map_mul, hρ _ (h.comm_mem a c), smul_mul_assoc, ← Module.End.one_eq_id, one_mul]
    rfl

/-- **Non-vanishing of the projector.** If $W \neq 0$, then $P \neq 0$. -/
theorem proj_ne_zero [Nontrivial W] : h.proj hρ ≠ 0 := by
  classical
  intro hP
  have := h.normal_C
  let : Fintype (C ⧸ B.subgroupOf C) := Fintype.ofFinite _
  have : C.FiniteIndex := Subgroup.finiteIndex_of_le h.le
  let : Fintype (A ⧸ C) := Fintype.ofFinite _
  have h1 : ∀ a : A, ∑ q, ((h.pairBar a q : ℂˣ) : ℂ) • h.twBar hρ q = 0 := fun a => by
    simp_rw [← h.conj_twBar hρ a, ← Finset.sum_mul, ← Finset.mul_sum]
    change ρ a * h.proj hρ * ρ a⁻¹ = 0
    rw [hP, mul_zero, zero_mul]
  have h2 : ∑ q, (∑ x : A ⧸ C, ((h.pairRight q x : ℂˣ) : ℂ)) • h.twBar hρ q = 0 := by
    simp_rw [Finset.sum_smul, h.pairRight_out]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun x _ => h1 _
  rw [Finset.sum_eq_single 1] at h2
  · simp only [h.pairRight_out, map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at h2
    have : (Fintype.card (A ⧸ C) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    exact one_ne_zero ((smul_eq_zero.1 h2).resolve_left this)
  · intro q _ hq
    have := sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (h.pairRight q)) (fun h1 =>
      h.pairRight_ne_one hq (MonoidHom.ext fun x => Units.ext (DFunLike.congr_fun h1 x)))
    simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply] at this
    rw [this, zero_smul]
  · simp

include hρ in
/-- **Eigenforms.** If $B$ acts on $W \neq 0$ through $\chi|_B$, then there is a nonzero linear form $\mu$ on $W$ with $\mu(\rho(c) w) = \chi(c) \mu(w)$ for $c \in C$. -/
theorem exists_eigenForm [Nontrivial W] :
    ∃ μ : W →ₗ[ℂ] ℂ, μ ≠ 0 ∧ ∀ (c : C) (w : W), μ (ρ c w) = χ c * μ w := by
  obtain ⟨w, hw⟩ : ∃ w, h.proj hρ w ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h.proj_ne_zero hρ (LinearMap.ext hc)
  obtain ⟨ν, hν⟩ : ∃ ν : Module.Dual ℂ W, ν (h.proj hρ w) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hw ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 hc)
  refine ⟨ν ∘ₗ h.proj hρ, fun h0 => hν (by simpa using LinearMap.congr_fun h0 w), fun c w' => ?_⟩
  have e : ρ c = (χ c : ℂ) • tw χ ρ c := by
    rw [tw, smul_smul, mul_inv_cancel₀ (Units.ne_zero _), one_smul]
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [e, LinearMap.smul_apply, map_smul, ← mul_apply_eq_comp, h.proj_mul_tw, map_smul,
    smul_eq_mul]

end Proj

end IsHeisenbergDatum

section ToInd

variable {W : Type*} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ A W)
  (μ : W →ₗ[ℂ] ℂ) (hμ : ∀ (c : C) (w : W), μ (ρ c w) = χ c * μ w)

/-- The $A$-map $w \mapsto (x \mapsto \mu(\rho(x) w))$ to `Langlands.Heisenberg.indSpace`, for an eigenform $\mu$. -/
def toInd : W →ₗ[ℂ] indSpace χ where
  toFun w := ⟨fun x => μ (ρ x w), fun c x => by simp [map_mul, hμ]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => by simp)
  map_smul' _ _ := Subtype.ext (funext fun _ => by simp)

/-- The formula for `Langlands.Heisenberg.toInd`. -/
@[simp]
theorem toInd_apply (w : W) (x : A) : ((toInd ρ μ hμ w : indSpace χ) : A → ℂ) x = μ (ρ x w) :=
  rfl

/-- The map `Langlands.Heisenberg.toInd` is an $A$-map. -/
theorem toInd_comm (a : A) (w : W) : toInd ρ μ hμ (ρ a w) = indRep χ a (toInd ρ μ hμ w) :=
  Subtype.ext (funext fun x => by simp [map_mul])

/-- The map `Langlands.Heisenberg.toInd` as an intertwining map. -/
def toIndHom : Representation.IntertwiningMap ρ (indRep χ) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap ρ (indRep χ) (toInd ρ μ hμ)
    fun a w => toInd_comm ρ μ hμ a w

/-- The map `Langlands.Heisenberg.toInd` is nonzero if $\mu$ is. -/
theorem toInd_ne_zero (hμ0 : μ ≠ 0) : toInd ρ μ hμ ≠ 0 := by
  intro h0
  apply hμ0
  refine LinearMap.ext fun w => ?_
  have := congrArg (fun f : indSpace χ => (f : A → ℂ) 1) (LinearMap.congr_fun h0 w)
  simpa using this

end ToInd

namespace IsHeisenbergDatum

variable (h : IsHeisenbergDatum B C χ)
include h

/-- The group $B$ acts on `Langlands.Heisenberg.indSpace` through $\chi|_B$. -/
theorem indRep_of_mem (b : A) (hb : b ∈ B) :
    indRep χ b = (χ ⟨b, h.le hb⟩ : ℂ) • LinearMap.id := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
  have e : x * b = x * b * x⁻¹ * x := by group
  have := indSpace_mul f ⟨x * b * x⁻¹, h.le (‹B.Normal›.conj_mem b hb x)⟩ x
  simp only at this
  simp only [indRep_apply, LinearMap.smul_apply, LinearMap.id_coe, id_eq, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [e, this, h.conj_eq x b hb]

/-- **Maps to the Heisenberg representation.** Each representation $W \neq 0$ of $A$ on which $B$ acts through $\chi|_B$ has a nonzero $A$-map to `Langlands.Heisenberg.indRep`. -/
theorem exists_intertwiningMap_ne_zero [B.FiniteIndex] {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Nontrivial W] (ρ : Representation ℂ A W)
    (hρ : ∀ (b : A) (hb : b ∈ B), ρ b = (χ ⟨b, h.le hb⟩ : ℂ) • LinearMap.id) :
    ∃ F : Representation.IntertwiningMap ρ (indRep χ), F.toLinearMap ≠ 0 := by
  obtain ⟨μ, hμ0, hμ⟩ := h.exists_eigenForm hρ
  exact ⟨toIndHom ρ μ hμ, toInd_ne_zero ρ μ hμ hμ0⟩

section Irreducible

variable [B.FiniteIndex]

omit h in
variable (χ) in
/-- The vector $f_0$ of `Langlands.Heisenberg.indSpace`, equal to $\chi$ on $C$ and to $0$ off $C$. -/
noncomputable def f₀ : indSpace χ :=
  ⟨fun x => by classical exact if hx : x ∈ C then (χ ⟨x, hx⟩ : ℂ) else 0, fun c x => by
    classical
    by_cases hx : x ∈ C
    · have hcx : (c : A) * x ∈ C := C.mul_mem c.2 hx
      simp only [hcx, hx, dite_true]
      rw [← Units.val_mul, ← map_mul]
      rfl
    · have hcx : (c : A) * x ∉ C := fun h' => hx (by simpa using C.mul_mem (C.inv_mem c.2) h')
      simp [hcx, hx]⟩

omit h in
/-- The value of $f_0$ on $C$. -/
theorem f₀_of_mem {x : A} (hx : x ∈ C) : ((f₀ χ : indSpace χ) : A → ℂ) x = χ ⟨x, hx⟩ := by
  classical
  simp [f₀, hx]

omit h in
/-- The value of $f_0$ off $C$. -/
theorem f₀_of_not_mem {x : A} (hx : x ∉ C) : ((f₀ χ : indSpace χ) : A → ℂ) x = 0 := by
  classical
  simp [f₀, hx]

omit [B.FiniteIndex] in
/-- The operator $T(c)$ on `Langlands.Heisenberg.indSpace` multiplies $f(x)$ by $\chi([x, c])$. -/
theorem tw_indRep_apply (c : C) (f : indSpace χ) (x : A) :
    ((tw χ (indRep χ) c f : indSpace χ) : A → ℂ) x = h.pair x c * (f : A → ℂ) x := by
  have e : x * c = x * c * x⁻¹ * x := by group
  have h1 := indSpace_mul f ⟨x * c * x⁻¹, h.conj_mem x c.2⟩ x
  simp only at h1
  rw [tw, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, indRep_apply, e, h1,
    h.χ_conj, smul_eq_mul, Units.val_mul]
  field_simp

/-- The projector on `Langlands.Heisenberg.indSpace` is $f \mapsto [C : B] f(1) f_0$. -/
theorem proj_indRep (f : indSpace χ) :
    h.proj (h.indRep_of_mem) f =
      ((Nat.card (C ⧸ B.subgroupOf C) : ℂ) * (f : A → ℂ) 1) • f₀ χ := by
  classical
  let : Fintype (C ⧸ B.subgroupOf C) := Fintype.ofFinite _
  refine Subtype.ext (funext fun x => ?_)
  have e1 : ((h.proj (h.indRep_of_mem) f : indSpace χ) : A → ℂ) x =
      (∑ q, ((h.pairBar x q : ℂˣ) : ℂ)) * (f : A → ℂ) x := by
    rw [proj, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    induction q using QuotientGroup.induction_on with
    | H c => rw [h.twBar_mk, h.tw_indRep_apply, h.pairBar_mk]
  rw [e1, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ C
  · simp_rw [h.pairBar_of_mem hx]
    have := indSpace_mul f ⟨x, hx⟩ 1
    simp only [mul_one] at this
    rw [f₀_of_mem hx, this, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Nat.card_eq_fintype_card]
    ring
  · rw [f₀_of_not_mem hx, mul_zero]
    have hne : h.pairBar x ≠ 1 := by
      intro h1
      apply hx
      refine h.max x fun c => ?_
      exact DFunLike.congr_fun h1 (c : C ⧸ B.subgroupOf C)
    have := sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (h.pairBar x)) (fun h1 =>
      hne (MonoidHom.ext fun q => Units.ext (DFunLike.congr_fun h1 q)))
    simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply] at this
    rw [this, zero_mul]

/-- Each vector of `Langlands.Heisenberg.indSpace` is a combination of translates of $f_0$: $f = \sum_{y \in A/C} f(y) \, \eta(y^{-1}) f_0$. -/
theorem eq_sum_translate (f : indSpace χ) :
    haveI : C.FiniteIndex := Subgroup.finiteIndex_of_le h.le
    letI : Fintype (A ⧸ C) := Fintype.ofFinite _
    f = ∑ y : A ⧸ C, (f : A → ℂ) (Quotient.out y) • indRep χ (Quotient.out y)⁻¹ (f₀ χ) := by
  classical
  have : C.FiniteIndex := Subgroup.finiteIndex_of_le h.le
  let : Fintype (A ⧸ C) := Fintype.ofFinite _
  have := h.normal_C
  refine Subtype.ext (funext fun x => ?_)
  rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single (x : A ⧸ C)]
  · set o := Quotient.out (x : A ⧸ C)
    have ho : x * o⁻¹ ∈ C := by
      have : (o : A ⧸ C) = x := QuotientGroup.out_eq' _
      rw [QuotientGroup.eq] at this
      have h2 := h.conj_mem o (C.inv_mem this)
      have h3 : o * x⁻¹ ∈ C := by simpa [mul_assoc] using h2
      simpa using C.inv_mem h3
    rw [Submodule.coe_smul, Pi.smul_apply, indRep_apply, f₀_of_mem ho, smul_eq_mul, mul_comm,
      ← indSpace_mul f ⟨x * o⁻¹, ho⟩ o]
    simp
  · intro y _ hy
    rw [Submodule.coe_smul, Pi.smul_apply, indRep_apply, f₀_of_not_mem, smul_zero]
    intro hc
    apply hy
    rw [← QuotientGroup.out_eq' y, QuotientGroup.eq]
    have h2 := h.conj_mem x⁻¹ (C.inv_mem hc)
    have h3 : x⁻¹ * Quotient.out y ∈ C := by simpa [mul_assoc] using h2
    simpa using C.inv_mem h3
  · simp

/-- **Irreducibility.** The Heisenberg representation `Langlands.Heisenberg.indRep` is irreducible. -/
theorem isIrreducible_indRep : (indRep χ).IsIrreducible := by
  classical
  have hf₀ : f₀ χ ≠ 0 := fun h0 => by
    have := congrArg (fun f : indSpace χ => (f : A → ℂ) 1) h0
    simp only [f₀_of_mem C.one_mem, Submodule.coe_zero, Pi.zero_apply] at this
    exact Units.ne_zero _ this
  have : Nontrivial (Subrepresentation (indRep χ)) := ⟨⊥, ⊤, fun hb => hf₀ (by
    have : f₀ χ ∈ (⊤ : Subrepresentation (indRep χ)) := trivial
    rw [← hb] at this
    exact (Submodule.mem_bot ℂ).1 this)⟩
  refine ⟨fun U => ?_⟩
  by_cases hU : U = ⊥
  · exact Or.inl hU
  right
  obtain ⟨f, hfU, hf0⟩ : ∃ f ∈ U, f ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hU (Subrepresentation.ext (Submodule.eq_bot_iff _ |>.2 hc))
  obtain ⟨x, hx⟩ : ∃ x, (f : A → ℂ) x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hf0 (Subtype.ext (funext hc))
  have hg : indRep χ x f ∈ U := U.apply_mem_toSubmodule x hfU
  have hproj : ∀ g ∈ U, h.proj (h.indRep_of_mem) g ∈ U := fun g hg => by
    let : Fintype (C ⧸ B.subgroupOf C) := Fintype.ofFinite _
    rw [proj, LinearMap.sum_apply]
    refine U.toSubmodule.sum_mem fun q _ => ?_
    induction q using QuotientGroup.induction_on with
    | H c =>
      rw [h.twBar_mk, tw, LinearMap.smul_apply]
      exact U.toSubmodule.smul_mem _ (U.apply_mem_toSubmodule _ hg)
  have hf₀U : f₀ χ ∈ U := by
    have := hproj _ hg
    rw [h.proj_indRep] at this
    have hc : ((Nat.card (C ⧸ B.subgroupOf C) : ℂ) *
        ((indRep χ x f : indSpace χ) : A → ℂ) 1) ≠ 0 := by
      refine mul_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne') ?_
      simpa using hx
    have h4 := U.toSubmodule.smul_mem ((Nat.card (C ⧸ B.subgroupOf C) : ℂ) *
        ((indRep χ x f : indSpace χ) : A → ℂ) 1)⁻¹ this
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h4
  refine eq_top_iff.2 fun g _ => ?_
  rw [h.eq_sum_translate g]
  exact U.toSubmodule.sum_mem fun y _ =>
    U.toSubmodule.smul_mem _ (U.apply_mem_toSubmodule _ hf₀U)

/-- The Heisenberg representation has finite dimension. -/
theorem finiteDimensional_indSpace : FiniteDimensional ℂ (indSpace χ) := by
  classical
  have : C.FiniteIndex := Subgroup.finiteIndex_of_le h.le
  let : Fintype (A ⧸ C) := Fintype.ofFinite _
  let F : (A ⧸ C → ℂ) →ₗ[ℂ] indSpace χ :=
    { toFun := fun g => ∑ y : A ⧸ C, g y • indRep χ (Quotient.out y)⁻¹ (f₀ χ)
      map_add' := fun g g' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r g => by simp [Finset.smul_sum, smul_smul] }
  have hF : Function.Surjective F := fun f =>
    ⟨fun y => (f : A → ℂ) (Quotient.out y), (h.eq_sum_translate f).symm⟩
  exact Module.Finite.of_surjective F hF

omit [B.FiniteIndex] in
open scoped Classical in
/-- The value of the translate $\eta(y^{-1}) f_0$ at $x$ is $1$ when $x y^{-1} = 1$, and $0$ when $x$ and $y$ lie in different cosets of $C$. -/
theorem f₀_mul_inv_out (y y' : A ⧸ C) :
    ((f₀ χ : indSpace χ) : A → ℂ) (Quotient.out y' * (Quotient.out y)⁻¹) =
      if y = y' then 1 else 0 := by
  have := h.normal_C
  by_cases hy : y = y'
  · subst hy
    simp only [mul_inv_cancel, f₀_of_mem C.one_mem, ite_true]
    exact congrArg Units.val (map_one χ)
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' hy), f₀_of_not_mem]
    intro hc
    apply hy
    rw [← QuotientGroup.out_eq' y, ← QuotientGroup.out_eq' y', QuotientGroup.eq]
    have h2 := C.inv_mem (h.conj_mem (Quotient.out y)⁻¹ hc)
    have h3 : (Quotient.out y')⁻¹ * Quotient.out y ∈ C := by simpa [mul_assoc] using h2
    simpa using C.inv_mem h3

/-- **The dimension of the Heisenberg representation.** The dimension of `Langlands.Heisenberg.indSpace` is the index $[A : C]$. -/
theorem finrank_indSpace : Module.finrank ℂ (indSpace χ) = C.index := by
  classical
  have : C.FiniteIndex := Subgroup.finiteIndex_of_le h.le
  let : Fintype (A ⧸ C) := Fintype.ofFinite _
  let F : (A ⧸ C → ℂ) →ₗ[ℂ] indSpace χ :=
    { toFun := fun g => ∑ y : A ⧸ C, g y • indRep χ (Quotient.out y)⁻¹ (f₀ χ)
      map_add' := fun g g' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r g => by simp [Finset.smul_sum, smul_smul] }
  have hF : Function.Surjective F := fun f =>
    ⟨fun y => (f : A → ℂ) (Quotient.out y), (h.eq_sum_translate f).symm⟩
  have hFi : Function.Injective F := by
    intro g g' hg
    funext y'
    have e : ∀ g : A ⧸ C → ℂ, ((F g : indSpace χ) : A → ℂ) (Quotient.out y') = g y' := by
      intro g
      change ((∑ y : A ⧸ C, g y • indRep χ (Quotient.out y)⁻¹ (f₀ χ) : indSpace χ) : A → ℂ)
        (Quotient.out y') = g y'
      rw [Submodule.coe_sum, Finset.sum_apply]
      simp only [Submodule.coe_smul, Pi.smul_apply, indRep_apply, h.f₀_mul_inv_out, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← e g, ← e g', hg]
  rw [← (LinearEquiv.ofBijective F ⟨hFi, hF⟩).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Subgroup.index, Nat.card_eq_fintype_card]

end Irreducible

end IsHeisenbergDatum

end Langlands.Heisenberg
