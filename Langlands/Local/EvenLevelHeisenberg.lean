/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.Heisenberg
import Langlands.Local.EvenLevelGroups

/-!
# The Heisenberg datum of even level

Let $A$ be a group, $B$ a normal subgroup that contains every commutator, and $\theta$ a character of $B$ fixed by conjugation under $A$. The pairing $P(a, a') = \theta([a, a'])$ is then bimultiplicative and alternating. If its radical is $B$, Zorn's lemma gives a maximal isotropic subgroup $C \supseteq B$, and $\theta$ extends to a character $\chi$ of $C$. The triple $(B, C, \chi)$ satisfies the hypotheses `Langlands.Heisenberg.IsHeisenbergDatum` of the Heisenberg construction.

This file proves that statement and applies it to $A = J^1$, $B = H^1$ and $\theta$ the type character of a minimal element $\alpha$ of even level $n = 2m \ge 2$ (BH §15.6). The group $H^1$ has finite index in $J^1$, because $J^1$ is compact and $H^1$ is open. So the representation $\eta = \mathrm{Ind}_C^{J^1} \chi$ is irreducible and finite dimensional, and $H^1$ acts on it through $\theta$.

## Main definitions

* `Langlands.Heisenberg.pairing`: the pairing $P(a, a') = \theta([a, a'])$.
* `Langlands.LocalGL2.hOneChar`: the type character $\theta$ restricted to $H^1 \le J^1$.

## Main results

* `Langlands.Heisenberg.exists_isHeisenbergDatum`: a polarization $C$ and an extension $\chi$ of $\theta$ exist when the radical of $P$ is $B$.
* `Langlands.LocalGL2.finiteIndex_hOne`: $H^1$ has finite index in $J^1$.
* `Langlands.LocalGL2.exists_isHeisenbergDatum_jOne`: the Heisenberg datum of $J^1 \supseteq H^1$ for the type character.

## Proof notes

For $a \in A$ the map $c \mapsto P(a, c)$ is a character, and so is $a \mapsto P(a, c)$. If $C$ is maximal isotropic and $a$ is orthogonal to $C$, then $C \sqcup \langle a \rangle$ is isotropic, so $a \in C$. For $J^1$, the radical is computed from the decomposition $J^1 = H^1 U^m_{\mathfrak{A}}$, the commutator formula `Langlands.LocalGL2.typeChar_commutator` and `Langlands.LocalGL2.mem_jGroup_succ_of_forall_psi`.

## Still open

* The extension of $\eta$ from $J^1$ to $J_\alpha = E^\times J^1$, and the resulting simple type of even level.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, §15.6 and §16.
-/

namespace Langlands.Heisenberg

open scoped commutatorElement

section Polarization

variable {A : Type*} [Group A] {B : Subgroup A} [hB : B.Normal] (θ : B →* ℂˣ)
  (hcomm : ∀ a a' : A, ⁅a, a'⁆ ∈ B)

/-- The commutator pairing $P(a, a') = \theta([a, a'])$. -/
def pairing (a a' : A) : ℂˣ :=
  θ ⟨⁅a, a'⁆, hcomm a a'⟩

variable {θ hcomm}

/-- The pairing is multiplicative in the second variable. -/
theorem pairing_mul_right
    (hconj : ∀ (a b : A) (hb : b ∈ B), θ ⟨a * b * a⁻¹, hB.conj_mem b hb a⟩ = θ ⟨b, hb⟩)
    (a c c' : A) : pairing θ hcomm a (c * c') = pairing θ hcomm a c * pairing θ hcomm a c' := by
  have e : (⟨⁅a, c * c'⁆, hcomm a (c * c')⟩ : B) =
      ⟨⁅a, c⁆, hcomm a c⟩ * ⟨c * ⁅a, c'⁆ * c⁻¹, hB.conj_mem _ (hcomm a c') c⟩ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, commutatorElement_def]
    group
  rw [pairing, e, map_mul, hconj]
  rfl

/-- The pairing is multiplicative in the first variable. -/
theorem pairing_mul_left
    (hconj : ∀ (a b : A) (hb : b ∈ B), θ ⟨a * b * a⁻¹, hB.conj_mem b hb a⟩ = θ ⟨b, hb⟩)
    (a a' c : A) : pairing θ hcomm (a * a') c = pairing θ hcomm a c * pairing θ hcomm a' c := by
  have e : (⟨⁅a * a', c⁆, hcomm (a * a') c⟩ : B) =
      ⟨a * ⁅a', c⁆ * a⁻¹, hB.conj_mem _ (hcomm a' c) a⟩ * ⟨⁅a, c⁆, hcomm a c⟩ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, commutatorElement_def]
    group
  rw [pairing, e, map_mul, hconj, mul_comm]
  rfl

omit hB in
/-- The pairing is alternating: $P(c, a) = P(a, c)^{-1}$. -/
theorem pairing_swap (a c : A) : pairing θ hcomm c a = (pairing θ hcomm a c)⁻¹ := by
  have e : (⟨⁅c, a⁆, hcomm c a⟩ : B) = (⟨⁅a, c⁆, hcomm a c⟩ : B)⁻¹ :=
    Subtype.ext (commutatorElement_inv a c).symm
  rw [pairing, e, map_inv]
  rfl

omit hB in
/-- The pairing vanishes on the diagonal. -/
theorem pairing_self (a : A) : pairing θ hcomm a a = 1 := by
  have e : (⟨⁅a, a⁆, hcomm a a⟩ : B) = 1 := Subtype.ext (commutatorElement_self a)
  rw [pairing, e, map_one]

/-- The pairing is trivial when the second argument lies in $B$. -/
theorem pairing_of_mem_right
    (hconj : ∀ (a b : A) (hb : b ∈ B), θ ⟨a * b * a⁻¹, hB.conj_mem b hb a⟩ = θ ⟨b, hb⟩)
    (a : A) {b : A} (hb : b ∈ B) : pairing θ hcomm a b = 1 := by
  have e : (⟨⁅a, b⁆, hcomm a b⟩ : B) =
      ⟨a * b * a⁻¹, hB.conj_mem b hb a⟩ * (⟨b, hb⟩ : B)⁻¹ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, commutatorElement_def]
  rw [pairing, e, map_mul, hconj a b hb, map_inv, mul_inv_cancel]

omit hB in
/-- The pairing is trivial when the first argument is $1$. -/
theorem pairing_one_left (c : A) : pairing θ hcomm 1 c = 1 := by
  have e : (⟨⁅(1 : A), c⁆, hcomm 1 c⟩ : B) = 1 := Subtype.ext (commutatorElement_one_left c)
  rw [pairing, e, map_one]

omit hB in
/-- The pairing is trivial when the second argument is $1$. -/
theorem pairing_one_right (a : A) : pairing θ hcomm a 1 = 1 := by
  have e : (⟨⁅a, (1 : A)⁆, hcomm a 1⟩ : B) = 1 := Subtype.ext (commutatorElement_one_right a)
  rw [pairing, e, map_one]

variable (hconj : ∀ (a b : A) (hb : b ∈ B), θ ⟨a * b * a⁻¹, hB.conj_mem b hb a⟩ = θ ⟨b, hb⟩)

variable (θ hcomm) in
/-- The subgroup of $c$ with $P(a, c) = 1$, for fixed $a$. -/
def rightPerp (a : A) : Subgroup A where
  carrier := {c | pairing θ hcomm a c = 1}
  one_mem' := pairing_one_right a
  mul_mem' := fun {c c'} hc hc' => by
    change pairing θ hcomm a (c * c') = 1
    rw [pairing_mul_right (hcomm := hcomm) hconj, hc, hc', mul_one]
  inv_mem' := fun {c} hc => by
    change pairing θ hcomm a c = 1 at hc
    change pairing θ hcomm a c⁻¹ = 1
    have := pairing_mul_right (hcomm := hcomm) hconj a c⁻¹ c
    rw [inv_mul_cancel, hc, mul_one, pairing_one_right] at this
    exact this.symm

variable (θ hcomm) in
/-- The subgroup of $a$ with $P(a, s) = 1$ for each $s \in S$. -/
def leftPerp (S : Set A) : Subgroup A where
  carrier := {a | ∀ s ∈ S, pairing θ hcomm a s = 1}
  one_mem' := fun s _ => pairing_one_left s
  mul_mem' := fun {a a'} ha ha' s hs => by
    rw [pairing_mul_left (hcomm := hcomm) hconj, ha s hs, ha' s hs, mul_one]
  inv_mem' := fun {a} ha s hs => by
    have := pairing_mul_left (hcomm := hcomm) hconj a⁻¹ a s
    rw [inv_mul_cancel, ha s hs, mul_one, pairing_one_left] at this
    exact this.symm

include hconj in
/-- **Polarization.** Let $B$ be a normal subgroup of $A$ that contains every commutator, and $\theta$ a character of $B$ fixed by conjugation under $A$. If each $c \in A$ with $\theta([a, c]) = 1$ for all $a \in A$ lies in $B$, then there are a subgroup $C \supseteq B$ and a character $\chi$ of $C$ extending $\theta$ such that $(B, C, \chi)$ is a Heisenberg datum. -/
theorem exists_isHeisenbergDatum
    (hnd : ∀ c : A, (∀ a : A, θ ⟨⁅a, c⁆, hcomm a c⟩ = 1) → c ∈ B) :
    ∃ (C : Subgroup A) (χ : C →* ℂˣ) (hBC : B ≤ C), IsHeisenbergDatum B C χ ∧
      ∀ (b : A) (hb : b ∈ B), χ ⟨b, hBC hb⟩ = θ ⟨b, hb⟩ := by
  let s : Set (Subgroup A) := {C | B ≤ C ∧ ∀ c ∈ C, ∀ c' ∈ C, pairing θ hcomm c c' = 1}
  have hBs : B ∈ s := ⟨le_rfl, fun c _ c' hc' => pairing_of_mem_right hconj c hc'⟩
  obtain ⟨C, -, hCmax⟩ := zorn_le_nonempty₀ s (fun K hKs hK y hy => by
    have hdir : DirectedOn (· ≤ ·) K := hK.directedOn
    refine ⟨sSup K, ⟨(hKs hy).1.trans (le_sSup hy), fun c hc c' hc' => ?_⟩,
      fun z hz => le_sSup hz⟩
    obtain ⟨S, hS, hcS⟩ := (Subgroup.mem_sSup_of_directedOn ⟨y, hy⟩ hdir).1 hc
    obtain ⟨S', hS', hcS'⟩ := (Subgroup.mem_sSup_of_directedOn ⟨y, hy⟩ hdir).1 hc'
    obtain ⟨T, hT, hST, hS'T⟩ := hdir S hS S' hS'
    exact (hKs hT).2 c (hST hcS) c' (hS'T hcS')) B hBs
  obtain ⟨hBC, hiso⟩ := hCmax.prop
  obtain ⟨χ, hχ⟩ := exists_extend hBC θ fun c hc c' hc' => ⟨hcomm c c', hiso c hc c' hc'⟩
  have hχB : ∀ a c : A, χ ⟨⁅a, c⁆, hBC (hcomm a c)⟩ = pairing θ hcomm a c :=
    fun a c => hχ _ (hcomm a c)
  refine ⟨C, χ, hBC, ⟨hBC, hcomm, fun a b hb => ?_, fun a ha => ?_, fun c hc => ?_⟩, hχ⟩
  · rw [hχ _ (hB.conj_mem b hb a), hχ b hb, hconj]
  · have ha' : ∀ c ∈ C, pairing θ hcomm a c = 1 := fun c hc => by
      rw [← hχB]
      exact ha ⟨c, hc⟩
    let D : Subgroup A := C ⊔ Subgroup.zpowers a
    have hD : D ≤ leftPerp θ hcomm hconj ((C : Set A) ∪ {a}) := by
      refine sup_le (fun c hc s hs => ?_) ((Subgroup.zpowers_le).2 fun s hs => ?_)
      · rcases hs with hs | rfl
        · exact hiso c hc s hs
        · rw [pairing_swap, ha' c hc, inv_one]
      · rcases hs with hs | rfl
        · exact ha' s hs
        · exact pairing_self s
    have hDs : D ∈ s := ⟨hBC.trans le_sup_left, fun x hx x' hx' => by
      have : D ≤ rightPerp θ hcomm hconj x :=
        sup_le (fun c hc => hD hx c (Or.inl hc))
          ((Subgroup.zpowers_le).2 (hD hx a (Or.inr rfl)))
      exact this hx'⟩
    exact hCmax.eq_of_le hDs le_sup_left ▸ (le_sup_right : Subgroup.zpowers a ≤ D)
      (Subgroup.mem_zpowers a)
  · refine hnd c fun a => ?_
    rw [← hc a]
    exact (hχ _ (hcomm a c)).symm

end Polarization

end Langlands.Heisenberg

namespace Langlands.LocalGL2

universe u v

open LocalGL1 ValuativeRel Matrix Heisenberg
open scoped commutatorElement

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]
variable {A : ChainOrder} {v : Module.Basis (Fin 2) F E}

/-- The group $H^1$ has finite index in $J^1$: $J^1$ is compact and $H^1$ is open. -/
theorem finiteIndex_hOne (hv : IsAdapted A v) (m : ℕ) :
    ((hOne hv m).subgroupOf (jOne hv m)).FiniteIndex := by
  have hc : IsCompact (jOne hv m : Set (GL (Fin 2) F)) := by
    rw [jOne, Subgroup.coe_inf]
    exact (isCompact_unitsFilt A 1).inter_left
      (Subgroup.isClosed_of_isOpen _ (isOpen_jGroup hv m))
  have : CompactSpace (jOne hv m) := isCompact_iff_compactSpace.1 hc
  have ho : IsOpen (((hOne hv m).subgroupOf (jOne hv m) : Subgroup (jOne hv m)) :
      Set (jOne hv m)) := by
    rw [Subgroup.coe_subgroupOf]
    refine IsOpen.preimage continuous_subtype_val ?_
    rw [hOne, jOne, Subgroup.coe_inf]
    exact (isOpen_jGroup hv _).inter (isOpen_unitsFilt A 1)
  have := Subgroup.quotient_finite_of_isOpen _ ho
  exact Subgroup.finiteIndex_of_finite_quotient

variable (hv : IsAdapted A v) (ψ : AddChar F ℂ) (hψ : IsConductor ψ (-1)) {n : ℕ} {α : E}
  (hαA : Algebra.leftMulMatrix v α ∈ radPow F A (-n)) (ξ : Eˣ →* ℂˣ) (hξ : IsCompatible ψ n α ξ)

/-- The type character $\theta$ on $H^1$, as a character of the subgroup $H^1$ of $J^1$. -/
noncomputable def hOneChar (m : ℕ) (hm : m = n / 2) :
    (hOne hv m).subgroupOf (jOne hv m) →* ℂˣ where
  toFun b := typeChar hv ψ hψ n α hαA ξ hξ ⟨((b : jOne hv m) : GL (Fin 2) F), hm ▸ b.2.1⟩
  map_one' := by
    rw [← map_one (typeChar hv ψ hψ n α hαA ξ hξ)]
    rfl
  map_mul' b b' := by
    rw [← map_mul]
    rfl

/-- The value of `Langlands.LocalGL2.hOneChar`. -/
theorem hOneChar_apply (b : (hOne hv (n / 2)).subgroupOf (jOne hv (n / 2))) :
    hOneChar hv ψ hψ hαA ξ hξ (n / 2) rfl b =
      typeChar hv ψ hψ n α hαA ξ hξ ⟨((b : jOne hv (n / 2)) : GL (Fin 2) F), b.2.1⟩ :=
  rfl

variable [Algebra.IsQuadraticExtension F E]

/-- **The Heisenberg datum of even level** (BH §15.6). Let $\alpha$ be minimal of even level $n = 2m \ge 2$ and $\theta$ the type character. There are a subgroup $C$ with $H^1 \le C \le J^1$ and a character $\chi$ of $C$ extending $\theta|_{H^1}$ such that $(H^1, C, \chi)$ is a Heisenberg datum in $J^1$. -/
theorem exists_isHeisenbergDatum_jOne (hα : IsMinimalElt F n α) (hn : 2 * (n / 2) = n)
    (hm : 1 ≤ n / 2) :
    ∃ (C : Subgroup (jOne hv (n / 2))) (χ : C →* ℂˣ)
      (hBC : (hOne hv (n / 2)).subgroupOf (jOne hv (n / 2)) ≤ C),
      @IsHeisenbergDatum _ _ ((hOne hv (n / 2)).subgroupOf (jOne hv (n / 2))) C
        (normal_hOne hv hα (n / 2)) χ ∧
      ∀ (b : jOne hv (n / 2)) (hb : b ∈ (hOne hv (n / 2)).subgroupOf (jOne hv (n / 2))),
        χ ⟨b, hBC hb⟩ = typeChar hv ψ hψ n α hαA ξ hξ ⟨(b : GL (Fin 2) F), hb.1⟩ := by
  have := normal_hOne hv hα (n / 2)
  set θ := hOneChar hv ψ hψ hαA ξ hξ (n / 2) rfl
  have hcomm : ∀ a a' : jOne hv (n / 2), ⁅a, a'⁆ ∈ (hOne hv (n / 2)).subgroupOf (jOne hv (n / 2)) :=
    fun a a' => by
      rw [Subgroup.mem_subgroupOf, commutatorElement_def]
      exact commutator_mem_hOne hv hα a.2 a'.2
  have hconj : ∀ (a b : jOne hv (n / 2)) (hb : b ∈ (hOne hv (n / 2)).subgroupOf (jOne hv (n / 2))),
      θ ⟨a * b * a⁻¹, this.conj_mem b hb a⟩ = θ ⟨b, hb⟩ := fun a b hb =>
    typeChar_conj hv ψ hψ hαA ξ hξ hn hα.1 a.2.1 hb.1 hb.2 _
  obtain ⟨C, χ, hBC, hH, hχ⟩ := exists_isHeisenbergDatum (θ := θ) (hcomm := hcomm) hconj (fun c hc => by
    obtain ⟨z, hz, u, hu, hc'⟩ := exists_mem_hOne_mul hv hm c.2
    have huJ : u ∈ jOne hv (n / 2) :=
      ⟨unitsFilt_le_jGroup hv _ hu, unitsFilt_anti hm hu⟩
    have hzJ : z ∈ jOne hv (n / 2) := hOne_le_jOne hv _ hz
    have hcz : c = ⟨z, hzJ⟩ * ⟨u, huJ⟩ := Subtype.ext hc'
    have hu1 : u ∈ jGroup v hv (n / 2 + 1) := by
      refine mem_jGroup_succ_of_forall_psi hv ψ hψ hα hn hm hu fun u₀ hu₀ => ?_
      have hu₀J : u₀ ∈ jOne hv (n / 2) :=
        ⟨unitsFilt_le_jGroup hv _ hu₀, unitsFilt_anti hm hu₀⟩
      have h1 := hc ⟨u₀, hu₀J⟩
      change pairing θ hcomm _ c = 1 at h1
      rw [hcz, pairing_mul_right hconj, pairing_of_mem_right hconj _ hz, one_mul] at h1
      have hcm : u₀ * u * u₀⁻¹ * u⁻¹ ∈ jGroup v hv (n / 2 + 1) := by
        have := hcomm ⟨u₀, hu₀J⟩ ⟨u, huJ⟩
        rw [Subgroup.mem_subgroupOf, commutatorElement_def] at this
        exact this.1
      rw [← typeChar_commutator hv ψ hψ hαA ξ hξ hn hm hu₀ hu hcm]
      have h2 := congrArg Units.val h1
      rw [Units.val_one] at h2
      rw [← h2]
      rfl
    rw [hcz]
    exact mul_mem hz ⟨hu1, unitsFilt_anti hm hu⟩)
  exact ⟨C, χ, hBC, hH, fun b hb => hχ b hb⟩

end Langlands.LocalGL2
