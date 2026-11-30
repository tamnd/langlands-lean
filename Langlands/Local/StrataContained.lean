/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.StrataIntertwining
import Langlands.Local.AdaptedUnramified

/-!
# Strata contained in a representation

Let $\pi$ be an admissible smooth representation of $GL_2(F)$ and let $\psi$ be a character of $F$ of level one. The representation $\pi$ contains the stratum $(\mathfrak{A}, n, \alpha)$ if some nonzero vector $v$ satisfies $\pi(x) v = \psi_\alpha(x) v$ for each $x \in U^n_{\mathfrak{A}}$ (BH §12.5). This file proves that a nonzero vector fixed by $U^{n+1}_{\mathfrak{A}}$, with $n \ge 1$, gives a stratum $(\mathfrak{A}, n, \alpha)$ contained in $\pi$ (BH §12.5, §12.8).

## Main definitions

* `Langlands.LocalGL2.ContainsStratum`: the representation $\pi$ contains the stratum $(\mathfrak{A}, n, \alpha)$.

## Main results

* `Langlands.LocalGL2.exists_common_eigenvector`: commuting operators on a nonzero finite-dimensional complex space have a common eigenvector.
* `Langlands.LocalGL2.exists_eq_psi_trace_radPow`: each character of $\mathfrak{P}^m_{\mathfrak{A}}$ that is trivial on $\mathfrak{P}^N_{\mathfrak{A}}$ is $y \mapsto \psi(\mathrm{tr}(\alpha y))$ for some $\alpha \in \mathfrak{P}^{1-N}_{\mathfrak{A}}$.
* `Langlands.LocalGL2.exists_containsStratum`: a nonzero vector fixed by $U^{n+1}_{\mathfrak{A}}$ gives a stratum $(\mathfrak{A}, n, \alpha)$ contained in $\pi$.

## Proof notes

The commuting operators have a common eigenvector by induction on the dimension: if one of them is not a scalar, one of its eigenspaces is smaller and stable under the others. The duality is a counting argument. Left multiplication by $\Pi^{1-N-m}_{\mathfrak{A}}$ and the pairing $\psi(\mathrm{tr}(xy))$ give an injective map from the finite group $\mathfrak{P}^m_{\mathfrak{A}} / \mathfrak{P}^N_{\mathfrak{A}}$ to its group of characters, and the two groups have the same number of elements. For $n \ge 1$ the group $U^n_{\mathfrak{A}}$ acts on $V^{U^{n+1}_{\mathfrak{A}}}$ by commuting operators, since commutators of $U^n_{\mathfrak{A}}$ lie in $U^{2n}_{\mathfrak{A}}$. A common eigenvector gives a character of $U^n_{\mathfrak{A}} / U^{n+1}_{\mathfrak{A}} \cong \mathfrak{P}^n_{\mathfrak{A}} / \mathfrak{P}^{n+1}_{\mathfrak{A}}$, which is $\psi_\alpha$ by duality.

## Still open

* The fundamental strata, their classification and the exhaustion of the cuspidal representations of positive level (BH §12.9 to §15).

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, §12.
-/

namespace Langlands.LocalGL2

open LocalGL1 ValuativeRel Matrix ChainOrder SmoothRep

universe u

section Eigen

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Common eigenvectors.** Let $S$ be a nonzero finite-dimensional subspace of $V$ that is stable under a family of operators, and assume that the operators commute on $S$. Then they have a common eigenvector in $S$. -/
theorem exists_common_eigenvector {ι : Type*} (T : ι → Module.End ℂ V) :
    ∀ (S : Submodule ℂ V), FiniteDimensional ℂ S → S ≠ ⊥ → (∀ i, ∀ v ∈ S, T i v ∈ S) →
      (∀ i j, ∀ v ∈ S, T i (T j v) = T j (T i v)) →
      ∃ v ∈ S, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, T i v = c • v := by
  intro S
  induction h : Module.finrank ℂ S using Nat.strong_induction_on generalizing S with
  | _ d ih =>
  intro hfin hS hst hcomm
  by_cases hsc : ∀ i, ∃ c : ℂ, ∀ v ∈ S, T i v = c • v
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    exact ⟨v, hv, hv0, fun i => (hsc i).imp fun c hc => hc v hv⟩
  push Not at hsc
  obtain ⟨i, hi⟩ := hsc
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.2 hS
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((T i).restrict (hst i))
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  have hTw : T i w = μ • (w : V) := by
    have := congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hw.1)
    simpa [LinearMap.restrict_apply] using this
  let S' : Submodule ℂ V := S ⊓ LinearMap.ker (T i - μ • LinearMap.id)
  have hmem : ∀ v, v ∈ S' ↔ v ∈ S ∧ T i v = μ • v := by
    intro v
    simp [S', sub_eq_zero]
  have hS'S : S' < S := by
    refine lt_of_le_of_ne inf_le_left fun he => ?_
    obtain ⟨v, hv, hne⟩ := hi μ
    exact hne ((hmem v).1 (he ▸ hv)).2
  have : FiniteDimensional ℂ S' := Submodule.finiteDimensional_of_le inf_le_left
  have hlt : Module.finrank ℂ S' < d := h ▸ Submodule.finrank_lt_finrank_of_lt hS'S
  have hS'0 : S' ≠ ⊥ := by
    intro hb
    have hw' : (w : V) ∈ S' := (hmem _).2 ⟨w.2, hTw⟩
    rw [hb, Submodule.mem_bot] at hw'
    exact hw.2 (Subtype.ext hw')
  obtain ⟨v, hv, hv0, hc⟩ := ih _ hlt S' rfl this hS'0
    (fun j v hv => by
      obtain ⟨hvS, hvT⟩ := (hmem v).1 hv
      refine (hmem _).2 ⟨hst j v hvS, ?_⟩
      rw [hcomm i j v hvS, hvT, map_smul])
    (fun j k v hv => hcomm j k v ((hmem v).1 hv).1)
  exact ⟨v, hS'S.le hv, hv0, hc⟩

end Eigen

section Duality

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **Trace duality for $M_2(F)$** (BH §12.8). Let $\psi$ have level one, and let $\chi$ be a character of $\mathfrak{P}^m_{\mathfrak{A}}$ that is trivial on $\mathfrak{P}^N_{\mathfrak{A}}$. Then there is $\alpha \in \mathfrak{P}^{1-N}_{\mathfrak{A}}$ with $\chi(y) = \psi(\mathrm{tr}(\alpha y))$ for each $y \in \mathfrak{P}^m_{\mathfrak{A}}$. -/
theorem exists_eq_psi_trace_radPow {ψ : AddChar F ℂ} (hψ : IsConductor ψ (-1)) (A : ChainOrder)
    (m N : ℤ) (χ : AddChar (radPow F A m) ℂ)
    (hχ : ∀ y : radPow F A m, (y : Matrix (Fin 2) (Fin 2) F) ∈ radPow F A N → χ y = 1) :
    ∃ α ∈ radPow F A (1 - N), ∀ y : radPow F A m,
      χ y = ψ (α * (y : Matrix (Fin 2) (Fin 2) F)).trace := by
  let G := radPow F A m
  let H : AddSubgroup G := (radPow F A N).addSubgroupOf G
  have hH : ∀ y : G, y ∈ H ↔ (y : Matrix (Fin 2) (Fin 2) F) ∈ radPow F A N :=
    fun y => AddSubgroup.mem_addSubgroupOf
  set γ : Matrix (Fin 2) (Fin 2) F := ((piGL F A ^ (1 - N - m) : GL (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F) with hγ
  have hγz : ∀ z, z ∈ radPow F A N ↔ γ * z ∈ radPow F A (1 - m) := fun z => by
    rw [zpow_mul_mem_iff A (1 - N - m) N z, show N + (1 - N - m) = 1 - m by ring]
  have hγm : ∀ z ∈ radPow F A m, γ * z ∈ radPow F A (1 - N) := fun z hz => by
    have := (zpow_mul_mem_iff A (1 - N - m) m z).1 hz
    rwa [show m + (1 - N - m) = 1 - N by ring] at this
  have hpair : ∀ k : ℤ, ∀ a y, a ∈ radPow F A (1 - k) → y ∈ radPow F A k →
      ψ (a * y).trace = 1 := by
    intro k a y ha hy
    refine hψ.trivial _ ?_
    rw [neg_neg]
    exact trace_mul_mem_ordBall_one (by omega) ha hy
  let tc : G → AddChar G ℂ := fun z =>
    { toFun := fun y => ψ (γ * z * y).trace
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b => by
        simp only [AddSubgroup.coe_add, mul_add, Matrix.trace_add, AddChar.map_add_eq_mul] }
  have htc : ∀ z y, tc z y = ψ (γ * z * y).trace := fun z y => rfl
  have hwell : ∀ z : G, ∀ h ∈ H, tc z h = 1 := by
    intro z h hh
    rw [htc]
    exact hpair N _ _ (hγm _ z.2) ((hH h).1 hh)
  let Ψ : G ⧸ H → AddChar (G ⧸ H) ℂ := fun q => Quotient.liftOn' q
    (fun z => quotChar (tc z) (hwell z)) (by
      intro a b hab
      rw [QuotientAddGroup.leftRel_apply] at hab
      refine DFunLike.ext _ _ fun q => ?_
      induction q using QuotientAddGroup.induction_on with | H y => ?_
      show ψ (γ * a * y).trace = ψ (γ * b * y).trace
      have hb : γ * (b : Matrix (Fin 2) (Fin 2) F) * y =
          γ * a * y + γ * ((-a + b : G) : Matrix (Fin 2) (Fin 2) F) * y := by
        push_cast
        noncomm_ring
      rw [hb, Matrix.trace_add, AddChar.map_add_eq_mul,
        hpair m _ _ ((hγz _).1 ((hH _).1 hab)) y.2, mul_one])
  have hΨ : ∀ z y : G, Ψ (QuotientAddGroup.mk z) (QuotientAddGroup.mk y) =
      ψ (γ * z * y).trace := fun z y => rfl
  have hinj : Function.Injective Ψ := by
    intro q₁ q₂ hq
    induction q₁ using QuotientAddGroup.induction_on with | H a => ?_
    induction q₂ using QuotientAddGroup.induction_on with | H b => ?_
    have hall : ∀ y ∈ radPow F A m,
        ψ ((γ * ((b : Matrix (Fin 2) (Fin 2) F) - a)) * y).trace = 1 := by
      intro y hy
      have h1 := congrArg (fun f : AddChar (G ⧸ H) ℂ => f (QuotientAddGroup.mk ⟨y, hy⟩)) hq
      simp only [hΨ] at h1
      have hb : γ * (b : Matrix (Fin 2) (Fin 2) F) * y =
          γ * a * y + (γ * ((b : Matrix (Fin 2) (Fin 2) F) - a)) * y := by
        noncomm_ring
      rw [hb, Matrix.trace_add, AddChar.map_add_eq_mul] at h1
      exact (mul_eq_left₀ (addChar_ne_zero ψ _)).1 h1.symm
    have h1 := mem_radPow_of_forall_psi_trace hψ hall
    rw [QuotientAddGroup.eq, hH]
    have h3 : ((-a + b : G) : Matrix (Fin 2) (Fin 2) F) = (b : Matrix (Fin 2) (Fin 2) F) - a := by
      push_cast
      abel
    rw [h3]
    exact (hγz _).2 h1
  have : CompactSpace G := isCompact_iff_compactSpace.mp (isCompact_radPow A m)
  have hopen : IsOpen (H : Set G) := by
    rw [AddSubgroup.coe_addSubgroupOf]
    exact (isOpen_radPow A N).preimage continuous_subtype_val
  have : Finite (G ⧸ H) := AddSubgroup.quotient_finite_of_isOpen H hopen
  classical
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hbij : Function.Bijective Ψ :=
    (Fintype.bijective_iff_injective_and_card Ψ).2 ⟨hinj, AddChar.card_eq.symm⟩
  obtain ⟨q, hq⟩ := hbij.2 (quotChar χ (fun h hh => hχ h ((hH h).1 hh)))
  induction q using QuotientAddGroup.induction_on with | H z => ?_
  refine ⟨γ * z, hγm _ z.2, fun y => ?_⟩
  have h1 := congrArg (fun f : AddChar (G ⧸ H) ℂ => f (QuotientAddGroup.mk y)) hq
  simp only [hΨ, quotChar_mk] at h1
  exact h1.symm

end Duality

section Strata

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **Commutators of $U^n_{\mathfrak{A}}$.** For $n \ge 1$ and $g, h \in U^n_{\mathfrak{A}}$, the commutator $g^{-1} h^{-1} g h$ lies in $U^{n+1}_{\mathfrak{A}}$, since $g^{-1} h^{-1} g h - 1 = g^{-1} h^{-1} (gh - hg)$ and $gh - hg = (g - 1)(h - 1) - (h - 1)(g - 1) \in \mathfrak{P}^{2n}_{\mathfrak{A}}$. -/
theorem commutator_mem_unitsFilt {A : ChainOrder} {n : ℕ} (hn : 1 ≤ n) {g h : GL (Fin 2) F}
    (hg : g ∈ unitsFilt F A n) (hh : h ∈ unitsFilt F A n) :
    g⁻¹ * h⁻¹ * g * h ∈ unitsFilt F A (n + 1) := by
  rw [mem_unitsFilt_iff (by omega)]
  have hG : ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * g = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hH : ((h⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * h = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have e : ((g⁻¹ * h⁻¹ * g * h : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) - 1 =
      ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * ((h⁻¹ : GL (Fin 2) F) :
        Matrix (Fin 2) (Fin 2) F) *
        (((g : Matrix (Fin 2) (Fin 2) F) - 1) * ((h : Matrix (Fin 2) (Fin 2) F) - 1) -
          ((h : Matrix (Fin 2) (Fin 2) F) - 1) * ((g : Matrix (Fin 2) (Fin 2) F) - 1)) := by
    simp only [Units.val_mul]
    calc _ = ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
          ((h⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * g * h -
          ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
          (((h⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * h) * g := by
          rw [hH, mul_one, hG]
      _ = _ := by noncomm_ring
  rw [e]
  have hX := (mem_unitsFilt_iff hn).1 hg
  have hY := (mem_unitsFilt_iff hn).1 hh
  have := mul_mem_radPow
    (mul_mem_radPow (unitsFilt_anti (Nat.zero_le n) ((unitsFilt F A n).inv_mem hg)).1
      (unitsFilt_anti (Nat.zero_le n) ((unitsFilt F A n).inv_mem hh)).1)
    (sub_mem (mul_mem_radPow hX hY) (mul_mem_radPow hY hX))
  exact radPow_anti (by push_cast; omega) this

/-- The representation $\pi$ **contains the stratum** $(\mathfrak{A}, n, \alpha)$ (BH §12.5): some nonzero vector $v$ satisfies $\pi(g) v = \psi_\alpha(g) v$ for each $g \in U^n_{\mathfrak{A}}$. -/
def ContainsStratum (π : SmoothRep (GL (Fin 2) F)) (ψ : AddChar F ℂ) (A : ChainOrder) (n : ℕ)
    (α : Matrix (Fin 2) (Fin 2) F) : Prop :=
  ∃ v : π.V, v ≠ 0 ∧ ∀ g ∈ unitsFilt F A n, π.ρ g v = psiAlphaFun F ψ α g • v

/-- **Representations contain strata** (BH §12.5 and §12.8). Let $\pi$ be admissible, let $\psi$ have level one and let $n \ge 1$. If $\pi$ has a nonzero vector fixed by $U^{n+1}_{\mathfrak{A}}$, then $\pi$ contains a stratum $(\mathfrak{A}, n, \alpha)$ with $\alpha \in \mathfrak{P}^{-n}_{\mathfrak{A}}$. -/
theorem exists_containsStratum {π : SmoothRep (GL (Fin 2) F)} (hπ : π.IsAdmissible)
    {ψ : AddChar F ℂ} (hψ : IsConductor ψ (-1)) (A : ChainOrder) {n : ℕ} (hn : 1 ≤ n)
    (hne : fixedVectors π.ρ (unitsFilt F A (n + 1)) ≠ ⊥) :
    ∃ α ∈ radPow F A (-n), ContainsStratum π ψ A n α := by
  set W := fixedVectors π.ρ (unitsFilt F A (n + 1)) with hWdef
  have hfin : FiniteDimensional ℂ W := hπ _ (isOpen_unitsFilt A (n + 1))
  have hst : ∀ g : unitsFilt F A n, ∀ v ∈ W, π.ρ g v ∈ W := by
    intro g v hv h hh
    have hc := conj_mem_unitsFilt
      (unitsFilt_anti (Nat.zero_le n) ((unitsFilt F A n).inv_mem g.2)) hh
    rw [inv_inv] at hc
    have e : h * (g : GL (Fin 2) F) = g * ((g : GL (Fin 2) F)⁻¹ * h * g) := by group
    rw [← mul_apply_eq_comp, ← map_mul, e, map_mul, mul_apply_eq_comp, hv _ hc]
  have hcomm : ∀ g h : unitsFilt F A n, ∀ v ∈ W,
      π.ρ g (π.ρ h v) = π.ρ h (π.ρ g v) := by
    intro g h v hv
    have hc := commutator_mem_unitsFilt hn g.2 h.2
    have e : (g : GL (Fin 2) F) * h = h * g * ((g : GL (Fin 2) F)⁻¹ * (h : GL (Fin 2) F)⁻¹ * g * h) := by
      group
    rw [← mul_apply_eq_comp, ← map_mul, e, map_mul, mul_apply_eq_comp, hv _ hc, map_mul,
      mul_apply_eq_comp]
  obtain ⟨w, hwW, hw0, hc⟩ := exists_common_eigenvector (fun g : unitsFilt F A n => π.ρ g) W hfin
    hne hst hcomm
  choose c hc using hc
  have hsmul : ∀ a b : ℂ, a • w = b • w → a = b := fun a b h => smul_left_injective ℂ hw0 h
  have hmul : ∀ g h : unitsFilt F A n, c (g * h) = c g * c h := by
    intro g h
    apply hsmul
    rw [← hc, Subgroup.coe_mul, map_mul, mul_apply_eq_comp, hc, map_smul, hc, smul_smul,
      mul_comm (c h)]
  have hone : ∀ g : unitsFilt F A n, (g : GL (Fin 2) F) ∈ unitsFilt F A (n + 1) → c g = 1 :=
    fun g hg => hsmul _ _ (by rw [← hc, one_smul]; exact hwW _ hg)
  have hcongr : ∀ g h : unitsFilt F A n,
      (((h : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) - (g : GL (Fin 2) F)) ∈
        radPow F A (n + 1) → c g = c h := by
    intro g h hgh
    have key : ((g⁻¹ * h : unitsFilt F A n) : GL (Fin 2) F) ∈ unitsFilt F A (n + 1) := by
      rw [mem_unitsFilt_iff (by omega)]
      have e : (((g⁻¹ * h : unitsFilt F A n) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) - 1 =
          (((g : GL (Fin 2) F)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
            (((h : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) - (g : GL (Fin 2) F)) := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [mul_sub, ← Units.val_mul ((g : GL (Fin 2) F)⁻¹) (g : GL (Fin 2) F), inv_mul_cancel,
          Units.val_one, Units.val_mul]
      rw [e]
      have := mul_mem_radPow
        (unitsFilt_anti (Nat.zero_le n) ((unitsFilt F A n).inv_mem g.2)).1 hgh
      rwa [zero_add] at this
    rw [show h = g * (g⁻¹ * h) by group, hmul, hone _ key, mul_one]
  choose x hxU hx using fun y : radPow F A n => exists_unitsFilt_eq_one_add (A := A) hn y.2
  let xs : radPow F A n → unitsFilt F A n := fun y => ⟨x y, hxU y⟩
  have hxs : ∀ y, (((xs y : GL (Fin 2) F)) : Matrix (Fin 2) (Fin 2) F) = 1 + y := hx
  let χ : AddChar (radPow F A n) ℂ :=
    { toFun := fun y => c (xs y)
      map_zero_eq_one' := hone _ (by
        rw [mem_unitsFilt_iff (by omega), hxs]
        simp)
      map_add_eq_mul' := fun a b => by
        rw [hcongr (xs (a + b)) (xs a * xs b) ?_, hmul]
        have e : ((((xs a * xs b : unitsFilt F A n) : GL (Fin 2) F)) : Matrix (Fin 2) (Fin 2) F) -
            ((xs (a + b) : GL (Fin 2) F)) =
            (a : Matrix (Fin 2) (Fin 2) F) * b := by
          rw [Subgroup.coe_mul, Units.val_mul, hxs, hxs, hxs, AddSubgroup.coe_add]
          noncomm_ring
        rw [e]
        exact radPow_anti (by omega) (mul_mem_radPow a.2 b.2) }
  have hχ : ∀ y : radPow F A n, (y : Matrix (Fin 2) (Fin 2) F) ∈ radPow F A ((n : ℤ) + 1) →
      χ y = 1 := by
    intro y hy
    refine hone _ ?_
    rw [mem_unitsFilt_iff (by omega), hxs, add_sub_cancel_left]
    exact_mod_cast hy
  obtain ⟨α, hα, hαχ⟩ := exists_eq_psi_trace_radPow hψ A n (n + 1) χ hχ
  refine ⟨α, by rw [show (-(n : ℤ)) = 1 - ((n : ℤ) + 1) by ring]; exact hα, w, hw0,
    fun g hg => ?_⟩
  let y : radPow F A n := ⟨(g : Matrix (Fin 2) (Fin 2) F) - 1, (mem_unitsFilt_iff hn).1 hg⟩
  have h1 : c ⟨g, hg⟩ = c (xs y) := hcongr _ _ (by
    show (((xs y : GL (Fin 2) F)) : Matrix (Fin 2) (Fin 2) F) - g ∈ _
    rw [hxs, show (1 : Matrix (Fin 2) (Fin 2) F) + ((g : Matrix (Fin 2) (Fin 2) F) - 1) - g = 0 by
      abel]
    exact zero_mem _)
  calc π.ρ g w = c ⟨g, hg⟩ • w := hc ⟨g, hg⟩
    _ = psiAlphaFun F ψ α g • w := by
      rw [h1, show c (xs y) = χ y from rfl, hαχ y]
      rfl

end Strata

end Langlands.LocalGL2
