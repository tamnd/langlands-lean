/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.StrataIntertwining

/-!
# The groups of the cuspidal types of even level

Let $F$ be a nonarchimedean local field, $\mathfrak{A}$ a chain order of $M_2(F)$, $E/F$ a quadratic extension embedded in $M_2(F)$ by a basis adapted to $\mathfrak{A}$, and $\alpha \in E$ minimal of level $n$. For even $n = 2m$ the cuspidal types live on $J_\alpha = E^\times U^m_{\mathfrak{A}}$, and their construction goes through the groups $J^1 = E^\times U^m_{\mathfrak{A}} \cap U^1_{\mathfrak{A}}$ and $H^1 = E^\times U^{m+1}_{\mathfrak{A}} \cap U^1_{\mathfrak{A}}$ (BH §15.6). This file proves the group theory of $J^1 / H^1$ that the Heisenberg construction needs.

The map $\delta(g) = g^{-1} \alpha g - \alpha$ sends $J^1$ into $\mathfrak{P}^{m-n}_{\mathfrak{A}}$. Modulo $\mathfrak{P}^{m+1-n}_{\mathfrak{A}}$ it is a homomorphism, and by the conjugation criterion of BH §15.1 its kernel is $H^1$. So $H^1$ is normal in $J^1$ and each commutator of $J^1$ lies in $H^1$.

Let $\theta$ be the type character `typeChar` of $E^\times U^{m+1}_{\mathfrak{A}}$. The file proves that $\theta$ is invariant under conjugation by $J_\alpha$ on $H^1$, that $\theta([u, u']) = \psi(\mathrm{tr}(\alpha [u - 1, u' - 1]))$ for $u, u' \in U^m_{\mathfrak{A}}$, and that the radical of this pairing on $U^m_{\mathfrak{A}}$ lies in $H^1$.

## Main definitions

* `Langlands.LocalGL2.jOne`: the group $J^1 = E^\times U^m_{\mathfrak{A}} \cap U^1_{\mathfrak{A}}$.
* `Langlands.LocalGL2.hOne`: the group $H^1 = E^\times U^{m+1}_{\mathfrak{A}} \cap U^1_{\mathfrak{A}}$.
* `Langlands.LocalGL2.conjSub`: the matrix $\delta(g) = g^{-1} \alpha g - \alpha$.
* `Langlands.LocalGL2.conjSubHom`: the homomorphism $J^1 \to \mathfrak{P}^{m-n}_{\mathfrak{A}} / \mathfrak{P}^{m+1-n}_{\mathfrak{A}}$ given by $\delta$.

## Main results

* `Langlands.LocalGL2.conjSubHom_eq_one_iff`, `Langlands.LocalGL2.hOne_subgroupOf_eq_ker`: the kernel of $\delta$ on $J^1$ is $H^1$.
* `Langlands.LocalGL2.normal_hOne`, `Langlands.LocalGL2.commutator_mem_hOne`: $H^1$ is normal in $J^1$, and $[J^1, J^1] \subseteq H^1$.
* `Langlands.LocalGL2.exists_mem_hOne_mul`: $J^1 = H^1 U^m_{\mathfrak{A}}$.
* `Langlands.LocalGL2.conj_mem_hOne`, `Langlands.LocalGL2.typeChar_conj`: $J_\alpha$ normalizes $H^1$ and fixes $\theta$.
* `Langlands.LocalGL2.typeChar_commutator`: $\theta([u, u']) = \psi(\mathrm{tr}(\alpha [u - 1, u' - 1]))$ for $u, u' \in U^m_{\mathfrak{A}}$.
* `Langlands.LocalGL2.mem_jGroup_succ_of_forall_psi`: if $u' \in U^m_{\mathfrak{A}}$ pairs trivially with $U^m_{\mathfrak{A}}$, then $u' \in E^\times U^{m+1}_{\mathfrak{A}}$.

## Proof notes

For $g \in U^1_{\mathfrak{A}}$ and $X \in \mathfrak{P}^k_{\mathfrak{A}}$ one has $g^{-1} X g - X \in \mathfrak{P}^{k+1}_{\mathfrak{A}}$, and $\delta(g h) = h^{-1} \delta(g) h + \delta(h)$. This gives the homomorphism. For the invariance of $\theta$, write $a = y u$ with $y \in E^\times$ and $u \in U^m_{\mathfrak{A}}$. Then $u b u^{-1} = b w$ with $w = b^{-1} u b u^{-1} \in U^{m+1}_{\mathfrak{A}}$, and $\mathrm{tr}(\alpha (w - 1)) \equiv \mathrm{tr}(\delta(b^{-1}) (u - 1))$ modulo $\mathfrak{p}_F$, which lies in $\mathfrak{p}_F$ because $\delta(b^{-1}) \in \mathfrak{P}^{1-m}_{\mathfrak{A}}$. The radical statement is trace duality followed by the conjugation criterion.

## Still open

* The polarization of $J^1 / H^1$ and the Heisenberg representation of $J^1$ (BH §15.6), which use these results.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, §15.6 and §19.
-/

namespace Langlands.LocalGL2

universe u v

open LocalGL1 ValuativeRel Matrix

section Groups

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]
variable {A : ChainOrder} {v : Module.Basis (Fin 2) F E}

/-- The group $J^1 = E^\times U^m_{\mathfrak{A}} \cap U^1_{\mathfrak{A}}$. For $m \ge 1$ it is $U^1_E U^m_{\mathfrak{A}}$. -/
def jOne (hv : IsAdapted A v) (m : ℕ) : Subgroup (GL (Fin 2) F) :=
  jGroup v hv m ⊓ unitsFilt F A 1

/-- The group $H^1 = E^\times U^{m+1}_{\mathfrak{A}} \cap U^1_{\mathfrak{A}}$. -/
def hOne (hv : IsAdapted A v) (m : ℕ) : Subgroup (GL (Fin 2) F) :=
  jOne hv (m + 1)

/-- Membership in $J^1$. -/
theorem mem_jOne (hv : IsAdapted A v) (m : ℕ) (g : GL (Fin 2) F) :
    g ∈ jOne hv m ↔ g ∈ jGroup v hv m ∧ g ∈ unitsFilt F A 1 :=
  Iff.rfl

/-- Membership in $H^1$. -/
theorem mem_hOne (hv : IsAdapted A v) (m : ℕ) (g : GL (Fin 2) F) :
    g ∈ hOne hv m ↔ g ∈ jGroup v hv (m + 1) ∧ g ∈ unitsFilt F A 1 :=
  Iff.rfl

/-- The group $H^1$ lies in $J^1$. -/
theorem hOne_le_jOne (hv : IsAdapted A v) (m : ℕ) : hOne hv m ≤ jOne hv m :=
  inf_le_inf_right _ (jGroup_anti hv (Nat.le_succ m))

/-- The group $J^1$ lies in the normalizer $\mathfrak{K}_{\mathfrak{A}}$. -/
theorem jOne_le_normalizer (hv : IsAdapted A v) (m : ℕ) : jOne hv m ≤ normalizer F A :=
  fun _ hg => unitsFilt_le_normalizer A (unitsFilt_anti (Nat.zero_le 1) hg.2)

/-- For $m \ge 1$, $J^1 = H^1 U^m_{\mathfrak{A}}$: each element of $J^1$ is $z u$ with $z \in E^\times \cap U^1_{\mathfrak{A}} \subseteq H^1$ and $u \in U^m_{\mathfrak{A}}$. -/
theorem exists_mem_hOne_mul (hv : IsAdapted A v) {m : ℕ} (hm : 1 ≤ m) {a : GL (Fin 2) F}
    (ha : a ∈ jOne hv m) : ∃ z ∈ hOne hv m, ∃ u ∈ unitsFilt F A m, a = z * u := by
  obtain ⟨y, u, hu, rfl⟩ := (mem_jGroup_iff_exists_mul hv m a).1 ha.1
  refine ⟨embGL v y, ⟨embGL_mem_jGroup hv _ y, ?_⟩, u, hu, rfl⟩
  have e : embGL v y = (embGL v y * u) * u⁻¹ := by group
  rw [e]
  exact (unitsFilt F A 1).mul_mem ha.2 ((unitsFilt F A 1).inv_mem (unitsFilt_anti hm hu))

variable (v) in
/-- The matrix $\delta(g) = g^{-1} \alpha g - \alpha$. -/
noncomputable def conjSub (α : E) (g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F :=
  ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * Algebra.leftMulMatrix v α *
    (g : Matrix (Fin 2) (Fin 2) F) - Algebra.leftMulMatrix v α

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Valuation.HasExtension (valuation F) (valuation E)] in
/-- The cocycle rule $\delta(g h) = h^{-1} \delta(g) h + \delta(h)$. -/
theorem conjSub_mul (α : E) (g h : GL (Fin 2) F) :
    conjSub v α (g * h) = ((h⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * conjSub v α g *
      (h : Matrix (Fin 2) (Fin 2) F) + conjSub v α h := by
  simp only [conjSub, _root_.mul_inv_rev, Units.val_mul]
  noncomm_ring

/-- For $h \in U^1_{\mathfrak{A}}$ and $X \in \mathfrak{P}^k_{\mathfrak{A}}$, $h^{-1} X h - X \in \mathfrak{P}^{k+1}_{\mathfrak{A}}$. -/
theorem conj_sub_mem_radPow_succ {k : ℤ} {X : Matrix (Fin 2) (Fin 2) F} (hX : X ∈ radPow F A k)
    {h : GL (Fin 2) F} (hh : h ∈ unitsFilt F A 1) :
    ((h⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * X * (h : Matrix (Fin 2) (Fin 2) F) - X ∈
      radPow F A (k + 1) := by
  set H : Matrix (Fin 2) (Fin 2) F := (h : Matrix (Fin 2) (Fin 2) F)
  set Hi : Matrix (Fin 2) (Fin 2) F := ((h⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
  have hHi : Hi * H = 1 := Units.inv_mul h
  have e : Hi * X * H - X = Hi * (X * (H - 1) - (H - 1) * X) := by
    calc Hi * X * H - X = Hi * X * H - Hi * H * X := by rw [hHi, one_mul]
      _ = Hi * (X * (H - 1) - (H - 1) * X) := by noncomm_ring
  have h1 : H - 1 ∈ radPow F A 1 := by exact_mod_cast hh.2.2
  have h2 : X * (H - 1) - (H - 1) * X ∈ radPow F A (k + 1) := by
    have a1 := mul_mem_radPow hX h1
    have a2 := mul_mem_radPow h1 hX
    rw [add_comm 1 k] at a2
    exact sub_mem a1 a2
  rw [e]
  have := mul_mem_radPow (mem_order.1 hh.2.1) h2
  rwa [zero_add] at this

variable (hv : IsAdapted A v) {n : ℕ} {α : E}

/-- The homomorphism $\delta : J^1 \to \mathfrak{P}^{m-n}_{\mathfrak{A}} / \mathfrak{P}^{m+1-n}_{\mathfrak{A}}$, $g \mapsto g^{-1} \alpha g - \alpha$, for $\alpha \in \mathfrak{p}^{-n}_E$. -/
noncomputable def conjSubHom (hα : α ∈ ordBall E (-n)) (m : ℕ) :
    jOne hv m →* Multiplicative (Matrix (Fin 2) (Fin 2) F ⧸ radPow F A ((m : ℤ) + 1 - n)) where
  toFun g := Multiplicative.ofAdd (QuotientAddGroup.mk (conjSub v α g))
  map_one' := by simp [conjSub]
  map_mul' g h := by
    rw [← ofAdd_add, ← QuotientAddGroup.mk_add]
    congr 1
    rw [QuotientAddGroup.eq_iff_sub_mem, Subgroup.coe_mul, conjSub_mul]
    have hD := hv.conj_sub_mem_of_mem_jGroup hα g.2.1
    have := conj_sub_mem_radPow_succ hD h.2.2
    rw [show (m : ℤ) - n + 1 = m + 1 - n by ring] at this
    convert this using 1
    simp only [conjSub]
    abel

/-- The value of $\delta$. -/
theorem conjSubHom_apply (hα : α ∈ ordBall E (-n)) (m : ℕ) (g : jOne hv m) :
    conjSubHom hv hα m g = Multiplicative.ofAdd (QuotientAddGroup.mk (conjSub v α g)) :=
  rfl

variable [Algebra.IsQuadraticExtension F E]

/-- The kernel of $\delta$ on $J^1$ is $H^1$ (BH §15.1). -/
theorem conjSubHom_eq_one_iff (hα : IsMinimalElt F n α) (m : ℕ) (g : jOne hv m) :
    conjSubHom hv hα.1 m g = 1 ↔ (g : GL (Fin 2) F) ∈ hOne hv m := by
  rw [conjSubHom_apply, ofAdd_eq_one, QuotientAddGroup.eq_zero_iff]
  have hc : (((m + 1 : ℕ) : ℤ) - n) = (m : ℤ) + 1 - n := by push_cast; ring
  constructor
  · intro h
    refine ⟨hv.mem_jGroup_of_conj_sub_mem hα (by omega) (jOne_le_normalizer hv m g.2) ?_, g.2.2⟩
    rw [hc]
    exact h
  · intro h
    have := hv.conj_sub_mem_of_mem_jGroup hα.1 h.1
    rwa [hc] at this

/-- The group $H^1$ is the kernel of $\delta$ on $J^1$. -/
theorem hOne_subgroupOf_eq_ker (hα : IsMinimalElt F n α) (m : ℕ) :
    (hOne hv m).subgroupOf (jOne hv m) = (conjSubHom hv hα.1 m).ker := by
  ext g
  rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, conjSubHom_eq_one_iff hv hα]

/-- The group $H^1$ is normal in $J^1$. -/
theorem normal_hOne (hα : IsMinimalElt F n α) (m : ℕ) :
    ((hOne hv m).subgroupOf (jOne hv m)).Normal := by
  rw [hOne_subgroupOf_eq_ker hv hα]
  exact MonoidHom.normal_ker _

/-- Each commutator of $J^1$ lies in $H^1$. -/
theorem commutator_mem_hOne (hα : IsMinimalElt F n α) {m : ℕ} {a b : GL (Fin 2) F}
    (ha : a ∈ jOne hv m) (hb : b ∈ jOne hv m) : a * b * a⁻¹ * b⁻¹ ∈ hOne hv m := by
  have h := (conjSubHom_eq_one_iff hv hα m (⟨a, ha⟩ * ⟨b, hb⟩ * ⟨a, ha⟩⁻¹ * ⟨b, hb⟩⁻¹)).1 (by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (conjSubHom hv hα.1 m ⟨a, ha⟩),
      mul_assoc, mul_assoc, mul_inv_cancel_left, mul_inv_cancel])
  simpa using h

end Groups

section TypeChar

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]
variable {A : ChainOrder} {v : Module.Basis (Fin 2) F E}

/-- For $b \in U^1_{\mathfrak{A}}$ and $u \in U^m_{\mathfrak{A}}$ with $m \ge 1$, the commutator $b^{-1} u b u^{-1}$ lies in $U^{m+1}_{\mathfrak{A}}$. -/
theorem inv_mul_mul_mem_unitsFilt_succ {m : ℕ} {b u : GL (Fin 2) F} (hb : b ∈ unitsFilt F A 1)
    (hu : u ∈ unitsFilt F A m) : b⁻¹ * u * b * u⁻¹ ∈ unitsFilt F A (m + 1) := by
  rw [mem_unitsFilt_iff (by omega)]
  set B : Matrix (Fin 2) (Fin 2) F := (b : Matrix (Fin 2) (Fin 2) F)
  set Bi : Matrix (Fin 2) (Fin 2) F := ((b⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
  set U : Matrix (Fin 2) (Fin 2) F := (u : Matrix (Fin 2) (Fin 2) F)
  set Ui : Matrix (Fin 2) (Fin 2) F := ((u⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
  have hBi : Bi * B = 1 := Units.inv_mul b
  have hUi : U * Ui = 1 := Units.mul_inv u
  have e : ((b⁻¹ * u * b * u⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) - 1 =
      (Bi * (U - 1) * B - (U - 1)) * Ui := by
    simp only [Units.val_mul]
    calc Bi * U * B * Ui - 1 = Bi * U * B * Ui - U * Ui := by rw [hUi]
      _ = (Bi * U * B - U) * Ui := by noncomm_ring
      _ = (Bi * (U - 1) * B - (U - 1)) * Ui := by
        congr 1
        calc Bi * U * B - U = Bi * U * B - Bi * B - (U - 1) := by rw [hBi]; abel
          _ = Bi * (U - 1) * B - (U - 1) := by noncomm_ring
  rw [e]
  have h1 := conj_sub_mem_radPow_succ hu.2.2 hb
  have := mul_mem_radPow h1 (mem_order.1 hu.2.1)
  rwa [add_zero] at this

variable (hv : IsAdapted A v) (ψ : AddChar F ℂ) (hψ : IsConductor ψ (-1)) {n : ℕ} {α : E}
  (hαA : Algebra.leftMulMatrix v α ∈ radPow F A (-n)) (ξ : Eˣ →* ℂˣ)

include hv in
/-- The trace estimate behind the invariance of $\theta$: for $b \in E^\times U^{m+1}_{\mathfrak{A}} \cap U^1_{\mathfrak{A}}$, $u \in U^m_{\mathfrak{A}}$ and $n \le 2m$, $\mathrm{tr}(\alpha (b^{-1} u b u^{-1} - 1)) \in \mathfrak{p}_F$. -/
theorem trace_inv_mul_mul_mem {m : ℕ} (hmn : n ≤ 2 * m) (hα : α ∈ ordBall E (-n))
    {b u : GL (Fin 2) F} (hb : b ∈ jGroup v hv (m + 1)) (hb1 : b ∈ unitsFilt F A 1)
    (hu : u ∈ unitsFilt F A m) :
    (Algebra.leftMulMatrix v α *
      (((b⁻¹ * u * b * u⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) - 1)).trace ∈
        ordBall F 1 := by
  have hαA' := (hv.leftMulMatrix_mem_radPow_iff (-n) α).2 hα
  set L : Matrix (Fin 2) (Fin 2) F := Algebra.leftMulMatrix v α
  set B : Matrix (Fin 2) (Fin 2) F := (b : Matrix (Fin 2) (Fin 2) F)
  set Bi : Matrix (Fin 2) (Fin 2) F := ((b⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
  set U : Matrix (Fin 2) (Fin 2) F := (u : Matrix (Fin 2) (Fin 2) F)
  set Ui : Matrix (Fin 2) (Fin 2) F := ((u⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
  have hBi : Bi * B = 1 := Units.inv_mul b
  have hBi' : B * Bi = 1 := Units.mul_inv b
  have hUi : U * Ui = 1 := Units.mul_inv u
  set D : Matrix (Fin 2) (Fin 2) F := Bi * (U - 1) * B - (U - 1) with hD
  have e1 : ((b⁻¹ * u * b * u⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) - 1 =
      D + D * (Ui - 1) := by
    simp only [Units.val_mul]
    calc Bi * U * B * Ui - 1 = Bi * U * B * Ui - U * Ui := by rw [hUi]
      _ = (Bi * U * B - U) * Ui := by noncomm_ring
      _ = D * Ui := by
        congr 1
        calc Bi * U * B - U = Bi * U * B - Bi * B - (U - 1) := by rw [hBi]; abel
          _ = D := by rw [hD]; noncomm_ring
      _ = D + D * (Ui - 1) := by noncomm_ring
  have e2 : (L * D).trace = ((B * L * Bi - L) * (U - 1)).trace := by
    have t1 : (L * (Bi * (U - 1) * B)).trace = (B * L * Bi * (U - 1)).trace := by
      rw [show L * (Bi * (U - 1) * B) = (L * Bi * (U - 1)) * B by simp only [mul_assoc],
        Matrix.trace_mul_comm]
      simp only [mul_assoc]
    rw [hD, mul_sub, Matrix.trace_sub, t1, sub_mul, Matrix.trace_sub]
  rw [e1, mul_add, Matrix.trace_add, e2]
  have hbi : b⁻¹ ∈ jGroup v hv (m + 1) := (jGroup v hv (m + 1)).inv_mem hb
  have hδ := hv.conj_sub_mem_of_mem_jGroup hα hbi
  rw [inv_inv] at hδ
  have hU1 : U - 1 ∈ radPow F A m := hu.2.2
  have hUi1 : Ui - 1 ∈ radPow F A m := ((unitsFilt F A m).inv_mem hu).2.2
  have hDm : D ∈ radPow F A (m + 1) := conj_sub_mem_radPow_succ hU1 hb1
  refine add_mem_ordBall ?_ ?_
  · exact trace_mul_mem_ordBall_one (by push_cast; omega) hδ hU1
  · rw [← mul_assoc]
    exact trace_mul_mem_ordBall_one (by omega) (mul_mem_radPow hαA' hDm) hUi1

variable {ψ hψ}

/-- For $m \ge 1$, the commutator $u u' u^{-1} u'^{-1}$ of $u, u' \in U^m_{\mathfrak{A}}$ lies in $U^{m+1}_{\mathfrak{A}}$, and $\mathrm{tr}(\alpha (u u' u^{-1} u'^{-1} - 1)) \equiv \mathrm{tr}(\alpha [u - 1, u' - 1])$ modulo $\mathfrak{p}_F$ when $\alpha \in \mathfrak{P}^{-n}_{\mathfrak{A}}$ and $n \le 2m$. -/
theorem commutator_unitsFilt {m : ℕ} (hm : 1 ≤ m) {u u' : GL (Fin 2) F}
    (hu : u ∈ unitsFilt F A m) (hu' : u' ∈ unitsFilt F A m) :
    u * u' * u⁻¹ * u'⁻¹ ∈ unitsFilt F A (m + 1) ∧
      ∀ {L : Matrix (Fin 2) (Fin 2) F}, L ∈ radPow F A (-n) → n ≤ 2 * m →
        (L * (((u * u' * u⁻¹ * u'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) - 1)).trace -
          (L * (((u : Matrix (Fin 2) (Fin 2) F) - 1) * ((u' : Matrix (Fin 2) (Fin 2) F) - 1) -
            ((u' : Matrix (Fin 2) (Fin 2) F) - 1) * ((u : Matrix (Fin 2) (Fin 2) F) - 1))).trace ∈
          ordBall F 1 := by
  set U : Matrix (Fin 2) (Fin 2) F := (u : Matrix (Fin 2) (Fin 2) F)
  set U' : Matrix (Fin 2) (Fin 2) F := (u' : Matrix (Fin 2) (Fin 2) F)
  set W : Matrix (Fin 2) (Fin 2) F := (((u' * u)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
  have hW : U' * U * W = 1 := by
    rw [show U' * U = ((u' * u : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) from rfl, Units.mul_inv]
  have hW1 : W - 1 ∈ radPow F A m :=
    ((unitsFilt F A m).inv_mem ((unitsFilt F A m).mul_mem hu' hu)).2.2
  set K : Matrix (Fin 2) (Fin 2) F := (U - 1) * (U' - 1) - (U' - 1) * (U - 1) with hK
  have e : ((u * u' * u⁻¹ * u'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) - 1 =
      K + K * (W - 1) := by
    have hc : ((u * u' * u⁻¹ * u'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = U * U' * W := by
      rw [show u * u' * u⁻¹ * u'⁻¹ = u * u' * (u' * u)⁻¹ by group]
      rfl
    rw [hc]
    calc U * U' * W - 1 = U * U' * W - U' * U * W := by rw [hW]
      _ = K + K * (W - 1) := by rw [hK]; noncomm_ring
  have hK2 : K ∈ radPow F A (m + m) := by
    have h1 : U - 1 ∈ radPow F A m := hu.2.2
    have h2 : U' - 1 ∈ radPow F A m := hu'.2.2
    exact sub_mem (mul_mem_radPow h1 h2) (mul_mem_radPow h2 h1)
  refine ⟨?_, fun {L} hL hmn => ?_⟩
  · rw [mem_unitsFilt_iff (by omega), e]
    have := add_mem hK2 (by simpa using mul_mem_radPow hK2 (radPow_anti (by omega) hW1 :
      W - 1 ∈ radPow F A 0))
    exact radPow_anti (by push_cast; omega) this
  · rw [e, mul_add, Matrix.trace_add, add_sub_cancel_left, ← mul_assoc]
    exact trace_mul_mem_ordBall_one (by omega) (mul_mem_radPow hL hK2) hW1

variable (ψ hψ)

/-- The group $J_\alpha = E^\times U^m_{\mathfrak{A}}$ normalizes $H^1$, for $\alpha$ minimal of level $n \le 2m$ and $m \ge 1$. -/
theorem conj_mem_hOne {m : ℕ} (hm : 1 ≤ m) {a b : GL (Fin 2) F} (ha : a ∈ jGroup v hv m)
    (hb : b ∈ hOne hv m) : a * b * a⁻¹ ∈ hOne hv m := by
  obtain ⟨y, u, hu, rfl⟩ := (mem_jGroup_iff_exists_mul hv m a).1 ha
  have hw := inv_mul_mul_mem_unitsFilt_succ hb.2 hu
  have e : embGL v y * u * b * (embGL v y * u)⁻¹ =
      embGL v y * (b * (b⁻¹ * u * b * u⁻¹)) * (embGL v y)⁻¹ := by group
  rw [e]
  refine ⟨?_, ?_⟩
  · exact (jGroup v hv (m + 1)).mul_mem ((jGroup v hv (m + 1)).mul_mem
      (embGL_mem_jGroup hv _ y) ((jGroup v hv (m + 1)).mul_mem hb.1
        (unitsFilt_le_jGroup hv _ hw)))
      ((jGroup v hv (m + 1)).inv_mem (embGL_mem_jGroup hv _ y))
  · exact conj_mem_unitsFilt_of_mem_normalizer (hv.embGL_mem_normalizer y) le_rfl
      ((unitsFilt F A 1).mul_mem hb.2 (unitsFilt_anti (by omega) hw))

/-- The type character $\theta$ of $E^\times U^{m+1}_{\mathfrak{A}}$, for $n = 2m$, is invariant on $H^1$ under conjugation by $J_\alpha = E^\times U^m_{\mathfrak{A}}$ (BH §15.6). -/
theorem typeChar_conj (hξ : IsCompatible ψ n α ξ) (hn : 2 * (n / 2) = n) (hα : α ∈ ordBall E (-n))
    {a b : GL (Fin 2) F} (ha : a ∈ jGroup v hv (n / 2)) (hb : b ∈ jGroup v hv (n / 2 + 1))
    (hb1 : b ∈ unitsFilt F A 1) (h : a * b * a⁻¹ ∈ jGroup v hv (n / 2 + 1)) :
    typeChar hv ψ hψ n α hαA ξ hξ ⟨a * b * a⁻¹, h⟩ = typeChar hv ψ hψ n α hαA ξ hξ ⟨b, hb⟩ := by
  obtain ⟨y, u, hu, rfl⟩ := (mem_jGroup_iff_exists_mul hv _ a).1 ha
  have hw := inv_mul_mul_mem_unitsFilt_succ hb1 hu
  set θ := typeChar hv ψ hψ n α hαA ξ hξ
  set z : jGroup v hv (n / 2 + 1) := ⟨embGL v y, embGL_mem_jGroup hv _ y⟩
  set w : jGroup v hv (n / 2 + 1) := ⟨_, unitsFilt_le_jGroup hv _ hw⟩
  have e : (⟨embGL v y * u * b * (embGL v y * u)⁻¹, h⟩ : jGroup v hv (n / 2 + 1)) =
      z * (⟨b, hb⟩ * w) * z⁻¹ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, z, w]
    group
  have hθw : θ w = 1 := by
    apply Units.ext
    rw [typeChar_apply_unitsFilt hv ψ hψ n α hαA ξ hξ ⟨_, hw⟩, psiAlpha_apply, Units.val_one]
    exact hψ.trivial _ (by
      rw [neg_neg]
      exact trace_inv_mul_mul_mem hv (by omega) hα hb hb1 hu)
  rw [e, map_mul, map_mul, map_mul, hθw, mul_one, mul_comm, ← mul_assoc, map_inv,
    inv_mul_cancel, one_mul]

/-- The commutator pairing on $U^m_{\mathfrak{A}}$, for $n = 2m$ and $m \ge 1$: $\theta([u, u']) = \psi(\mathrm{tr}(\alpha ((u - 1)(u' - 1) - (u' - 1)(u - 1))))$ (BH §15.6). -/
theorem typeChar_commutator (hξ : IsCompatible ψ n α ξ) (hn : 2 * (n / 2) = n) (hm : 1 ≤ n / 2)
    {u u' : GL (Fin 2) F} (hu : u ∈ unitsFilt F A (n / 2)) (hu' : u' ∈ unitsFilt F A (n / 2))
    (h : u * u' * u⁻¹ * u'⁻¹ ∈ jGroup v hv (n / 2 + 1)) :
    (typeChar hv ψ hψ n α hαA ξ hξ ⟨u * u' * u⁻¹ * u'⁻¹, h⟩ : ℂ) =
      ψ (Algebra.leftMulMatrix v α * (((u : Matrix (Fin 2) (Fin 2) F) - 1) *
        ((u' : Matrix (Fin 2) (Fin 2) F) - 1) - ((u' : Matrix (Fin 2) (Fin 2) F) - 1) *
          ((u : Matrix (Fin 2) (Fin 2) F) - 1))).trace := by
  obtain ⟨hc, htr⟩ := commutator_unitsFilt hm hu hu'
  rw [typeChar_apply_unitsFilt hv ψ hψ n α hαA ξ hξ ⟨_, hc⟩, psiAlpha_apply]
  have h1 := htr hαA (by omega)
  rw [← sub_add_cancel ((Algebra.leftMulMatrix v α *
      (((u * u' * u⁻¹ * u'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) - 1)).trace)
      ((Algebra.leftMulMatrix v α * (((u : Matrix (Fin 2) (Fin 2) F) - 1) *
        ((u' : Matrix (Fin 2) (Fin 2) F) - 1) - ((u' : Matrix (Fin 2) (Fin 2) F) - 1) *
          ((u : Matrix (Fin 2) (Fin 2) F) - 1))).trace),
    AddChar.map_add_eq_mul, hψ.trivial _ (by rw [neg_neg]; exact h1), one_mul]

variable [Algebra.IsQuadraticExtension F E]

include hψ in
/-- The radical of the commutator pairing on $U^m_{\mathfrak{A}}$, for $n = 2m$ and $m \ge 1$: if $\psi(\mathrm{tr}(\alpha [u - 1, u' - 1])) = 1$ for each $u \in U^m_{\mathfrak{A}}$, then $u' \in E^\times U^{m+1}_{\mathfrak{A}}$ (BH §15.6). -/
theorem mem_jGroup_succ_of_forall_psi (hα : IsMinimalElt F n α) (hn : 2 * (n / 2) = n)
    (hm : 1 ≤ n / 2) {u' : GL (Fin 2) F} (hu' : u' ∈ unitsFilt F A (n / 2))
    (h : ∀ u ∈ unitsFilt F A (n / 2), ψ (Algebra.leftMulMatrix v α *
      (((u : Matrix (Fin 2) (Fin 2) F) - 1) * ((u' : Matrix (Fin 2) (Fin 2) F) - 1) -
        ((u' : Matrix (Fin 2) (Fin 2) F) - 1) * ((u : Matrix (Fin 2) (Fin 2) F) - 1))).trace = 1) :
    u' ∈ jGroup v hv (n / 2 + 1) := by
  set L : Matrix (Fin 2) (Fin 2) F := Algebra.leftMulMatrix v α
  set U' : Matrix (Fin 2) (Fin 2) F := (u' : Matrix (Fin 2) (Fin 2) F)
  set Y : Matrix (Fin 2) (Fin 2) F := (U' - 1) * L - L * (U' - 1) with hY
  have hYm : Y ∈ radPow F A (1 - (n / 2 : ℕ)) := by
    refine mem_radPow_of_forall_psi_trace hψ fun X hX => ?_
    obtain ⟨x, hx, hxX⟩ := exists_unitsFilt_eq_one_add hm hX
    have := h x hx
    rw [hxX, add_sub_cancel_left] at this
    rw [← this]
    congr 1
    have t : ((U' - 1) * L * X).trace = (L * X * (U' - 1)).trace := by
      rw [mul_assoc, Matrix.trace_mul_comm]
    rw [hY, sub_mul, Matrix.trace_sub, t, mul_sub L (X * (U' - 1)) ((U' - 1) * X),
      Matrix.trace_sub]
    simp only [mul_assoc]
  have hδ : conjSub v α u' ∈ radPow F A (((n / 2 + 1 : ℕ) : ℤ) - n) := by
    have e : conjSub v α u' = -(((u'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * Y) := by
      have hUi : ((u'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * U' = 1 := Units.inv_mul u'
      rw [conjSub, hY]
      calc ((u'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * L * U' - L =
          ((u'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * L * U' -
            ((u'⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * U' * L := by rw [hUi, one_mul]
        _ = _ := by noncomm_ring
    rw [e]
    refine neg_mem ?_
    have := mul_mem_radPow (mem_order.1 hu'.2.1) hYm
    rw [zero_add] at this
    convert this using 2
    push_cast
    omega
  exact hv.mem_jGroup_of_conj_sub_mem hα (by omega)
    (unitsFilt_le_normalizer A (unitsFilt_anti (Nat.zero_le _) hu')) hδ

end TypeChar

end Langlands.LocalGL2
