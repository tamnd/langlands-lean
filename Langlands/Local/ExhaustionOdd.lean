/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.StrataSplit
import Langlands.Local.TypeNormalizerProps
import Langlands.Local.LevelZeroTypes
import Langlands.Local.GL2TameTypes

/-!
# Exhaustion at odd level

This file proves the exhaustion step of BH §15 for strata of odd level. Let $\alpha \in L$ be a minimal element of odd level $n$ in a quadratic extension $L/K$, with $\alpha \in \mathfrak{P}^{-n}_{\mathfrak{A}}$ for a basis of $L$ adapted to $\mathfrak{A}$. If an irreducible admissible representation $\pi$ of $GL_2(K)$ contains the character $\psi_\alpha$ of $U^{[n/2]+1}_{\mathfrak{A}}$, then $\pi$ is the representation of a cuspidal type datum.

## Main definitions

* `Langlands.charLineRep`: the representation of $J$ on the line $\mathbb{C}$ given by a character.

## Main results

* `Langlands.LocalGL2.IsCompatible.isMinimal`: a character compatible with a minimal element of level $n$ is a minimal character of level $n$.
* `Langlands.cInd_iso_of_eigenvector`: Frobenius reciprocity for the induction of a character.
* `Langlands.LocalGL2.exists_cuspType_eigenvector`: the type of a representation that contains $\psi_\alpha$.
* `Langlands.LocalGL2.exists_tameDatum_iso_of_odd`: exhaustion at odd level.

## Proof notes

Minimality uses one witness. Let $\sigma$ be the Galois conjugation, $\delta = \alpha - \sigma(\alpha)$ and $\psi(c) \ne 1$ with $c \in \mathcal{O}_K$. Put $t = (c/2) \delta^{-1}$, $w = 1 + t$ and $y = w / \sigma(w)$. Then $y \in U^n_L$ has norm $1$, and $y - 1 = t - \sigma(t)$ modulo $\mathfrak{p}^{n+1}_L$. So $\xi(y) = \psi(\mathrm{tr}(\delta t)) = \psi(c) \ne 1$. Hence $\xi$ does not factor through the norm on $U^n_L$.

For the type, the $\psi_\alpha$-eigenspace of $U^{[n/2]+1}_{\mathfrak{A}}$ is fixed by $U^{n+1}_{\mathfrak{A}}$, so it has finite dimension. It is stable under $L^\times$, because $L^\times$ normalizes $U^{[n/2]+1}_{\mathfrak{A}}$ and fixes $\psi_\alpha$. A common eigenvector of $L^\times$ is then an eigenvector of $J_\alpha = L^\times U^{[(n+1)/2]}_{\mathfrak{A}}$, and its eigenvalues give the type. Frobenius reciprocity finishes the proof.

## Still open

* Nothing in this file.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, §15 and §18.
-/

namespace Langlands

section CharFrobenius

universe w

open SmoothRep

variable {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {J : Subgroup G}

/-- The representation of $J$ on the line $\mathbb{C}$ given by a character $\Lambda$. The line is lifted to the universe of $G$, so that `Langlands.SmoothRep.cIndRep` applies. -/
noncomputable def charLineRep (Λ : J →* ℂˣ) : Representation ℂ J (ULift.{w} ℂ) where
  toFun j := (Λ j : ℂ) • LinearMap.id
  map_one' := by
    rw [map_one, Units.val_one, one_smul]
    rfl
  map_mul' a b := LinearMap.ext fun x => by
    change ((Λ (a * b) : ℂˣ) : ℂ) • x = (Λ a : ℂ) • (Λ b : ℂ) • x
    rw [map_mul, Units.val_mul, mul_smul]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The action of `charLineRep` is multiplication by $\Lambda(j)$. -/
@[simp]
theorem charLineRep_apply (Λ : J →* ℂˣ) (j : J) (x : ULift.{w} ℂ) :
    charLineRep Λ j x = (Λ j : ℂ) • x :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The kernel of `charLineRep` is the kernel of $\Lambda$. -/
theorem ker_charLineRep (Λ : J →* ℂˣ) : (charLineRep Λ).ker = Λ.ker := by
  ext j
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
  constructor
  · intro h
    have e := congrArg ULift.down (LinearMap.congr_fun h (ULift.up 1))
    rw [charLineRep_apply, ULift.smul_down, smul_eq_mul, mul_one] at e
    exact Units.ext e
  · intro h
    refine LinearMap.ext fun x => ?_
    rw [charLineRep_apply, h, Units.val_one, one_smul]
    rfl

omit [IsTopologicalGroup G] in
/-- A function of $c\text{-}\mathrm{Ind}_J^G \Lambda$, lifted to the line `ULift ℂ`, lies in the induced representation of `charLineRep`. -/
theorem up_mem_cIndRepSpace {Λ : J →* ℂˣ} {f : G → ℂ} (hf : f ∈ cIndSpace J Λ) :
    (fun x => ULift.up.{w} (f x)) ∈ cIndRepSpace J (charLineRep Λ) := by
  obtain ⟨h1, ⟨U, hU, hfU⟩, S, hS⟩ := hf
  refine ⟨fun j g => ULift.ext ?_, ⟨U, hU, fun g u hu => ?_⟩, S, fun g hg => hS g ?_⟩
  · rw [charLineRep_apply, ULift.smul_down, smul_eq_mul]
    exact h1 j g
  · change ULift.up (f (g * u)) = ULift.up (f g)
    rw [hfU g u hu]
  · intro h
    apply hg
    change ULift.up (f g) = 0
    rw [h]
    rfl

omit [IsTopologicalGroup G] in
/-- A function of the induced representation of `charLineRep`, pushed down to $\mathbb{C}$, lies in $c\text{-}\mathrm{Ind}_J^G \Lambda$. -/
theorem down_mem_cIndSpace {Λ : J →* ℂˣ} {f : G → ULift.{w} ℂ}
    (hf : f ∈ cIndRepSpace J (charLineRep Λ)) : (fun x => (f x).down) ∈ cIndSpace J Λ := by
  obtain ⟨h1, ⟨U, hU, hfU⟩, S, hS⟩ := hf
  refine ⟨fun j g => ?_, ⟨U, hU, fun g u hu => ?_⟩, S, fun g hg => hS g ?_⟩
  · change (f (j * g)).down = Λ j * (f g).down
    rw [h1 j g, charLineRep_apply, ULift.smul_down, smul_eq_mul]
  · change (f (g * u)).down = (f g).down
    rw [hfU g u hu]
  · intro h
    apply hg
    change (f g).down = 0
    rw [h]
    rfl

/-- The linear isomorphism between $c\text{-}\mathrm{Ind}_J^G \Lambda$ and the induced representation of `charLineRep`. -/
noncomputable def cIndEquivCIndRep (Λ : J →* ℂˣ) :
    (cInd J Λ).V ≃ₗ[ℂ] (cIndRep J (charLineRep Λ)).V where
  toFun f := ⟨fun x => ULift.up (cInd.toFun f x), up_mem_cIndRepSpace f.2⟩
  invFun f := ⟨fun x => (cIndRep.toFun f x).down, down_mem_cIndSpace f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The representation $c\text{-}\mathrm{Ind}_J^G \Lambda$ of a character is isomorphic to the induced representation of `charLineRep`. -/
theorem cInd_iso_cIndRep (Λ : J →* ℂˣ) : (cInd J Λ).Iso (cIndRep J (charLineRep Λ)) :=
  ⟨cIndEquivCIndRep Λ, fun _ _ => rfl⟩

/-- **Frobenius reciprocity for characters.** Let $J$ be an open subgroup and $\Lambda$ a character of $J$ with open kernel such that $c\text{-}\mathrm{Ind}_J^G \Lambda$ is irreducible. If an irreducible smooth representation $\pi$ has a nonzero vector $v$ with $\pi(j) v = \Lambda(j) v$ for $j \in J$, then $\pi \cong c\text{-}\mathrm{Ind}_J^G \Lambda$. -/
theorem cInd_iso_of_eigenvector {Λ : J →* ℂˣ} (hJ : IsOpen (J : Set G))
    (hΛ : IsOpen (Λ.ker : Set J)) (hind : (cInd J Λ).IsIrreducible) {π : SmoothRep G}
    (hπ : π.IsIrreducible) {v : π.V} (hv : v ≠ 0) (hvJ : ∀ j : J, π.ρ j v = (Λ j : ℂ) • v) :
    (cInd J Λ).Iso π := by
  have hiso := cInd_iso_cIndRep Λ
  set T : ULift.{w} ℂ →ₗ[ℂ] π.V :=
    (LinearMap.toSpanSingleton ℂ π.V v).comp ULift.moduleEquiv.toLinearMap with hT
  have hTx : ∀ x, T x = x.down • v := fun _ => rfl
  refine hiso.trans (cIndRep_iso_of_hom hJ (by rwa [ker_charLineRep]) (hind.of_iso hiso) hπ T
    (fun h => hv ?_) fun j x => ?_)
  · have e := LinearMap.congr_fun h (ULift.up 1)
    rwa [hTx, LinearMap.zero_apply, one_smul] at e
  · rw [hTx, hTx, map_smul, hvJ, smul_smul, charLineRep_apply, ULift.smul_down, smul_eq_mul,
      mul_comm]

end CharFrobenius

end Langlands

namespace Langlands.LocalGL2

open LocalGL1 ValuativeRel ChainOrder SmoothRep

universe u v

section Minimal

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
variable {ψ : AddChar F ℂ} {n : ℕ} {α : E} {ξ : Eˣ →* ℂˣ}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Valuation.HasExtension (valuation F) (valuation E)] in
/-- The trace does not change under the Galois conjugation: $\mathrm{tr}_{E/F}(\sigma(z)) = \mathrm{tr}_{E/F}(z)$. -/
theorem trace_galConj (z : E) : Algebra.trace F E (galConj F E z) = Algebra.trace F E z := by
  apply (algebraMap F E).injective
  rw [algebraMap_trace_eq_add, algebraMap_trace_eq_add, galConj_galConj, add_comm]

/-- If $\alpha \in \mathfrak{p}^{-k}_E$ and $z \in \mathfrak{p}^{k+1}_E$, then $\psi(\mathrm{tr}_{E/F}(\alpha z)) = 1$ for $\psi$ of level one. -/
theorem psi_trace_mul_eq_one (hψ : IsConductor ψ (-1)) {k : ℤ} (hα : α ∈ ordBall E (-k)) {z : E}
    (hz : z ∈ ordBall E (k + 1)) : ψ (Algebra.trace F E (α * z)) = 1 := by
  apply hψ.trivial
  rw [neg_neg]
  apply trace_mem_ordBall_one
  have := mul_mem_ordBall_add hα hz
  rwa [show -k + (k + 1) = (1 : ℤ) by ring] at this

/-- A compatible character is trivial on $U^{n+1}_E$. -/
theorem IsCompatible.eq_one_of_mem (hψ : IsConductor ψ (-1)) (hα : α ∈ ordBall E (-n))
    (hξ : IsCompatible ψ n α ξ) {y : Eˣ} (hy : y ∈ unitFilt E (n + 1)) : ξ y = 1 := by
  have hy' : y ∈ unitFilt E (n / 2 + 1) := unitFilt_anti (by omega) hy
  apply Units.ext
  rw [hξ y hy', Units.val_one]
  have h := (mem_unitFilt.1 hy).2
  push_cast at h
  exact psi_trace_mul_eq_one hψ hα h

/-- A compatible character is smooth. -/
theorem IsCompatible.isSmoothChar (hψ : IsConductor ψ (-1)) (hα : α ∈ ordBall E (-n))
    (hξ : IsCompatible ψ n α ξ) : IsSmoothChar E ξ :=
  Subgroup.isOpen_mono (fun _ hy => hξ.eq_one_of_mem hψ hα hy) (isOpen_unitFilt (n + 1))

/-- **The witness of minimality.** Let $E/F$ be tamely ramified, let $\psi$ have level one, and let $\alpha \in E$ be minimal of level $n \ge 1$. If $\xi$ is compatible with $\alpha$, then there is $y \in U^n_E$ of norm $1$ with $\xi(y) \ne 1$. The element is $y = w / \sigma(w)$ with $w = 1 + t$ and $t = (c/\tau) \beta (\alpha - \sigma(\alpha))^{-1}$. Here $\psi(c) \ne 1$, and $\beta \in \mathcal{O}_E$ has a trace $\tau$ that is a unit (`exists_ord_trace_eq_zero`). If $2 \ne 0$ in $k_F$, one can take $\beta = 1$ and $\tau = 2$. -/
theorem IsCompatible.exists_norm_eq_one (htame : IsTameQuadratic F E) (hψ : IsConductor ψ (-1))
    (hn : 1 ≤ n) (hα : IsMinimalElt F n α) (hξ : IsCompatible ψ n α ξ) :
    ∃ y ∈ unitFilt E n, normUnits F E y = 1 ∧ ξ y ≠ 1 := by
  set σ := galConj F E with hσ
  obtain ⟨c, hc, hψc⟩ := hψ.nontrivial
  have hc0 : c ≠ 0 := fun h => hψc (by rw [h, AddChar.map_zero_eq_one])
  have hc' : 0 ≤ ord F c := (mem_ordBall_of_ne_zero hc0).1 (by simpa using hc)
  set δ : E := α - σ α with hδ
  have hαm : α ∈ ordBall E (-n) := hα.1
  have hσα : σ α ∈ ordBall E (-n) := (map_mem_ordBall_iff σ α _).2 hαm
  have hδm : δ ∈ ordBall E (-n) := by
    rw [hδ, sub_eq_add_neg]
    exact add_mem_ordBall hαm (neg_mem_ordBall hσα)
  have hδn : δ ∉ ordBall E (1 - n) := hα.sub_galConj_not_mem htame
  have hδ0 : δ ≠ 0 := fun h0 => hδn (h0 ▸ zero_mem_ordBall _)
  have hδo : ord E δ = -n := by
    have h1 := (mem_ordBall_of_ne_zero hδ0).1 hδm
    have h2' : ¬ 1 - (n : ℤ) ≤ ord E δ := fun h => hδn (mem_ordBall_of_le hδ0 h)
    omega
  obtain ⟨β, hβ, hτ0, hτo⟩ := exists_ord_trace_eq_zero htame
  set τ := Algebra.trace F E β with hτ
  have hβ0 : β ≠ 0 := fun h => hτ0 (by rw [hτ, h, map_zero])
  have hβo : 0 ≤ ord E β := (mem_ordBall_of_ne_zero hβ0).1 hβ
  have hcτ : c / τ ≠ 0 := div_ne_zero hc0 hτ0
  have hcβ : algebraMap F E (c / τ) * β ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hcτ) hβ0
  set t : E := algebraMap F E (c / τ) * β * δ⁻¹ with ht
  have htm : t ∈ ordBall E n := by
    apply mem_ordBall_of_le (mul_ne_zero hcβ (inv_ne_zero hδ0))
    rw [ord_mul hcβ (inv_ne_zero hδ0), ord_mul ((map_ne_zero _).2 hcτ) hβ0, ord_inv hδ0,
      ord_algebraMap_eq, div_eq_mul_inv, ord_mul hc0 (inv_ne_zero hτ0), ord_inv hτ0, hτo, hδo]
    have h4 := ramIdx_pos (F := F) (E := E)
    nlinarith
  have hσt : σ t ∈ ordBall E n := (map_mem_ordBall_iff σ t _).2 htm
  obtain ⟨w, hw, hwv⟩ := exists_unitFilt_one_add hn htm
  set w' : Eˣ := galConjUnits F E w with hw'
  have hw'v : (w' : E) = 1 + σ t := by
    rw [hw', val_unitsMap, hwv, map_add, map_one]
  have hw'm : w' ∈ unitFilt E n := (unitsMap_mem_unitFilt_iff σ w n).2 hw
  refine ⟨w / w', (unitFilt E n).div_mem hw hw'm, ?_, ?_⟩
  · rw [map_div, hw', ← MonoidHom.comp_apply, normUnits_comp_galConjUnits, div_self']
  have hy : w / w' ∈ unitFilt E (n / 2 + 1) :=
    unitFilt_anti (by omega) ((unitFilt E n).div_mem hw hw'm)
  intro h1
  apply hψc
  have h1' := congrArg (fun z : ℂˣ => (z : ℂ)) h1
  simp only [Units.val_one] at h1'
  rw [hξ _ hy] at h1'
  have hw'0 : (w' : E) ≠ 0 := w'.ne_zero
  have hinv : (w' : E)⁻¹ ∈ ordBall E 0 := by
    apply mem_ordBall_of_le (inv_ne_zero hw'0)
    rw [ord_inv hw'0, (mem_unitFilt.1 hw'm).1, neg_zero]
  set r : E := -((t - σ t) * σ t * (w' : E)⁻¹) with hr
  have hrm : r ∈ ordBall E ((n : ℤ) + 1) := by
    have hd : t - σ t ∈ ordBall E n := by
      rw [sub_eq_add_neg]
      exact add_mem_ordBall htm (neg_mem_ordBall hσt)
    have := mul_mem_ordBall_add (mul_mem_ordBall_add hd hσt) hinv
    exact neg_mem_ordBall (ordBall_anti (by omega) this)
  have hyv : ((w / w' : Eˣ) : E) - 1 = (t - σ t) + r := by
    rw [Units.val_div_eq_div_val, hwv, hr, hw'v]
    rw [hw'v] at hw'0
    field_simp
    ring
  have htr : Algebra.trace F E (α * (σ t)) = Algebra.trace F E (σ α * t) := by
    rw [← trace_galConj (F := F) (σ α * t), map_mul (galConj F E) (σ α) t, hσ, galConj_galConj]
  have hδt : δ * t = algebraMap F E (c / τ) * β := by
    rw [ht, mul_comm, mul_assoc, inv_mul_cancel₀ hδ0, mul_one]
  have key : Algebra.trace F E (α * (((w / w' : Eˣ) : E) - 1)) =
      c + Algebra.trace F E (α * r) := by
    rw [hyv, mul_add, map_add, mul_sub, map_sub, htr, ← map_sub, ← sub_mul, ← hδ, hδt,
      ← Algebra.smul_def, map_smul, smul_eq_mul, ← hτ, div_mul_cancel₀ c hτ0]
  rw [key, AddChar.map_add_eq_mul, psi_trace_mul_eq_one hψ hαm hrm, mul_one] at h1'
  exact h1'

/-- **Compatible characters of minimal elements are minimal** (BH §18 and §15). Let $E/F$ be tamely ramified, let $\psi$ have level one, and let $\alpha \in E$ be minimal of level $n \ge 1$. If $\xi$ is compatible with $\alpha$, then $\xi$ is a minimal character of level $n$. -/
theorem IsCompatible.isMinimal (htame : IsTameQuadratic F E) (hψ : IsConductor ψ (-1)) (hn : 1 ≤ n)
    (hα : IsMinimalElt F n α) (hξ : IsCompatible ψ n α ξ) : IsMinimal F E ξ ∧ level ξ = n := by
  obtain ⟨y, hy, hN, hξy⟩ := hξ.exists_norm_eq_one htame hψ hn hα
  have hlev : IsLevel ξ n :=
    ⟨fun z hz => hξ.eq_one_of_mem hψ hα.1 hz, fun hle => hξy (hle hy)⟩
  have hl : level ξ = n := hlev.level_eq
  have hno : ∀ k ≤ n, ¬ ∃ φ : Fˣ →* ℂˣ, ∀ u ∈ unitFilt E k, ξ u = φ (normUnits F E u) := by
    rintro k hk ⟨φ, hφ⟩
    apply hξy
    rw [hφ y (unitFilt_anti hk hy), hN, map_one]
  refine ⟨⟨⟨hξ.isSmoothChar hψ hα.1, ?_, fun h => absurd h (hno 1 hn)⟩, ?_⟩, hl⟩
  · rintro ⟨φ, hφ⟩
    exact hno n le_rfl ⟨φ, fun u _ => by rw [hφ, MonoidHom.comp_apply]⟩
  · rw [hl]
    exact hno n le_rfl

end Minimal

section TypeOfRep

open Matrix

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]
  [Algebra.IsQuadraticExtension F E]
variable {A : ChainOrder} {v : Module.Basis (Fin 2) F E} (hv : IsAdapted A v)
variable (ψ : AddChar F ℂ) (hψ : IsConductor ψ (-1)) {n : ℕ} {α : E}

omit [Algebra.IsQuadraticExtension F E] in
include hv in
/-- The $\psi_\alpha$-eigenspace of $U^{[n/2]+1}_{\mathfrak{A}}$ is stable under $E^\times$. -/
theorem embGL_mem_eigenSub_psiAlpha (π : SmoothRep (GL (Fin 2) F)) (y : Eˣ) {w : π.V}
    (hw : w ∈ eigenSub π (unitsFilt F A (n / 2 + 1))
      (psiAlphaFun F ψ (Algebra.leftMulMatrix v α))) :
    π.ρ (embGL v y) w ∈ eigenSub π (unitsFilt F A (n / 2 + 1))
      (psiAlphaFun F ψ (Algebra.leftMulMatrix v α)) := by
  intro g hg
  set b := embGL v y
  have hc : b⁻¹ * g * b ∈ unitsFilt F A (n / 2 + 1) := hv.inv_conj_mem_unitsFilt y hg
  have e : g * b = b * (b⁻¹ * g * b) := by group
  rw [← mul_apply_eq_comp, ← map_mul, e, map_mul, mul_apply_eq_comp, hw _ hc, map_smul,
    psiAlphaFun_conj ψ _ b g (leftMulMatrix_mul_embGL α y)]

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Valuation.HasExtension (valuation F) (valuation E)] [Algebra.IsQuadraticExtension F E] in
include hψ in
/-- The $\psi_\alpha$-eigenspace of $U^{[n/2]+1}_{\mathfrak{A}}$ consists of vectors fixed by $U^{n+1}_{\mathfrak{A}}$. -/
theorem eigenSub_psiAlpha_le_fixedVectors (hα : Algebra.leftMulMatrix v α ∈ radPow F A (-(n : ℤ)))
    (π : SmoothRep (GL (Fin 2) F)) :
    eigenSub π (unitsFilt F A (n / 2 + 1)) (psiAlphaFun F ψ (Algebra.leftMulMatrix v α)) ≤
      fixedVectors π.ρ (unitsFilt F A (n + 1)) := by
  intro w hw g hg
  have hg' : g ∈ unitsFilt F A (n / 2 + 1) := unitsFilt_anti (by omega) hg
  rw [hw g hg']
  have h1 := psiAlpha_eq_one ψ hψ A n _ hα ⟨g, hg'⟩ hg
  rw [psiAlpha_apply] at h1
  change ψ _ • w = w
  rw [h1, one_smul]

omit [Algebra.IsQuadraticExtension F E] in
/-- **The type inside a representation** (BH §15). Let $n$ be odd and let $\pi$ be an admissible representation of $GL_2(F)$ with a nonzero vector on which $U^{[n/2]+1}_{\mathfrak{A}}$ acts by $\psi_\alpha$. Then there are a character $\xi$ of $E^\times$, a member $\Lambda$ of `cuspTypes` for $(\alpha, \xi)$ and a nonzero vector on which $J_\alpha$ acts by $\Lambda$. -/
theorem exists_cuspType_eigenvector (hα : Algebra.leftMulMatrix v α ∈ radPow F A (-(n : ℤ)))
    (hodd : Odd n) {π : SmoothRep (GL (Fin 2) F)}
    (hadm : π.IsAdmissible) {w₀ : π.V} (hw₀ : w₀ ≠ 0)
    (hw₀U : ∀ g ∈ unitsFilt F A (n / 2 + 1),
      π.ρ g w₀ = psiAlphaFun F ψ (Algebra.leftMulMatrix v α) g • w₀) :
    ∃ (ξ : Eˣ →* ℂˣ) (Λ : jGroup v hv ((n + 1) / 2) →* ℂˣ) (w : π.V), w ≠ 0 ∧
      Λ ∈ cuspTypes hv ψ hψ n α hα ξ ∧ ∀ j : jGroup v hv ((n + 1) / 2), π.ρ j w = (Λ j : ℂ) • w := by
  have hm : (n + 1) / 2 = n / 2 + 1 := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  set S := eigenSub π (unitsFilt F A (n / 2 + 1)) (psiAlphaFun F ψ (Algebra.leftMulMatrix v α))
    with hS
  have : FiniteDimensional ℂ S :=
    have := hadm _ (isOpen_unitsFilt A (n + 1))
    Submodule.finiteDimensional_of_le (eigenSub_psiAlpha_le_fixedVectors ψ hψ hα π)
  have hS0 : S ≠ ⊥ := fun h => hw₀ ((Submodule.mem_bot ℂ).1 (h ▸ hw₀U))
  obtain ⟨w, hwS, hw, hwE⟩ := exists_common_eigenvector (fun y : Eˣ => π.ρ (embGL v y)) S
    inferInstance hS0 (fun y w hw => embGL_mem_eigenSub_psiAlpha hv ψ π y hw)
    (fun y z w _ => by
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
        mul_comm])
  have hJ : ∀ j : jGroup v hv ((n + 1) / 2), (j : GL (Fin 2) F) ∈ vecLineStab π hw := by
    rintro ⟨j, hj⟩
    obtain ⟨y, u, hu, rfl⟩ := (mem_jGroup_iff_exists_mul hv _ j).1 hj
    rw [hm] at hu
    exact (vecLineStab π hw).mul_mem (hwE y) ⟨_, hwS u hu⟩
  let Λ : jGroup v hv ((n + 1) / 2) →* ℂˣ :=
    MonoidHom.mk' (fun j => Units.mk0 (eig π w j) (eig_ne_zero π hw (hJ j))) fun a b =>
      Units.ext (eig_mul π hw (hJ a) (hJ b))
  have hΛ : ∀ j, (Λ j : ℂ) = eig π w j := fun _ => rfl
  let ξ : Eˣ →* ℂˣ :=
    MonoidHom.mk' (fun y => Λ ⟨embGL v y, embGL_mem_jGroup hv _ y⟩) fun a b => by
      rw [← map_mul]
      congr 1
      exact Subtype.ext (map_mul _ _ _)
  refine ⟨ξ, Λ, w, hw, ⟨fun g => ?_, fun y => rfl⟩, fun j => ?_⟩
  · rw [hΛ, psiAlpha_apply]
    exact eig_eq π hw (hwS g g.2)
  · rw [hΛ]
    exact eig_spec π hw (hJ j)

end TypeOfRep

section Datum

open Matrix Langlands.WeilGroup Langlands.WeilGroup.FiniteExt

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]

/-- A cuspidal type for a minimal character of odd level gives a datum. If $\pi$ is irreducible with a nonzero vector on which $J_\alpha$ acts by $\Lambda_0$, then $\pi$ is isomorphic to the representation of the datum. -/
theorem exists_tameDatum_iso_of_eigenvector {A : ChainOrder} {v : Module.Basis (Fin 2) K L}
    (hv : IsAdapted A v) (ψ : AddChar K ℂ) (hψ : IsConductor ψ (-1)) {n : ℕ} {α : L}
    {ξ₀ : Lˣ →* ℂˣ} (hlev : level ξ₀ = n) (hodd : Odd n)
    (hα : Algebra.leftMulMatrix v α ∈ radPow K A (-(n : ℤ))) (hmin : IsMinimal K L ξ₀)
    (hαm : IsMinimalElt K n α) {Λ₀ : jGroup v hv ((n + 1) / 2) →* ℂˣ}
    (hmem : Λ₀ ∈ cuspTypes hv ψ hψ n α hα ξ₀) {π : SmoothRep (GL (Fin 2) K)}
    (hπ : π.IsIrreducible) {w : π.V} (hw : w ≠ 0)
    (hwJ : ∀ j : jGroup v hv ((n + 1) / 2), π.ρ j w = (Λ₀ j : ℂ) • w) :
    ∃ D : TameDatum K L ξ₀, D.rep.Iso π := by
  subst hlev
  let D : TameDatum K L ξ₀ :=
    { ψ := ψ, hψ := hψ, A := A, v := v, hv := hv, ξ₀ := ξ₀, α := α, hα := hα, Λ₀ := Λ₀,
      χ := 1, Λ := Λ₀, minimal := hmin, odd := hodd, minElt := hαm, mem := hmem,
      smooth := isSmoothChar_one', eq := (twistChar_one ξ₀).symm,
      mul := fun x => by simp [detChar] }
  exact ⟨D, cInd_iso_of_eigenvector (isOpen_jGroup hv _) D.isOpen_ker D.isIrreducible hπ hw hwJ⟩

/-- **Exhaustion at odd level** (BH §15). Let $2 \ne 0$ in $k_K$, let $\alpha \in L$ be minimal of odd level $n$ with $\alpha \in \mathfrak{P}^{-n}_{\mathfrak{A}}$ for a basis adapted to $\mathfrak{A}$, and let $\pi$ be an irreducible admissible representation of $GL_2(K)$ with a nonzero vector on which $U^{[n/2]+1}_{\mathfrak{A}}$ acts by $\psi_\alpha$. Then $\pi$ is the representation of a cuspidal type datum. -/
theorem exists_tameDatum_iso_of_odd (h2 : (2 : 𝓀[K]) ≠ 0) {A : ChainOrder}
    {v : Module.Basis (Fin 2) K L} (hv : IsAdapted A v) (ψ : AddChar K ℂ) (hψ : IsConductor ψ (-1))
    {n : ℕ} (hodd : Odd n) {α : L} (hα : Algebra.leftMulMatrix v α ∈ radPow K A (-(n : ℤ)))
    (hαm : IsMinimalElt K n α) {π : SmoothRep (GL (Fin 2) K)} (hπ : π.IsIrreducible)
    (hadm : π.IsAdmissible) {w₀ : π.V} (hw₀ : w₀ ≠ 0)
    (hw₀U : ∀ g ∈ unitsFilt K A (n / 2 + 1),
      π.ρ g w₀ = psiAlphaFun K ψ (Algebra.leftMulMatrix v α) g • w₀) :
    ∃ (ξ : Lˣ →* ℂˣ) (D : TameDatum K L ξ), D.rep.Iso π := by
  have : Algebra.IsSeparable K L := isSeparable_of_two_ne_zero K L (two_ne_zero_of_residue h2)
  obtain ⟨ξ, Λ, w, hw, hmem, hwJ⟩ := exists_cuspType_eigenvector hv ψ hψ hα hodd hadm hw₀ hw₀U
  have hn : 1 ≤ n := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  obtain ⟨hmin, hlev⟩ := (isCompatible_of_mem_cuspTypes hv ψ hψ n α hα ξ hmem).isMinimal (Or.inl h2) hψ hn hαm
  exact ⟨ξ, exists_tameDatum_iso_of_eigenvector hv ψ hψ hlev hodd hα hmin hαm hmem hπ hw hwJ⟩

end Datum

end Langlands.LocalGL2
