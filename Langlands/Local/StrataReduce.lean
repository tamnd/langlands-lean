/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.StrataContained
import Langlands.Local.CIndRepTwist
import Langlands.Local.IntertwiningNormalizer
import Langlands.Local.StratumCompare
import Langlands.Local.SupercuspidalLFactor

/-!
# Twists and conjugates of strata

Let $\psi$ be a character of $F$ of level one. This file collects the moves used to bring a stratum contained in a smooth representation $\pi$ of $GL_2(F)$ to a normal form (BH §12 and §13). A twist of $\pi$ by $\chi \circ \det$ moves $\alpha$ by a scalar. Conjugation by an element that normalizes $U^n_{\mathfrak{A}}$ moves $\alpha$ to a conjugate.

## Main definitions

* `Langlands.LocalGL2.ContainsOn`: some nonzero vector $v$ satisfies $\pi(g) v = f(g) v$ for each $g \in U$.
* `Langlands.LocalGL2.levelGroup`: the group $U^{k/2+1}_{\mathfrak{M}}$ for $k$ even and $U^{k+1}_{\mathfrak{J}}$ for $k$ odd.
* `Langlands.LocalGL2.HasLevelTwist`: some twist of $\pi$ has a nonzero vector fixed by `levelGroup F k`.

## Main results

* `Langlands.LocalGL2.exists_isSmoothChar_eq_psi`: for $n \ge 1$ and $a \in \mathfrak{p}^{-n}_F$, a smooth character $\chi$ of $F^\times$ with $\chi(u) = \psi(a(u - 1))$ on $U^n_F$.
* `Langlands.LocalGL2.ContainsOn.twist_scalar`: twisting by such a $\chi$ moves $\psi_\alpha$ to $\psi_{\alpha + a}$ on $U^n_{\mathfrak{M}}$.
* `Langlands.LocalGL2.ContainsOn.conj`: the conjugate of a contained character is contained.
* `Langlands.LocalGL2.exists_unitsFilt_maximal_le`: each open subgroup of $GL_2(F)$ contains some $U^N_{\mathfrak{M}}$.
* `Langlands.LocalGL2.exists_conj_lower_mem`: a stratum whose characteristic polynomial has a root modulo $\mathfrak{p}$ is conjugate under $GL_2(\mathcal{O}_F)$ to one that is almost upper triangular.
* `Langlands.LocalGL2.exists_reduced_stratum`: a twist of $\pi$ has level zero, or contains a split stratum, or contains a simple stratum of one of two shapes.

## Proof notes

For $g = 1 + X$ we have $\det g = 1 + \mathrm{tr} X + \det X$. If $X \in \varpi^n M_2(\mathcal{O}_F)$ and $a \in \mathfrak{p}^{-n}_F$, then $a \det X \in \mathfrak{p}_F$, so $\chi(\det g) = \psi(a \, \mathrm{tr} X)$.

For the reduction we take the least $k$ such that some twist of $\pi$ has a vector fixed by `levelGroup F k`. If $k = 2n$ with $n \ge 1$, then the twist contains a stratum $(\mathfrak{M}, n, \alpha)$. When the characteristic polynomial of $\alpha$ has a root $r$ modulo $\mathfrak{p}^{1-2n}_F$, the vector $(r - \alpha_{00}, \alpha_{01})$, scaled by $\alpha_{01}^{-1}$, lifts an eigenvector of $\alpha$ modulo $\mathfrak{p}$, and a conjugate of $\alpha$ by a unipotent element of $GL_2(\mathcal{O}_F)$ is in $\mathfrak{P}^{-2n}_{\mathfrak{J}}$. If its diagonal entries agree modulo $\mathfrak{p}^{1-n}_F$, the twist by a character that is $\psi(-\alpha_{11}(u - 1))$ on $U^n_F$ moves it to $\mathfrak{P}^{1-2n}_{\mathfrak{J}}$, so that twist fixes a vector of $U^{2n}_{\mathfrak{J}}$, against the choice of $k$. If $k = 2m + 1$, then the twist contains a stratum $(\mathfrak{J}, 2m+1, \alpha)$. When $v(\alpha_{01}) \ge -m$ or $v(\alpha_{10}) \ge 1 - m$, the matrix $\alpha$ or its conjugate by $\Pi_{\mathfrak{J}}$ lies in $\mathfrak{P}^{-m}_{\mathfrak{M}}$, and the twist fixes a vector of $U^{m+1}_{\mathfrak{M}}$, against the choice of $k$.

## Still open

* A representation that contains a split stratum is not cuspidal (BH §13).
* A simple stratum leads to a cuspidal type (BH §15).

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, §12 and §13.
-/

namespace Langlands.LocalGL2

open ValuativeRel SmoothRep ChainOrder LocalGL1

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

section Contains

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The representation $\pi$ contains the function $f$ on $U$: some nonzero vector $v$ satisfies $\pi(g) v = f(g) v$ for each $g \in U$. -/
def ContainsOn (π : SmoothRep G) (U : Subgroup G) (f : G → ℂ) : Prop :=
  ∃ v : π.V, v ≠ 0 ∧ ∀ g ∈ U, π.ρ g v = f g • v

/-- Containment passes to a smaller subgroup. -/
theorem ContainsOn.mono {π : SmoothRep G} {U U' : Subgroup G} {f : G → ℂ} (h : ContainsOn π U f)
    (hU : U' ≤ U) : ContainsOn π U' f := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, hv, fun g hg => h g (hU hg)⟩

/-- Containment only depends on the values on the subgroup. -/
theorem ContainsOn.congr {π : SmoothRep G} {U : Subgroup G} {f f' : G → ℂ} (h : ContainsOn π U f)
    (hf : ∀ g ∈ U, f g = f' g) : ContainsOn π U f' := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, hv, fun g hg => by rw [h g hg, hf g hg]⟩

/-- **Conjugate characters.** If $\pi$ contains $f$ on $U$ and $k^{-1} U' k \subseteq U$, then $\pi$ contains $g \mapsto f(k^{-1} g k)$ on $U'$, with the vector $\pi(k) v$. -/
theorem ContainsOn.conj {π : SmoothRep G} {U U' : Subgroup G} {f f' : G → ℂ} (h : ContainsOn π U f)
    (k : G) (hU : ∀ g ∈ U', k⁻¹ * g * k ∈ U) (hf : ∀ g ∈ U', f (k⁻¹ * g * k) = f' g) :
    ContainsOn π U' f' := by
  obtain ⟨v, hv, h⟩ := h
  refine ⟨π.ρ k v, fun h0 => hv ?_, fun g hg => ?_⟩
  · have := congrArg (π.ρ k⁻¹) h0
    rwa [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, map_zero] at this
  · rw [← hf g hg, ← map_smul, ← h _ (hU g hg)]
    change (π.ρ g * π.ρ k) v = (π.ρ k * π.ρ (k⁻¹ * g * k)) v
    rw [← map_mul, ← map_mul]
    congr 2
    group

/-- Containment of the constant function $1$ is a nonzero fixed vector. -/
theorem containsOn_one_iff {π : SmoothRep G} {U : Subgroup G} :
    ContainsOn π U (fun _ => 1) ↔ fixedVectors π.ρ U ≠ ⊥ := by
  rw [Ne, Submodule.eq_bot_iff]
  push Not
  refine ⟨fun ⟨v, hv, h⟩ => ⟨v, fun g hg => by rw [h g hg, one_smul], hv⟩,
    fun ⟨v, hv, h⟩ => ⟨v, h, fun g hg => by rw [hv g hg, one_smul]⟩⟩

variable [IsTopologicalGroup G]

/-- The action of a twist on a vector. -/
theorem twist_ρ_apply (π : SmoothRep G) (θ : G →* ℂˣ) (hθ : IsOpen (θ.ker : Set G)) (g : G)
    (v : π.V) : (π.twist θ hθ).ρ g v = (θ g : ℂ) • π.ρ g v :=
  rfl

/-- **Twisting a contained character.** If $\pi \otimes \theta$ contains $f$ on $U$ and $\theta'$ agrees with $f' / f$ on $U$, then $\pi \otimes \theta \theta'$ contains $f'$ on $U$. -/
theorem ContainsOn.twist_mul {π : SmoothRep G} {θ θ' : G →* ℂˣ} (hθ : IsOpen (θ.ker : Set G))
    (hθθ' : IsOpen ((θ * θ').ker : Set G)) {U : Subgroup G} {f f' : G → ℂ}
    (h : ContainsOn (π.twist θ hθ) U f) (hf : ∀ g ∈ U, (θ' g : ℂ) * f g = f' g) :
    ContainsOn (π.twist (θ * θ') hθθ') U f' := by
  have h' : ∃ v : π.V, v ≠ 0 ∧ ∀ g ∈ U, (θ g : ℂ) • π.ρ g v = f g • v := h
  show ∃ v : π.V, v ≠ 0 ∧ ∀ g ∈ U, ((θ * θ') g : ℂ) • π.ρ g v = f' g • v
  obtain ⟨v, hv, h1⟩ := h'
  refine ⟨v, hv, fun g hg => ?_⟩
  rw [MonoidHom.mul_apply, Units.val_mul, mul_comm, mul_smul, h1 g hg, smul_smul, hf g hg]

end Contains

section Twist

/-- **A character of $F^\times$ with a given restriction to $U^n_F$.** Let $\psi$ have level one, $n \ge 1$ and $a \in \mathfrak{p}^{-n}_F$. Some smooth character $\chi$ of $F^\times$ satisfies $\chi(u) = \psi(a(u - 1))$ for each $u \in U^n_F$. -/
theorem exists_isSmoothChar_eq_psi {ψ : AddChar F ℂ} (hψ : IsConductor ψ (-1)) {n : ℕ} (hn : 1 ≤ n)
    {a : F} (ha : a ∈ ordBall F (-n)) :
    ∃ χ : Fˣ →* ℂˣ, IsSmoothChar F χ ∧ ∀ u ∈ unitFilt F n, (χ u : ℂ) = ψ (a * ((u : F) - 1)) := by
  obtain ⟨φ, hφ⟩ := exists_psiChar_unitFilt hψ hn ha
  obtain ⟨χ, hχ⟩ := exists_extend_char _ φ
  refine ⟨χ, (isSmoothChar_iff_exists_unitFilt_le χ).2 ⟨n + 1, fun u hu => ?_⟩,
    fun u hu => by rw [hχ ⟨u, hu⟩, hφ]; rfl⟩
  have hu' : u ∈ unitFilt F n := unitFilt_anti (by omega) hu
  rw [MonoidHom.mem_ker, hχ ⟨u, hu'⟩, hφ]
  ext
  rw [psiUnit, Units.val_mk0, Units.val_one]
  refine hψ.trivial _ ?_
  have := mul_mem_ordBall_add ha hu.2
  refine ordBall_anti ?_ this
  push_cast
  omega

/-- The trace of a matrix with entries in $\mathfrak{p}^n_F$ lies in $\mathfrak{p}^n_F$. -/
theorem trace_mem_ordBall_of_mem_radPow_maximal {n : ℤ} {X : Matrix (Fin 2) (Fin 2) F}
    (hX : X ∈ radPow F maximal n) : X.trace ∈ ordBall F n := by
  rw [Matrix.trace_fin_two]
  have h : ∀ i, maximal.bd n i i = n := fun i => by simp [bd, wt, e]
  exact add_mem_ordBall ((h 0).symm ▸ hX 0 0) ((h 1).symm ▸ hX 1 1)

/-- The entries of an element of $\mathfrak{P}^n_{\mathfrak{M}}$ lie in $\mathfrak{p}^n_F$. -/
theorem mem_radPow_maximal_iff {n : ℤ} {X : Matrix (Fin 2) (Fin 2) F} :
    X ∈ radPow F maximal n ↔ ∀ i j, X i j ∈ ordBall F n := by
  have h : ∀ i j, maximal.bd n i j = n := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [bd, wt, e]
  simp only [mem_radPow, h]

/-- $\mathfrak{P}^{2n}_{\mathfrak{J}} \subseteq \mathfrak{P}^n_{\mathfrak{M}}$. -/
theorem radPow_iwahori_two_mul_le (n : ℤ) : radPow F iwahori (2 * n) ≤ radPow F maximal n := by
  intro X hX
  rw [mem_radPow_maximal_iff]
  intro i j
  refine ordBall_anti ?_ (hX i j)
  fin_cases i <;> fin_cases j <;> simp [bd, wt, e] <;> omega

/-- $U^{2n}_{\mathfrak{J}} \subseteq U^n_{\mathfrak{M}}$ for $n \ge 1$. -/
theorem unitsFilt_iwahori_two_mul_le {n : ℕ} (hn : 1 ≤ n) :
    unitsFilt F iwahori (2 * n) ≤ unitsFilt F maximal n := by
  intro g hg
  rw [mem_unitsFilt_iff (by omega)] at hg
  rw [mem_unitsFilt_iff hn]
  exact_mod_cast radPow_iwahori_two_mul_le (n : ℤ) (by exact_mod_cast hg)

/-- **The twist on $U^n_{\mathfrak{M}}$.** Let $n \ge 1$, $a \in \mathfrak{p}^{-n}_F$ and let $\chi$ satisfy $\chi(u) = \psi(a(u - 1))$ on $U^n_F$, with $\psi$ of level one. Then $\chi(\det g) = \psi(a \, \mathrm{tr}(g - 1))$ for $g \in U^n_{\mathfrak{M}}$. -/
theorem detChar_eq_psi_trace {ψ : AddChar F ℂ} (hψ : IsConductor ψ (-1)) {n : ℕ} (hn : 1 ≤ n)
    {a : F} (ha : a ∈ ordBall F (-n)) {χ : Fˣ →* ℂˣ}
    (hχ : ∀ u ∈ unitFilt F n, (χ u : ℂ) = ψ (a * ((u : F) - 1))) {g : GL (Fin 2) F}
    (hg : g ∈ unitsFilt F maximal n) :
    (detChar F 2 χ g : ℂ) = ψ (a * ((g : Matrix (Fin 2) (Fin 2) F) - 1).trace) := by
  rw [mem_unitsFilt_iff hn, mem_radPow_maximal_iff] at hg
  set Z := (g : Matrix (Fin 2) (Fin 2) F) - 1 with hZ
  have hgZ : (g : Matrix (Fin 2) (Fin 2) F) = 1 + Z := by rw [hZ]; abel
  have hd : (Matrix.GeneralLinearGroup.det g : F) - 1 = Z.trace + Z.det := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hgZ, Matrix.det_fin_two, Matrix.det_fin_two,
      Matrix.trace_fin_two]
    simp
    ring
  have htr : Z.trace ∈ ordBall F n :=
    trace_mem_ordBall_of_mem_radPow_maximal (mem_radPow_maximal_iff.2 hg)
  have hdet : Z.det ∈ ordBall F (n + n) := by
    rw [Matrix.det_fin_two, sub_eq_add_neg]
    exact add_mem_ordBall (mul_mem_ordBall_add (hg 0 0) (hg 1 1))
      (neg_mem_ordBall (mul_mem_ordBall_add (hg 0 1) (hg 1 0)))
  have hdn : Z.det ∈ ordBall F n := ordBall_anti (by omega) hdet
  have hmem : Matrix.GeneralLinearGroup.det g ∈ unitFilt F n := by
    have h1 : (Matrix.GeneralLinearGroup.det g : F) - 1 ∈ ordBall F n := by
      rw [hd]
      exact add_mem_ordBall htr hdn
    refine ⟨?_, h1⟩
    have := sub_one_mem_ordBall_one (ordBall_anti (by exact_mod_cast hn) h1)
    exact this.2
  rw [detChar, MonoidHom.comp_apply, hχ _ hmem, hd, mul_add, AddChar.map_add_eq_mul]
  have h1 : ψ (a * Z.det) = 1 := by
    refine hψ.trivial _ ?_
    refine ordBall_anti ?_ (mul_mem_ordBall_add ha hdet)
    omega
  rw [h1, mul_one]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The function $\psi_{\alpha + a}$ is $\psi(a \, \mathrm{tr}(g - 1)) \psi_\alpha$. -/
theorem psiAlphaFun_add_scalar (ψ : AddChar F ℂ) (α : Matrix (Fin 2) (Fin 2) F) (a : F)
    (g : GL (Fin 2) F) :
    psiAlphaFun F ψ (α + Matrix.scalar (Fin 2) a) g =
      ψ (a * ((g : Matrix (Fin 2) (Fin 2) F) - 1).trace) * psiAlphaFun F ψ α g := by
  unfold psiAlphaFun
  rw [add_mul, Matrix.trace_add, AddChar.map_add_eq_mul, mul_comm]
  congr 2
  rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, Matrix.trace_smul, smul_eq_mul]

/-- **Twisting a stratum.** Let $n \ge 1$, $a \in \mathfrak{p}^{-n}_F$ and let $\chi'$ be as in `exists_isSmoothChar_eq_psi`. If $\pi \otimes \chi$ contains $\psi_\alpha$ on a subgroup $U \subseteq U^n_{\mathfrak{M}}$, then $\pi \otimes \chi \chi'$ contains $\psi_{\alpha + a}$ on $U$. -/
theorem ContainsOn.twist_scalar {ψ : AddChar F ℂ} (hψ : IsConductor ψ (-1)) {n : ℕ} (hn : 1 ≤ n)
    {a : F} (ha : a ∈ ordBall F (-n)) {π : SmoothRep (GL (Fin 2) F)} {χ χ' : Fˣ →* ℂˣ}
    (hχ : IsSmoothChar F χ) (hχ' : IsSmoothChar F χ')
    (hχa : ∀ u ∈ unitFilt F n, (χ' u : ℂ) = ψ (a * ((u : F) - 1)))
    {U : Subgroup (GL (Fin 2) F)} (hU : U ≤ unitsFilt F maximal n) {α : Matrix (Fin 2) (Fin 2) F}
    (h : ContainsOn (π.twist (detChar F 2 χ) (isOpen_ker_detChar F 2 χ hχ)) U (psiAlphaFun F ψ α)) :
    ContainsOn (π.twist (detChar F 2 (χ * χ')) (isOpen_ker_detChar F 2 _ (hχ.mul hχ'))) U
      (psiAlphaFun F ψ (α + Matrix.scalar (Fin 2) a)) := by
  have e : detChar F 2 (χ * χ') = detChar F 2 χ * detChar F 2 χ' := by
    ext g
    simp [detChar]
  have h' := h.twist_mul (θ' := detChar F 2 χ') (isOpen_ker_detChar F 2 χ hχ)
    (e ▸ isOpen_ker_detChar F 2 _ (hχ.mul hχ')) (f' := psiAlphaFun F ψ (α + Matrix.scalar (Fin 2) a))
    fun g hg => by rw [psiAlphaFun_add_scalar, detChar_eq_psi_trace hψ hn ha hχa (hU hg)]
  have h'' : ∃ v : π.V, v ≠ 0 ∧ ∀ g ∈ U, ((detChar F 2 χ * detChar F 2 χ') g : ℂ) • π.ρ g v =
      psiAlphaFun F ψ (α + Matrix.scalar (Fin 2) a) g • v := h'
  show ∃ v : π.V, v ≠ 0 ∧ ∀ g ∈ U, (detChar F 2 (χ * χ') g : ℂ) • π.ρ g v =
      psiAlphaFun F ψ (α + Matrix.scalar (Fin 2) a) g • v
  obtain ⟨v, hv, hv'⟩ := h''
  refine ⟨v, hv, fun g hg => ?_⟩
  have he : (detChar F 2 (χ * χ') g : ℂ) = ((detChar F 2 χ * detChar F 2 χ') g : ℂ) := by rw [e]
  rw [he]
  exact hv' g hg

end Twist

section Conj

/-- **Open subgroups contain a congruence subgroup.** Each open subgroup $U$ of $GL_2(F)$ contains $U^N_{\mathfrak{M}}$ for some $N \ge 1$. -/
theorem exists_unitsFilt_maximal_le {U : Subgroup (GL (Fin 2) F)}
    (hU : IsOpen (U : Set (GL (Fin 2) F))) : ∃ N : ℕ, 1 ≤ N ∧ unitsFilt F maximal N ≤ U := by
  obtain ⟨γ, hγ, hsub⟩ := exists_scBall_subset (nonsingInvUnit_mem_nhds (hU.mem_nhds U.one_mem))
  have hs : {z : F | valuation F z < γ} ∈ nhds (0 : F) := by
    have h := (isOpen_valuation_sub_lt (0 : F) γ).mem_nhds (x := 0)
      (by change valuation F (0 - 0) < γ; rw [sub_zero, map_zero]; exact zero_lt_iff.2 hγ)
    simpa only [sub_zero] using h
  obtain ⟨N, hN⟩ := exists_ordBall_subset hs
  refine ⟨N.toNat + 1, by omega, fun g hg => ?_⟩
  have hX := mem_radPow_maximal_iff.1 ((mem_unitsFilt_iff (by omega)).1 hg)
  obtain ⟨h, hg'⟩ := hsub (a := (g : Matrix (Fin 2) (Fin 2) F))
    (fun i j => hN (ordBall_anti (by push_cast; omega) (hX i j)))
  have e : Matrix.nonsingInvUnit (g : Matrix (Fin 2) (Fin 2) F) h = g := Units.ext rfl
  rwa [e] at hg'

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- Conjugating a contained $\psi_\alpha$ by $k$ gives a contained $\psi_{k \alpha k^{-1}}$. -/
theorem ContainsOn.conj_psiAlpha {π : SmoothRep (GL (Fin 2) F)} {ψ : AddChar F ℂ}
    {U U' : Subgroup (GL (Fin 2) F)} {α : Matrix (Fin 2) (Fin 2) F}
    (h : ContainsOn π U (psiAlphaFun F ψ α)) (k : GL (Fin 2) F)
    (hU : ∀ g ∈ U', k⁻¹ * g * k ∈ U) :
    ContainsOn π U' (psiAlphaFun F ψ ((k : Matrix (Fin 2) (Fin 2) F) * α *
      ((k⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F))) :=
  h.conj k hU fun g _ => by
    have := psiAlphaFun_conj_eq_conj ψ α k⁻¹ g
    rwa [inv_inv] at this

/-- Conjugating by an element of the normalizer of $\mathfrak{A}$ keeps a stratum on $U^n_{\mathfrak{A}}$. -/
theorem ContainsOn.conj_normalizer {π : SmoothRep (GL (Fin 2) F)} {ψ : AddChar F ℂ}
    {A : ChainOrder} {n : ℕ} (hn : 1 ≤ n) {α : Matrix (Fin 2) (Fin 2) F}
    (h : ContainsOn π (unitsFilt F A n) (psiAlphaFun F ψ α)) {k : GL (Fin 2) F}
    (hk : k ∈ normalizer F A) :
    ContainsOn π (unitsFilt F A n) (psiAlphaFun F ψ ((k : Matrix (Fin 2) (Fin 2) F) * α *
      ((k⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F))) :=
  h.conj_psiAlpha k fun g hg => by
    simpa using conj_mem_unitsFilt_of_mem_normalizer ((normalizer F A).inv_mem hk) hn hg

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- If $\psi_\alpha$ is contained on $U$ and trivial there, then $\pi$ has a nonzero vector fixed by $U$. -/
theorem ContainsOn.fixed_ne_bot {π : SmoothRep (GL (Fin 2) F)} {U : Subgroup (GL (Fin 2) F)}
    {f : GL (Fin 2) F → ℂ} (h : ContainsOn π U f) (hf : ∀ g ∈ U, f g = 1) :
    fixedVectors π.ρ U ≠ ⊥ :=
  containsOn_one_iff.1 (h.congr hf)

/-- **Moving the lower left entry.** Let $\alpha \in \mathfrak{P}^{-n}_{\mathfrak{M}}$ and let $r \in \mathfrak{p}^{-n}_F$ be a root of the characteristic polynomial of $\alpha$ modulo $\mathfrak{p}^{1 - 2n}_F$. Then there is $k \in GL_2(\mathcal{O}_F)$ such that the lower left entry of $k \alpha k^{-1}$ is in $\mathfrak{p}^{1 - n}_F$. The conjugation moves a lift of an eigenvector of $\alpha$ to the second basis vector, so the proof does not divide by $2$. -/
theorem exists_conj_lower_mem {n : ℤ} {α : Matrix (Fin 2) (Fin 2) F}
    (hα : ∀ i j, α i j ∈ ordBall F (-n)) {r : F} (hr : r ∈ ordBall F (-n))
    (hd : r ^ 2 - (α 0 0 + α 1 1) * r + (α 0 0 * α 1 1 - α 0 1 * α 1 0) ∈
      ordBall F (1 - 2 * n)) :
    ∃ k ∈ unitsFilt F maximal 0, ((k : Matrix (Fin 2) (Fin 2) F) * α *
      ((k⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) 1 0 ∈ ordBall F (1 - n) := by
  by_cases hb : α 0 1 ∈ ordBall F (1 - n)
  · refine ⟨swapGL F, swapGL_mem_unitsFilt, ?_⟩
    rw [val_swapGL_inv, val_swapGL, Matrix.eta_fin_two α, Matrix.mul_fin_two, Matrix.mul_fin_two]
    simpa using hb
  have hb0 : α 0 1 ≠ 0 := fun h => hb (h ▸ zero_mem_ordBall _)
  have hob : ord F (α 0 1) = -n := by
    have h1 := (mem_ordBall_of_ne_zero hb0).1 (hα 0 1)
    have h1' : ¬ (1 - n ≤ ord F (α 0 1)) := fun h => hb ((mem_ordBall_of_ne_zero hb0).2 h)
    omega
  have hinv : (α 0 1)⁻¹ ∈ ordBall F n := by
    refine mem_ordBall_of_le (inv_ne_zero hb0) ?_
    rw [ord_inv hb0, hob]
    omega
  have hdr : α 0 0 - r ∈ ordBall F (-n) := by
    rw [sub_eq_add_neg]
    exact add_mem_ordBall (hα 0 0) (neg_mem_ordBall hr)
  have hs : (α 0 0 - r) * (α 0 1)⁻¹ ∈ ordBall F 0 :=
    mem_ordBall_congr (by ring) (mul_mem_ordBall_add hdr hinv)
  refine ⟨lowerGL F ((α 0 0 - r) * (α 0 1)⁻¹), lowerGL_mem_unitsFilt (A := maximal) hs, ?_⟩
  have e : ((lowerGL F ((α 0 0 - r) * (α 0 1)⁻¹) : Matrix (Fin 2) (Fin 2) F) *
      α * (((lowerGL F ((α 0 0 - r) * (α 0 1)⁻¹))⁻¹ : GL (Fin 2) F) :
        Matrix (Fin 2) (Fin 2) F)) 1 0 =
      -(r ^ 2 - (α 0 0 + α 1 1) * r + (α 0 0 * α 1 1 - α 0 1 * α 1 0)) * (α 0 1)⁻¹ := by
    rw [val_lowerGL, val_lowerGL_inv, Matrix.eta_fin_two α, Matrix.mul_fin_two, Matrix.mul_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    field_simp
    ring
  rw [e]
  exact mem_ordBall_congr (by ring) (mul_mem_ordBall_add (neg_mem_ordBall hd) hinv)

/-- **Roots and square discriminants.** Let $p \ne 2$ and let $\alpha \in \mathfrak{P}^{-n}_{\mathfrak{M}}$. If the characteristic polynomial of $\alpha$ has no root in $\mathfrak{p}^{-n}_F$ modulo $\mathfrak{p}^{1 - 2n}_F$, then the discriminant of $\alpha$ is not a square modulo $\mathfrak{p}^{1 - 2n}_F$. For a root $r$ of $X^2 - \mathrm{disc}$, the element $(r + \mathrm{tr}\, \alpha)/2$ is a root of the characteristic polynomial. -/
theorem disc_not_sq_of_no_root (h2 : (2 : 𝓀[F]) ≠ 0) {n : ℤ} {α : Matrix (Fin 2) (Fin 2) F}
    (hα : ∀ i j, α i j ∈ ordBall F (-n))
    (hroot : ∀ r ∈ ordBall F (-n),
      r ^ 2 - (α 0 0 + α 1 1) * r + (α 0 0 * α 1 1 - α 0 1 * α 1 0) ∉ ordBall F (1 - 2 * n)) :
    ∀ r ∈ ordBall F (-n),
      r ^ 2 - ((α 0 0 - α 1 1) ^ 2 + 4 * α 0 1 * α 1 0) ∉ ordBall F (1 - 2 * n) := by
  intro r hr hd
  have h20 : (2 : F) ≠ 0 := two_ne_zero_of_residue h2
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h20 h20
  have hinv2 : (2 : F)⁻¹ ∈ ordBall F 0 :=
    mem_ordBall_of_le (inv_ne_zero h20) (by rw [ord_inv h20, ord_two_eq_zero h2, neg_zero])
  have hinv4 : (4 : F)⁻¹ ∈ ordBall F 0 := by
    refine mem_ordBall_of_le (inv_ne_zero h4) ?_
    rw [ord_inv h4, show (4 : F) = 2 * 2 by norm_num, ord_mul h20 h20, ord_two_eq_zero h2]
    simp
  have hs : (r + (α 0 0 + α 1 1)) * (2 : F)⁻¹ ∈ ordBall F (-n) :=
    mem_ordBall_congr (by ring)
      (mul_mem_ordBall_add (add_mem_ordBall hr (add_mem_ordBall (hα 0 0) (hα 1 1))) hinv2)
  refine hroot _ hs ?_
  have e : ((r + (α 0 0 + α 1 1)) * (2 : F)⁻¹) ^ 2 -
      (α 0 0 + α 1 1) * ((r + (α 0 0 + α 1 1)) * (2 : F)⁻¹) +
      (α 0 0 * α 1 1 - α 0 1 * α 1 0) =
      (r ^ 2 - ((α 0 0 - α 1 1) ^ 2 + 4 * α 0 1 * α 1 0)) * (4 : F)⁻¹ := by
    field_simp
    ring
  rw [e]
  exact mem_ordBall_congr (by ring) (mul_mem_ordBall_add hd hinv4)

end Conj

section Reduce

/-- The entries of an element of $\mathfrak{P}^n_{\mathfrak{J}}$. -/
theorem mem_radPow_iwahori_iff {n : ℤ} {X : Matrix (Fin 2) (Fin 2) F} :
    X ∈ radPow F iwahori n ↔ X 0 0 ∈ ordBall F (-(-n / 2)) ∧ X 0 1 ∈ ordBall F (-((1 - n) / 2)) ∧
      X 1 0 ∈ ordBall F (-((-1 - n) / 2)) ∧ X 1 1 ∈ ordBall F (-(-n / 2)) := by
  have h00 : iwahori.bd n 0 0 = -(-n / 2) := by simp [bd, wt, e]
  have h01 : iwahori.bd n 0 1 = -((1 - n) / 2) := by simp [bd, wt, e]
  have h10 : iwahori.bd n 1 0 = -((-1 - n) / 2) := by simp [bd, wt, e]
  have h11 : iwahori.bd n 1 1 = -(-n / 2) := by simp [bd, wt, e]
  rw [mem_radPow, Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two, h00, h01, h10, h11]
  tauto

variable (F) in
/-- The group of level $k/2$: $U^{k/2 + 1}_{\mathfrak{M}}$ for $k$ even and $U^{k+1}_{\mathfrak{J}}$ for $k$ odd. -/
def levelGroup (k : ℕ) : Subgroup (GL (Fin 2) F) :=
  if k % 2 = 0 then unitsFilt F maximal (k / 2 + 1) else unitsFilt F iwahori (k + 1)

/-- The group of level $n$ is $U^{n+1}_{\mathfrak{M}}$. -/
theorem levelGroup_two_mul (n : ℕ) : levelGroup F (2 * n) = unitsFilt F maximal (n + 1) := by
  unfold levelGroup
  split_ifs with h
  · rw [show 2 * n / 2 + 1 = n + 1 by omega]
  · omega

/-- The group of level $m + 1/2$ is $U^{2m+2}_{\mathfrak{J}}$. -/
theorem levelGroup_two_mul_add_one (m : ℕ) :
    levelGroup F (2 * m + 1) = unitsFilt F iwahori (2 * m + 2) := by
  unfold levelGroup
  split_ifs with h
  · omega
  · rfl

/-- Some twist $\pi \otimes (\chi \circ \det)$ by a smooth character has a nonzero vector fixed by the group of level $k/2$. -/
def HasLevelTwist (π : SmoothRep (GL (Fin 2) F)) (k : ℕ) : Prop :=
  ∃ (χ : Fˣ →* ℂˣ) (hχ : IsSmoothChar F χ),
    fixedVectors (π.twist (detChar F 2 χ) (isOpen_ker_detChar F 2 χ hχ)).ρ (levelGroup F k) ≠ ⊥

/-- A nonzero smooth representation has a twist with a vector fixed by the group of some level. -/
theorem exists_hasLevelTwist {π : SmoothRep (GL (Fin 2) F)} (hπ : Nontrivial π.V) :
    ∃ k, HasLevelTwist π k := by
  obtain ⟨v, hv⟩ := exists_ne (0 : π.V)
  obtain ⟨N, hN, hle⟩ := exists_unitsFilt_maximal_le (π.smooth v)
  have h1 : IsSmoothChar F (1 : Fˣ →* ℂˣ) := by
    simp [IsSmoothChar]
  refine ⟨2 * (N - 1), 1, h1, ?_⟩
  rw [levelGroup_two_mul, show N - 1 + 1 = N by omega]
  refine containsOn_one_iff.1 ⟨v, hv, fun g hg => ?_⟩
  have hgv : π.ρ g v = v := hle hg
  rw [twist_ρ_apply, hgv]
  simp [detChar]
  exact (one_smul ℂ v).symm

/-- **Reduction to a normal form** (BH §12 and §13). Let $\psi$ have level one and let $\pi$ be a nonzero admissible representation of $GL_2(F)$. Then a twist $\pi' = \pi \otimes (\chi \circ \det)$ by a smooth character satisfies one of the following.

1. $\pi'$ has a nonzero vector fixed by $U^1_{\mathfrak{M}}$.
2. $\pi'$ contains a split stratum $(\mathfrak{J}, 2n, \alpha)$: the diagonal entries of $\alpha$ are distinct modulo $\mathfrak{p}^{1-n}_F$.
3. $\pi'$ contains a stratum $(\mathfrak{M}, n, \alpha)$ whose characteristic polynomial has no root in $\mathfrak{p}^{-n}_F$ modulo $\mathfrak{p}^{1-2n}_F$.
4. $\pi'$ contains a stratum $(\mathfrak{J}, 2m+1, \alpha)$ with $v(\alpha_{01}) = -m - 1$ and $v(\alpha_{10}) = -m$.

There is no condition on $p$. For $p \ne 2$, `Langlands.LocalGL2.disc_not_sq_of_no_root` gives the form of case 3 with the discriminant. -/
theorem exists_reduced_stratum {ψ : AddChar F ℂ} (hψ : IsConductor ψ (-1))
    {π : SmoothRep (GL (Fin 2) F)} (hπ : Nontrivial π.V) (hadm : π.IsAdmissible) :
    ∃ (χ : Fˣ →* ℂˣ) (hχ : IsSmoothChar F χ),
      fixedVectors (π.twist (detChar F 2 χ) (isOpen_ker_detChar F 2 χ hχ)).ρ
          (unitsFilt F maximal 1) ≠ ⊥ ∨
      (∃ n : ℕ, 1 ≤ n ∧ ∃ α ∈ radPow F iwahori (-((2 * n : ℕ) : ℤ)),
        α 0 0 - α 1 1 ∉ ordBall F (1 - n) ∧
        ContainsOn (π.twist (detChar F 2 χ) (isOpen_ker_detChar F 2 χ hχ))
          (unitsFilt F iwahori (2 * n)) (psiAlphaFun F ψ α)) ∨
      (∃ n : ℕ, 1 ≤ n ∧ ∃ α ∈ radPow F maximal (-(n : ℤ)),
        (∀ r ∈ ordBall F (-(n : ℤ)), r ^ 2 - (α 0 0 + α 1 1) * r +
          (α 0 0 * α 1 1 - α 0 1 * α 1 0) ∉ ordBall F (1 - 2 * n)) ∧
        ContainsOn (π.twist (detChar F 2 χ) (isOpen_ker_detChar F 2 χ hχ))
          (unitsFilt F maximal n) (psiAlphaFun F ψ α)) ∨
      (∃ m : ℕ, ∃ α ∈ radPow F iwahori (-((2 * m + 1 : ℕ) : ℤ)),
        α 0 1 ∉ ordBall F (-(m : ℤ)) ∧ α 1 0 ∉ ordBall F (1 - m) ∧
        ContainsOn (π.twist (detChar F 2 χ) (isOpen_ker_detChar F 2 χ hχ))
          (unitsFilt F iwahori (2 * m + 1)) (psiAlphaFun F ψ α)) := by
  classical
  have hex := exists_hasLevelTwist hπ
  obtain ⟨χ, hχ, hne⟩ := Nat.find_spec hex
  have hmin : ∀ k < Nat.find hex, ¬ HasLevelTwist π k := fun k hk => Nat.find_min hex hk
  refine ⟨χ, hχ, ?_⟩
  have hadm' := SmoothRep.IsAdmissible.twist (detChar F 2 χ) (isOpen_ker_detChar F 2 χ hχ) hadm
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' (Nat.find hex)
  · rw [hj, levelGroup_two_mul] at hne
    rcases Nat.eq_zero_or_pos j with h0 | hj1
    · subst h0
      exact Or.inl hne
    right
    obtain ⟨α, hα, hcont⟩ := exists_containsStratum hadm' hψ maximal hj1 hne
    have hcont : ContainsOn (π.twist (detChar F 2 χ) (isOpen_ker_detChar F 2 χ hχ))
        (unitsFilt F maximal j) (psiAlphaFun F ψ α) := hcont
    by_cases hsq : ∃ r ∈ ordBall F (-(j : ℤ)), r ^ 2 - (α 0 0 + α 1 1) * r +
        (α 0 0 * α 1 1 - α 0 1 * α 1 0) ∈ ordBall F (1 - 2 * j)
    swap
    · push Not at hsq
      exact Or.inr (Or.inl ⟨j, hj1, α, hα, hsq, hcont⟩)
    left
    obtain ⟨r, hr, hd⟩ := hsq
    obtain ⟨g, hg, hg10⟩ := exists_conj_lower_mem (mem_radPow_maximal_iff.1 hα) hr hd
    have hgN := unitsFilt_le_normalizer _ hg
    have hcont' := (hcont.conj_normalizer hj1 hgN).mono (unitsFilt_iwahori_two_mul_le hj1)
    have hα' := conj_mem_radPow_of_mem_normalizer hgN hα
    generalize ((g : Matrix (Fin 2) (Fin 2) F) * α *
      ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) = α' at hcont' hα' hg10
    have hα'e := mem_radPow_maximal_iff.1 hα'
    have hα'I : α' ∈ radPow F iwahori (-((2 * j : ℕ) : ℤ)) := by
      rw [mem_radPow_iwahori_iff]
      push_cast
      exact ⟨ordBall_anti (by omega) (hα'e 0 0), ordBall_anti (by omega) (hα'e 0 1),
        ordBall_anti (by omega) hg10, ordBall_anti (by omega) (hα'e 1 1)⟩
    by_cases hdiag : α' 0 0 - α' 1 1 ∈ ordBall F (1 - j)
    swap
    · exact ⟨j, hj1, α', hα'I, hdiag, hcont'⟩
    exfalso
    have ha : -α' 1 1 ∈ ordBall F (-((j : ℕ) : ℤ)) := neg_mem_ordBall (hα'e 1 1)
    obtain ⟨χ', hχ', hχa⟩ := exists_isSmoothChar_eq_psi hψ hj1 ha
    have h3 := ContainsOn.twist_scalar hψ hj1 ha hχ hχ' hχa (unitsFilt_iwahori_two_mul_le hj1)
      hcont'
    have hα'' : α' + Matrix.scalar (Fin 2) (-α' 1 1) ∈
        radPow F iwahori (-((2 * j - 1 : ℕ) : ℤ)) := by
      rw [mem_radPow_iwahori_iff]
      have e00 : (α' + Matrix.scalar (Fin 2) (-α' 1 1)) 0 0 = α' 0 0 - α' 1 1 := by
        simp [Matrix.scalar_apply, sub_eq_add_neg]
      have e11 : (α' + Matrix.scalar (Fin 2) (-α' 1 1)) 1 1 = 0 := by
        simp [Matrix.scalar_apply]
      have e01 : (α' + Matrix.scalar (Fin 2) (-α' 1 1)) 0 1 = α' 0 1 := by
        simp [Matrix.scalar_apply]
      have e10 : (α' + Matrix.scalar (Fin 2) (-α' 1 1)) 1 0 = α' 1 0 := by
        simp [Matrix.scalar_apply]
      rw [e00, e01, e10, e11]
      have hj' : ((2 * j - 1 : ℕ) : ℤ) = 2 * j - 1 := by omega
      rw [hj']
      exact ⟨ordBall_anti (by omega) hdiag, ordBall_anti (by omega) (hα'e 0 1),
        ordBall_anti (by omega) hg10, zero_mem_ordBall _⟩
    refine hmin (2 * (j - 1) + 1) (by omega) ⟨χ * χ', hχ.mul hχ', ?_⟩
    rw [levelGroup_two_mul_add_one, show 2 * (j - 1) + 2 = 2 * j by omega]
    refine h3.fixed_ne_bot fun x hx => psiAlphaFun_eq_one_of_mem hψ hα'' ?_
    rwa [show 2 * j - 1 + 1 = 2 * j by omega]
  · rw [hj, levelGroup_two_mul_add_one] at hne
    right
    obtain ⟨α, hα, hcont⟩ := exists_containsStratum hadm' hψ iwahori (n := 2 * j + 1) (by omega) hne
    have hcont : ContainsOn (π.twist (detChar F 2 χ) (isOpen_ker_detChar F 2 χ hχ))
        (unitsFilt F iwahori (2 * j + 1)) (psiAlphaFun F ψ α) := hcont
    have key : ∀ β ∈ radPow F maximal (-((j : ℕ) : ℤ)),
        ContainsOn (π.twist (detChar F 2 χ) (isOpen_ker_detChar F 2 χ hχ))
          (unitsFilt F iwahori (2 * j + 1)) (psiAlphaFun F ψ β) → False := by
      intro β hβ h
      refine hmin (2 * j) (by omega) ⟨χ, hχ, ?_⟩
      rw [levelGroup_two_mul]
      exact (h.mono (unitsFilt_maximal_le_iwahori j)).fixed_ne_bot
        fun x hx => psiAlphaFun_eq_one_of_mem hψ hβ hx
    have hαe := mem_radPow_iwahori_iff.1 hα
    by_cases h01 : α 0 1 ∈ ordBall F (-(j : ℤ))
    · refine (key α ?_ hcont).elim
      rw [mem_radPow_maximal_iff]
      intro p q
      fin_cases p <;> fin_cases q
      · exact ordBall_anti (by push_cast; omega) hαe.1
      · exact h01
      · exact ordBall_anti (by push_cast; omega) hαe.2.2.1
      · exact ordBall_anti (by push_cast; omega) hαe.2.2.2
    by_cases h10 : α 1 0 ∈ ordBall F (1 - j)
    · refine (key _ ?_ (hcont.conj_normalizer (by omega) (piGL_mem_normalizer iwahori))).elim
      have hu : (unif F : F) ∈ ordBall F 1 :=
        mem_ordBall_of_le (unif F).ne_zero (by rw [ord_unif])
      have hu' : (unif F : F)⁻¹ ∈ ordBall F (-1) :=
        mem_ordBall_of_le (inv_ne_zero (unif F).ne_zero) (by rw [ord_inv (unif F).ne_zero, ord_unif])
      rw [val_piGL_inv, val_piGL, mem_radPow_maximal_iff, Matrix.eta_fin_two α]
      intro p q
      fin_cases p <;> fin_cases q <;>
        simp [piMat, piInvMat, Matrix.mul_apply, Fin.sum_univ_two]
      · exact ordBall_anti (by push_cast; omega) hαe.2.2.2
      · exact mem_ordBall_congr (by ring) (mul_mem_ordBall_add h10 hu')
      · have hm := mul_mem_ordBall_add hu hαe.2.1
        exact ordBall_anti (by push_cast; omega) hm
      · rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ (unif F).ne_zero, one_mul]
        exact ordBall_anti (by push_cast; omega) hαe.1
    exact Or.inr (Or.inr ⟨j, α, hα, h01, h10, hcont⟩)

end Reduce

end Langlands.LocalGL2
