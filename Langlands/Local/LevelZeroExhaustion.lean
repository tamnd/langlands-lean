/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.LevelZeroCuspidal
import Langlands.Local.LevelZeroUncovered
import Langlands.Local.OpenIndexTwoProof
import Langlands.Local.WeilGroupFacts
import Langlands.Local.FiniteGL2Exhaustion
import Langlands.Local.PSInputPropsProof

/-!
# Exhaustion at level zero

Let $\pi$ be an irreducible supercuspidal representation of $GL_2(K)$ with $V^{K_1} \ne 0$, where $K_1$ is the first congruence subgroup. We show that $\pi$ is the representation of a pair of level zero (Bushnell and Henniart, 14.5 and 19.1).

## Main definitions

* `Langlands.LocalGL2.equivIncl`: the map $W \to V$ given by a copy of $\sigma$ inside $V^{K_1}$.

## Main results

* `Langlands.LocalGL2.exists_isUnramifiedExt`: $K$ has an unramified quadratic extension.
* `Langlands.LocalGL2.exists_hasCentralChar`: an irreducible $\pi$ with $V^{K_1}$ of finite dimension and nonzero has a central character.
* `Langlands.LocalGL2.exists_isLevelZeroMinimal`: a regular character $\theta$ of $k_L^\times$ and a compatible character $\omega$ of $K^\times$ come from a minimal character of level zero.
* `Langlands.LocalGL2.TamePair.not_covered_of_isLevelZero`: a pair of level zero is not covered.
* `Langlands.LocalGL2.exists_isLevelZero_iso`: exhaustion at level zero.

## Proof notes

The space $V^{K_1}$ has finite dimension and is a cuspidal representation of $GL_2(k_K)$. An irreducible subrepresentation is $\rho_\theta$ for a regular character $\theta$ of $k_L^\times$, where $L / K$ is unramified quadratic. We extend $\theta$ and the central character $\omega$ of $\pi$ to a character $\xi$ of $L^\times$, minimal of level zero. Frobenius reciprocity then identifies $\pi$ with the compact induction of $\rho_\theta$.

## Still open

* Exhaustion at positive level (Bushnell and Henniart, 12 to 15).

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, 14.5, 15.8 and 19.1.
-/

open Representation ValuativeRel

namespace Langlands

namespace LocalGL2

open GL2 LocalGL1 WeilGroup FiniteExt SmoothRep

universe u

section Sub

variable {G : Type*} [Monoid G] {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- A nonzero representation of finite dimension has an irreducible subrepresentation: take a nonzero subrepresentation of least dimension. -/
theorem exists_isIrreducible_subrep [FiniteDimensional ℂ W] [Nontrivial W]
    (ρ : Representation ℂ G W) : ∃ a : Subrepresentation ρ, a.toRepresentation.IsIrreducible := by
  classical
  have hex : ∃ n, ∃ a : Subrepresentation ρ, a ≠ ⊥ ∧ Module.finrank ℂ a.toSubmodule = n := by
    refine ⟨_, ⊤, fun h => ?_, rfl⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : W)
    have : v ∈ (⊤ : Subrepresentation ρ) := Submodule.mem_top (R := ℂ)
    rw [h] at this
    exact hv ((Submodule.mem_bot ℂ).1 this)
  obtain ⟨a, ha, hn⟩ := Nat.find_spec hex
  refine ⟨a, ?_⟩
  have hb : ∀ b : Subrepresentation a.toRepresentation, b ≠ ⊥ → b = ⊤ := by
    intro b hb
    let b' : Subrepresentation ρ :=
      ⟨b.toSubmodule.map a.toSubmodule.subtype, by
        rintro g _ ⟨x, hx, rfl⟩
        exact ⟨_, b.apply_mem_toSubmodule g hx, rfl⟩⟩
    have hb' : b' ≠ ⊥ := by
      intro h
      apply hb
      refine Subrepresentation.toSubmodule_injective (Submodule.eq_bot_iff _ |>.2 fun x hx => ?_)
      have : (x : W) ∈ b' := ⟨x, hx, rfl⟩
      rw [h] at this
      exact Subtype.ext ((Submodule.mem_bot ℂ).1 this)
    have he : Module.finrank ℂ b'.toSubmodule = Module.finrank ℂ b.toSubmodule :=
      (Submodule.equivMapOfInjective _ a.toSubmodule.injective_subtype _).finrank_eq.symm
    have hle := Nat.find_min' hex ⟨b', hb', rfl⟩
    rw [← hn, he] at hle
    refine Subrepresentation.toSubmodule_injective (Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) ?_))
    exact hle
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun b => ?_ }
  · obtain ⟨x, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := a.toSubmodule)
      fun h' => ha (Subrepresentation.toSubmodule_injective h')
    have : (⟨x, hx.1⟩ : a.toSubmodule) ∈ (⊤ : Subrepresentation a.toRepresentation) :=
      Submodule.mem_top (R := ℂ)
    rw [← h] at this
    exact hx.2 (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 this))
  · by_cases h : b = ⊥
    · exact Or.inl h
    · exact Or.inr (hb b h)

end Sub

section Unramified

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **The unramified quadratic extension exists.** The elements of even degree form an open subgroup of index $2$ of $W_K$ that contains $I_K$. It is the Weil group of a quadratic extension $L$, and $L / K$ is unramified because $W_L$ contains $I_K$. -/
theorem exists_isUnramifiedExt : ∃ (L : IntermediateField K (AlgebraicClosure K))
    (_ : Algebra.IsQuadraticExtension K L) (_ : Algebra.IsSeparable K L), IsUnramifiedExt K L := by
  have hI : inertia K ≤ wfEvenDegree K := by
    intro w hw
    rw [← ker_degree] at hw
    change degree K w ∈ Subgroup.zpowers _
    rw [MonoidHom.mem_ker.1 hw]
    exact one_mem _
  have ho : IsOpen (wfEvenDegree K : Set (WeilGroup K)) :=
    Subgroup.isOpen_mono hI (isOpen_inertia K)
  obtain ⟨L, h1, h2, hL⟩ := openIndexTwoQuad_holds K (wfEvenDegree K) ho index_wfEvenDegree
  exact ⟨L, h1, h2, inertiaUnramified_holds L (hL ▸ hI)⟩

end Unramified

section Central

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {π : SmoothRep (GL (Fin 2) K)}

omit [IsNonarchimedeanLocalField K] in
/-- A central element preserves $V^{K_1}$. -/
theorem ρ_mem_levelZeroFixed {g : GL (Fin 2) K} (hg : g ∈ Subgroup.center _) {v : π.V}
    (hv : v ∈ levelZeroFixed π) : π.ρ g v ∈ levelZeroFixed π := by
  intro k hk
  rw [← mul_apply_eq_comp, ← map_mul, Subgroup.mem_center_iff.1 hg k, map_mul,
    mul_apply_eq_comp, hv k hk]

omit [IsNonarchimedeanLocalField K] in
/-- **Schur's lemma for the center at level zero.** Let $\pi$ be irreducible with $V^{K_1} \ne 0$ of finite dimension. Then each central element acts by a scalar. An eigenvector of $g$ in $V^{K_1}$ gives a nonzero eigenspace of $g$ in $V$, which is stable because $g$ is central. -/
theorem exists_smul_of_mem_center (hπ : π.IsIrreducible)
    [FiniteDimensional ℂ (levelZeroFixed π)] (h0 : levelZeroFixed π ≠ ⊥) {g : GL (Fin 2) K}
    (hg : g ∈ Subgroup.center _) : ∃ c : ℂ, ∀ v, π.ρ g v = c • v := by
  have : Nontrivial (levelZeroFixed π) := Submodule.nontrivial_iff_ne_bot.2 h0
  let f : Module.End ℂ (levelZeroFixed π) := (π.ρ g).restrict fun v hv => ρ_mem_levelZeroFixed hg hv
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  refine ⟨c, ?_⟩
  have hst : IsStableSubspace π.ρ (Module.End.eigenspace (π.ρ g) c) := by
    intro h v hv
    rw [Submodule.mem_comap, Module.End.mem_eigenspace_iff]
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [← mul_apply_eq_comp, ← map_mul, ← (Subgroup.mem_center_iff.1 hg h), map_mul,
      mul_apply_eq_comp, hv, map_smul]
  have hmem : (w : π.V) ∈ Module.End.eigenspace (π.ρ g) c := by
    rw [Module.End.mem_eigenspace_iff]
    exact congrArg Subtype.val hw.apply_eq_smul
  rcases hπ.2 _ hst with h | h
  · rw [h, Submodule.mem_bot] at hmem
    exact (hw.2 (Subtype.ext hmem)).elim
  · intro v
    have : v ∈ Module.End.eigenspace (π.ρ g) c := h ▸ Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.1 this

omit [IsNonarchimedeanLocalField K] in
/-- **The central character at level zero.** An irreducible $\pi$ with $V^{K_1} \ne 0$ of finite dimension has a central character. -/
theorem exists_hasCentralChar (hπ : π.IsIrreducible) [FiniteDimensional ℂ (levelZeroFixed π)]
    (h0 : levelZeroFixed π ≠ ⊥) : ∃ ω : Kˣ →* ℂˣ, π.HasCentralChar ω := by
  have := hπ.1
  choose c hc using fun a : Kˣ => exists_smul_of_mem_center hπ h0 (scalarGL_mem_center a)
  obtain ⟨v, hv⟩ := exists_ne (0 : π.V)
  have hinj : ∀ x y : ℂ, x • v = y • v → x = y := fun x y h => smul_left_injective ℂ hv h
  have hc0 : ∀ a, c a ≠ 0 := by
    intro a h
    have h1 := hc a (π.ρ (scalarGL K 2 a⁻¹) v)
    rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, mul_inv_cancel, map_one, π.ρ.map_one, one_apply_eq_self,
      h, zero_smul] at h1
    exact hv h1
  let ω : Kˣ →* ℂˣ :=
    { toFun := fun a => Units.mk0 (c a) (hc0 a)
      map_one' := Units.ext (hinj _ _ (by
        rw [Units.val_mk0, ← hc, map_one, π.ρ.map_one, one_apply_eq_self, Units.val_one, one_smul]))
      map_mul' := fun a b => Units.ext (hinj _ _ (by
        rw [Units.val_mk0, ← hc, Units.val_mul, Units.val_mk0, Units.val_mk0, mul_smul, ← hc,
          ← hc, map_mul, map_mul, mul_apply_eq_comp])) }
  exact ⟨ω, fun a w => hc a w⟩

end Central

section Extend

/-- **Extension of characters along a homomorphism.** Let $m : P \to G$ be a homomorphism of commutative groups, and let $f$ be a character of $P$ that is trivial on the kernel of $m$. Then $f = \xi \circ m$ for a character $\xi$ of $G$. -/
theorem exists_char_comp_eq {P G : Type*} [CommGroup P] [CommGroup G] (m : P →* G)
    (f : P →* ℂˣ) (h : m.ker ≤ f.ker) : ∃ ξ : G →* ℂˣ, ξ.comp m = f := by
  let f' : m.range →* ℂˣ := (QuotientGroup.lift m.ker f h).comp
    (QuotientGroup.quotientKerEquivRange m).symm.toMonoidHom
  obtain ⟨ξ, hξ⟩ := exists_extend_char m.range f'
  refine ⟨ξ, MonoidHom.ext fun p => ?_⟩
  have e : (QuotientGroup.quotientKerEquivRange m).symm ⟨m p, p, rfl⟩ = (p : P ⧸ m.ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [MonoidHom.comp_apply, show m p = ((⟨m p, p, rfl⟩ : m.range) : G) from rfl, hξ]
  change QuotientGroup.lift m.ker f h ((QuotientGroup.quotientKerEquivRange m).symm _) = f p
  rw [e, QuotientGroup.lift_mk]

end Extend

section Char

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- A scalar matrix of $U^0_K$ lies in $GL_2(\mathcal{O}_K)$. -/
theorem scalarGL_mem_maxCompact {z : Kˣ} (hz : z ∈ unitFilt K 0) : scalarGL K 2 z ∈ maxCompact K := by
  have h1 : valuation K (z : K) ≤ 1 := mem_integer_of_mem_unitFilt_zero hz
  have h2 : valuation K ((z⁻¹ : Kˣ) : K) ≤ 1 := inv_mem_integer_of_mem_unitFilt_zero hz
  refine ⟨fun i j => ?_, fun i j => ?_⟩ <;> rcases eq_or_ne i j with rfl | hij
  · simpa [scalarGL] using h1
  · simp [scalarGL, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij]
  · rw [← map_inv]
    simpa [scalarGL] using h2
  · rw [← map_inv]
    simp [scalarGL, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij]

variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
  [Algebra.IsSeparable K L]

omit [Algebra.IsSeparable K L] in
/-- For unramified $L / K$, an element of $K^\times$ whose image lies in $U^0_L$ lies in $U^0_K$. -/
theorem mem_unitFilt_zero_of_inclUnits (hu : IsUnramifiedExt K L) {z : Kˣ}
    (hz : inclUnits K L z ∈ unitFilt L 0) : z ∈ unitFilt K 0 := by
  rw [mem_unitFilt_zero_iff] at hz ⊢
  rw [← hu]
  exact hz

variable [Fintype 𝓀[K]] [Fintype 𝓀[L]]

/-- **A regular reduction does not factor through the norm.** Let $L / K$ be unramified and let $\xi$ be a character of $L^\times$ whose restriction to $U^0_L$ is $\theta(\bar u)$ for a regular character $\theta$ of $k_L^\times$. Then $\xi|_{U^0_L}$ does not factor through the norm, since otherwise $\theta$ would be fixed by the Frobenius. -/
theorem not_factor_of_isRegular (hu : IsUnramifiedExt K L) (θ : 𝓀[L]ˣ →* ℂˣ)
    (hθ : FiniteGL2.IsRegular 𝓀[K] θ) (ξ : Lˣ →* ℂˣ)
    (hξu : ∀ u : unitFilt L 0, ξ u = θ (residueUnits u)) :
    ¬ ∃ φ : Kˣ →* ℂˣ, ∀ u ∈ unitFilt L 0, ξ u = φ (normUnits K L u) := by
  rintro ⟨φ, hφ⟩
  have hN : ∀ u, normUnits K L (galConjUnits K L u) = normUnits K L u := fun u => by
    rw [← MonoidHom.comp_apply, normUnits_comp_galConjUnits]
  have key : θ = θ.comp (Units.map
      ((residueAlgEquiv (galConj K L) : 𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]) : 𝓀[L] →* 𝓀[L])) := by
    refine MonoidHom.ext fun y => ?_
    obtain ⟨u, rfl⟩ := residueUnits_surjective y
    have hm1 : galConjUnits K L u ∈ unitFilt L 0 := galConjUnits_mem_unitFilt_zero u.2
    have hres : Units.map ((residueAlgEquiv (galConj K L) : 𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]) : 𝓀[L] →* 𝓀[L])
        (residueUnits u) = residueUnits ⟨galConjUnits K L u, hm1⟩ := Units.ext rfl
    have e2 : θ (Units.map ((residueAlgEquiv (galConj K L) : 𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]) :
        𝓀[L] →* 𝓀[L]) (residueUnits u)) = ξ (galConjUnits K L u) := by
      rw [hres]
      exact (hξu ⟨_, hm1⟩).symm
    refine ((hξu u).symm.trans ?_).trans e2.symm
    rw [hφ _ u.2, hφ _ hm1, hN]
  have hfr : residueAlgEquiv (galConj K L) = FiniteGL2.frob 𝓀[K] 𝓀[L] :=
    residueAlgEquiv_galConj (finrank_residueField_eq_two L hu)
  apply hθ
  rw [hfr] at key
  exact key

/-- **Characters of level zero with given reduction and restriction.** Let $L / K$ be unramified. Let $\theta$ be a regular character of $k_L^\times$, and let $\omega$ be a character of $K^\times$ with $\omega(z) = \theta(\bar z)$ for $z \in U^0_K$. Then there is a character $\xi$ of $L^\times$, minimal of level zero, with reduction $\theta$ and with $\xi|_{K^\times} = \omega$. The character $(z, u) \mapsto \omega(z) \theta(\bar u)$ of $K^\times \times U^0_L$ is trivial on the kernel of the product map to $L^\times$, so it extends. -/
theorem exists_isLevelZeroMinimal (hu : IsUnramifiedExt K L) (θ : 𝓀[L]ˣ →* ℂˣ)
    (hθ : FiniteGL2.IsRegular 𝓀[K] θ) (ω : Kˣ →* ℂˣ)
    (hω : ∀ (z : Kˣ) (hz : z ∈ unitFilt K 0),
      ω z = θ (Units.map (algebraMap 𝓀[K] 𝓀[L] : 𝓀[K] →* 𝓀[L]) (residueUnits ⟨z, hz⟩))) :
    ∃ (ξ : Lˣ →* ℂˣ) (h : IsLevelZeroMinimal ξ), residueChar ξ h.trivial_one = θ ∧
      ξ.comp (Units.map (algebraMap K L).toMonoidHom) = ω := by
  let m : Kˣ × unitFilt L 0 →* Lˣ := (inclUnits K L).coprod (unitFilt L 0).subtype
  let f : Kˣ × unitFilt L 0 →* ℂˣ := ω.coprod (θ.comp residueUnits)
  have hker : m.ker ≤ f.ker := by
    rintro ⟨z, u⟩ hzu
    have hzu' : inclUnits K L z * u = 1 := hzu
    have hm : inclUnits K L z ∈ unitFilt L 0 := by
      rw [eq_inv_of_mul_eq_one_left hzu']
      exact inv_mem u.2
    have hz := mem_unitFilt_zero_of_inclUnits hu hm
    have hu' : u = (⟨inclUnits K L z, hm⟩ : unitFilt L 0)⁻¹ :=
      eq_inv_of_mul_eq_one_right (Subtype.ext hzu')
    change ω z * θ (residueUnits u) = 1
    rw [hω z hz, hu', map_inv, map_inv, ← residueUnits_inclUnits hz, mul_inv_cancel]
  obtain ⟨ξ, hξ⟩ := exists_char_comp_eq m f hker
  have hξu : ∀ u : unitFilt L 0, ξ u = θ (residueUnits u) := fun u => by
    have := DFunLike.congr_fun hξ (1, u)
    simp only [m, f, MonoidHom.comp_apply, MonoidHom.coprod_apply, map_one, one_mul] at this
    exact this
  have hξz : ∀ z : Kˣ, ξ (inclUnits K L z) = ω z := fun z => by
    have := DFunLike.congr_fun hξ (z, 1)
    simp only [m, f, MonoidHom.comp_apply, MonoidHom.coprod_apply, map_one, mul_one] at this
    exact this
  have h1 : unitFilt L 1 ≤ ξ.ker := fun x hx => by
    have hx0 : x ∈ unitFilt L 0 := unitFilt_anti (Nat.zero_le 1) hx
    rw [MonoidHom.mem_ker, show x = ((⟨x, hx0⟩ : unitFilt L 0) : Lˣ) from rfl, hξu,
      (residueUnits_eq_one_iff _).2 hx, map_one]
  have hres : residueChar ξ h1 = θ := by
    refine MonoidHom.ext fun y => ?_
    obtain ⟨u, rfl⟩ := residueUnits_surjective y
    rw [residueChar_residueUnits, hξu]
  refine ⟨ξ, ⟨h1, ?_⟩, hres, MonoidHom.ext fun z => ?_⟩
  swap
  · rw [MonoidHom.comp_apply, show Units.map (algebraMap K L).toMonoidHom z = inclUnits K L z from
      Units.ext rfl]
    exact hξz z
  exact not_factor_of_isRegular hu θ hθ ξ hξu

end Char

section Equiv

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {π : SmoothRep (GL (Fin 2) K)}

/-- The inclusion of a subrepresentation of $V^{K_1}$ into $V$. -/
noncomputable def subrepIncl (a : Subrepresentation (levelZeroFixedRep π)) :
    a.toSubmodule →ₗ[ℂ] π.V :=
  (levelZeroFixed π).subtype ∘ₗ a.toSubmodule.subtype

/-- The inclusion of a subrepresentation of $V^{K_1}$ is injective. -/
theorem subrepIncl_injective (a : Subrepresentation (levelZeroFixedRep π)) :
    Function.Injective (subrepIncl a) :=
  Subtype.val_injective.comp Subtype.val_injective

/-- The inclusion of a subrepresentation of $V^{K_1}$ carries the action of $\bar k$ to the action of $k \in GL_2(\mathcal{O}_K)$. -/
theorem ρ_subrepIncl (a : Subrepresentation (levelZeroFixedRep π)) (k : maxCompact K)
    (v : a.toSubmodule) :
    π.ρ k (subrepIncl a v) = subrepIncl a (a.toRepresentation (redGL K k) v) :=
  (levelZeroFixedRep_redGL π k v).symm

variable {W : Type u} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (GL (Fin 2) 𝓀[K]) W}

/-- The linear map $W \to V$ given by an isomorphism of $\sigma$ with a subrepresentation of $V^{K_1}$. -/
noncomputable def equivIncl (a : Subrepresentation (levelZeroFixedRep π))
    (e : σ.Equiv a.toRepresentation) : W →ₗ[ℂ] π.V :=
  subrepIncl a ∘ₗ e.toLinearEquiv.toLinearMap

/-- The map `equivIncl` is injective. -/
theorem equivIncl_injective (a : Subrepresentation (levelZeroFixedRep π))
    (e : σ.Equiv a.toRepresentation) : Function.Injective (equivIncl a e) :=
  (subrepIncl_injective a).comp e.toLinearEquiv.injective

/-- The map `equivIncl` carries the action of $\bar k$ to the action of $k \in GL_2(\mathcal{O}_K)$. -/
theorem ρ_equivIncl (a : Subrepresentation (levelZeroFixedRep π)) (e : σ.Equiv a.toRepresentation)
    (k : maxCompact K) (w : W) :
    π.ρ k (equivIncl a e w) = equivIncl a e (σ (redGL K k) w) := by
  change π.ρ k (subrepIncl a (e.toIntertwiningMap w)) = subrepIncl a (e.toIntertwiningMap _)
  rw [ρ_subrepIncl, e.toIntertwiningMap.isIntertwining]

end Equiv

section Central2

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
variable [Fintype 𝓀[K]] [DecidableEq 𝓀[K]] [Fintype 𝓀[L]] [DecidableEq 𝓀[L]]
  [Fact (Module.finrank 𝓀[K] 𝓀[L] = 2)]
variable {π : SmoothRep (GL (Fin 2) K)}

/-- **The central character on $U^0_K$.** Let $\pi$ have central character $\omega$, and let $V^{K_1}$ contain a copy of the cuspidal representation of a regular character $\theta$. Then $\omega(z) = \theta(\bar z)$ for $z \in U^0_K$, since the scalar $\bar z$ acts on the copy by $\theta(\bar z)$. -/
theorem central_eq_of_equiv {θ : 𝓀[L]ˣ →* ℂˣ} (hθ : FiniteGL2.IsRegular 𝓀[K] θ)
    (a : Subrepresentation (levelZeroFixedRep π))
    (e : (FiniteGL2.cuspidalRep θ hθ).Equiv a.toRepresentation) {ω : Kˣ →* ℂˣ}
    (hω : π.HasCentralChar ω) (z : Kˣ) (hz : z ∈ unitFilt K 0) :
    ω z = θ (Units.map (algebraMap 𝓀[K] 𝓀[L] : 𝓀[K] →* 𝓀[L]) (residueUnits ⟨z, hz⟩)) := by
  obtain ⟨w, hw⟩ := exists_ne (0 : 𝓀[K]ˣ → ℂ)
  have hk := scalarGL_mem_maxCompact hz
  have h1 := ρ_equivIncl a e ⟨_, hk⟩ w
  rw [redGL_scalarGL, FiniteGL2.cuspidalRep_scalar] at h1
  change π.ρ (scalarGL K 2 z) _ = _ at h1
  rw [hω z, LinearMap.smul_apply, one_apply_eq_self, map_smul] at h1
  have hT : equivIncl a e w ≠ 0 := fun h0 =>
    hw (equivIncl_injective a e (h0.trans (map_zero _).symm))
  exact Units.ext (smul_left_injective ℂ hT h1)

end Central2

section Iso

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
  [Algebra.IsSeparable K L]
variable [Fintype 𝓀[K]] [DecidableEq 𝓀[K]] [Fintype 𝓀[L]] [DecidableEq 𝓀[L]]
  [Fact (Module.finrank 𝓀[K] 𝓀[L] = 2)]

/-- A cuspidal representation $\rho_\theta$ with $\theta$ the reduction of $\xi$ is a copy of the representation `levelZeroCusp` of $\xi$. -/
theorem nonempty_equiv_levelZeroCusp (hu : IsUnramifiedExt K L) {ξ : Lˣ →* ℂˣ}
    (h : IsLevelZeroMinimal ξ) {θ : 𝓀[L]ˣ →* ℂˣ} (hθ : FiniteGL2.IsRegular 𝓀[K] θ)
    (hres : residueChar ξ h.trivial_one = θ) {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (GL (Fin 2) 𝓀[K]) W} (e : (FiniteGL2.cuspidalRep θ hθ).Equiv ρ) :
    Nonempty ((levelZeroCusp hu h).Equiv ρ) := by
  subst hres
  exact ⟨e⟩

/-- **Level zero representations from a cuspidal copy.** Let $\pi$ be irreducible with central character $\xi|_{K^\times}$, and let $V^{K_1}$ contain a copy of `levelZeroCusp` of $\xi$. Then $\pi$ is isomorphic to the representation of $\xi$. This is Frobenius reciprocity for the compact induction. -/
theorem levelZeroPairRep_iso_of_equiv (hu : IsUnramifiedExt K L) {ξ : Lˣ →* ℂˣ}
    (h : IsLevelZeroMinimal ξ) {π : SmoothRep (GL (Fin 2) K)} (hπ : π.IsIrreducible)
    (hc : π.HasCentralChar (ξ.comp (Units.map (algebraMap K L).toMonoidHom)))
    (a : Subrepresentation (levelZeroFixedRep π)) (e : (levelZeroCusp hu h).Equiv a.toRepresentation) :
    (levelZeroPairRep hu h).Iso π := by
  have : (levelZeroCusp hu h).IsIrreducible := FiniteGL2.cuspidalRep_isIrreducible _
  refine cIndRep_levelZeroRep_iso (fun w hw => FiniteGL2.cuspidalRep_cuspidal _ w hw) π hπ hc
    (equivIncl a e) (fun h0 => ?_) (fun k w => ρ_equivIncl a e k w)
  obtain ⟨w, hw⟩ := exists_ne (0 : 𝓀[K]ˣ → ℂ)
  exact hw (equivIncl_injective a e ((LinearMap.congr_fun h0 w).trans (map_zero _).symm))

end Iso

section Main

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The twist by a trivial character is isomorphic to the representation. -/
theorem twist_iso_of_eq_one {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (π : SmoothRep G) {θ : G →* ℂˣ} (hθ : IsOpen (θ.ker : Set G)) (h : θ = 1) :
    (π.twist θ hθ).Iso π := by
  subst h
  exact twist_one_iso π hθ

/-- **Pairs of level zero are not covered.** A datum has a minimal character of odd level, hence of level at least $1$. A twist of it is trivial on $U^1_L$, so on $U^{n}_L$ the minimal character factors through the norm, which is impossible. -/
theorem TamePair.not_covered_of_isLevelZero {P : TamePair K} (hP : P.IsLevelZero) :
    ¬ Covered K P := by
  rintro ⟨Q, hQP, ⟨D⟩⟩
  obtain ⟨-, χ', -, hm⟩ := hP.of_iso hQP.symm
  refine D.minimal.not_factor_level ⟨(D.χ * χ')⁻¹, fun u hu => ?_⟩
  have hu1 : u ∈ unitFilt Q.L 1 := unitFilt_anti D.odd.pos hu
  have h1 : twistChar K Q.L Q.ξ χ' u = 1 := hm.trivial_one hu1
  rw [D.eq, twistChar_apply, twistChar_apply, mul_assoc] at h1
  rw [MonoidHom.inv_apply, MonoidHom.mul_apply, eq_inv_of_mul_eq_one_left h1]

/-- **Exhaustion at level zero** (Bushnell and Henniart, The local Langlands conjecture for GL(2), 14.5 and 19.1). Let $2 \ne 0$ in $k_K$, and let $\pi$ be an irreducible supercuspidal representation with $V^{K_1} \ne 0$. Then $\pi$ is isomorphic to the representation of a pair of level zero. -/
theorem exists_isLevelZero_iso (h2 : (2 : 𝓀[K]) ≠ 0) (π : IrrRep (GL (Fin 2) K))
    (hsc : π.1.IsSupercuspidal (scalarGL K 2)) (h0 : levelZeroFixed π.1 ≠ ⊥) :
    ∃ (P : TamePair K) (h : P.IsLevelZero), (P.levelZeroSCRep h).Iso π.1 := by
  have hc := psSupercuspidalJacquet_holds (K := K) π hsc
  have := finiteDimensional_levelZeroFixed π.1 π.2.2
  have : Nontrivial (levelZeroFixed π.1) := Submodule.nontrivial_iff_ne_bot.2 h0
  obtain ⟨a, ha⟩ := exists_isIrreducible_subrep (levelZeroFixedRep π.1)
  obtain ⟨ω, hω⟩ := exists_hasCentralChar π.2.1 h0
  obtain ⟨L, _, _, hu⟩ := exists_isUnramifiedExt K
  let := Fintype.ofFinite 𝓀[K]
  let := Fintype.ofFinite 𝓀[L]
  let := Classical.decEq 𝓀[K]
  let := Classical.decEq 𝓀[L]
  let : Fact (Module.finrank 𝓀[K] 𝓀[L] = 2) := ⟨finrank_residueField_eq_two L hu⟩
  obtain ⟨θ, hθ, ⟨e⟩⟩ := FiniteGL2.exists_equiv_cuspidalRep (k := 𝓀[K]) (l := 𝓀[L])
    a.toRepresentation fun v hv =>
      Subtype.ext (levelZeroFixedRep_cuspidal hc v fun c => congrArg Subtype.val (hv c))
  obtain ⟨ξ, h, hres, hξ⟩ := exists_isLevelZeroMinimal hu θ hθ ω (central_eq_of_equiv hθ a e hω)
  obtain ⟨e'⟩ := nonempty_equiv_levelZeroCusp hu h hθ hres e
  have hc' : π.1.HasCentralChar (ξ.comp (Units.map (algebraMap K L).toMonoidHom)) := hξ ▸ hω
  have hiso : (levelZeroSC hu h).Iso π.1 := levelZeroPairRep_iso_of_equiv hu h π.2.1 hc' a e'
  have hadm : IsAdmissible K L ξ :=
    { smooth := (isSmoothChar_iff_exists_unitFilt_le ξ).2 ⟨1, h.trivial_one⟩
      not_factor := by
        rintro ⟨χ, hχ⟩
        exact h.not_factor ⟨χ, fun u _ => by rw [hχ]; rfl⟩
      unramified_of_factor := fun _ => hu }
  let P : TamePair K := ⟨L, ξ, hadm⟩
  have hm : IsLevelZeroMinimal (twistChar K L ξ 1) := by
    rw [twistChar_one]
    exact h
  have hP : P.IsLevelZero := ⟨hu, 1, isSmoothChar_one', hm⟩
  refine ⟨P, hP, (TamePair.levelZeroSCRep_iso h2 hP isSmoothChar_one' hm).trans ?_⟩
  refine (twist_iso_of_eq_one _ _ (MonoidHom.ext fun g => ?_)).trans ?_
  · rw [detChar, MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.one_apply, inv_one,
      MonoidHom.one_apply]
  · rw [levelZeroSC_congr hu (twistChar_one ξ) hm h]
    exact hiso

end Main

end LocalGL2

end Langlands
