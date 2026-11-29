/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.CIndRep
import Langlands.Smooth.CuspidalCoefficients

/-!
# Frobenius reciprocity and level zero types

Let $J$ be an open subgroup of a topological group $G$ and $\Lambda$ a representation of $J$ on $W$ with open kernel. This file proves Frobenius reciprocity for $c\text{-}\mathrm{Ind}_J^G \Lambda$ in the form used for exhaustion: an irreducible $\pi$ that contains $\Lambda$ is isomorphic to $c\text{-}\mathrm{Ind}_J^G \Lambda$, when the latter is irreducible. It then treats the level zero types of $GL_2(K)$, on the group $J_0 = K^\times GL_2(\mathcal{O}_K)$.

## Main definitions

* `Langlands.cIndRepLift`: the $G$-map $f \mapsto \sum_{x \in J \backslash G} \pi(x)^{-1} T(f(x))$ from $c\text{-}\mathrm{Ind}_J^G \Lambda$ to $\pi$ given by a $J$-map $T : W \to V$.
* `Langlands.LocalGL2.levelZeroJ`: the subgroup $K^\times GL_2(\mathcal{O}_K)$.

## Main results

* `Langlands.cIndRepLift_ρ`: the map `cIndRepLift` intertwines the actions.
* `Langlands.cIndRep_iso_of_hom`: **Frobenius reciprocity.** If $c\text{-}\mathrm{Ind}_J^G \Lambda$ and $\pi$ are irreducible and there is a nonzero $J$-map $\Lambda \to \pi$, then they are isomorphic.
* `Langlands.IntertwinesRep.mul_mul`: intertwining only depends on the double coset $J g J$.
* `Langlands.LocalGL2.mem_of_intertwinesRep_levelZero`: let $J$ contain $GL_2(\mathcal{O}_K)$ and the centre, and let $\Lambda$ be trivial on the $n(b)$ with $v(b) < 1$, with no nonzero vector fixed by all $n(b)$ with $v(b) \le 1$. Then each element that intertwines $\Lambda$ lies in $J$.
* `Langlands.LocalGL2.isIrreducible_isSupercuspidal_cIndRep_levelZero`: for such a finite-dimensional irreducible $\Lambda$ of $J_0$, the representation $c\text{-}\mathrm{Ind}_{J_0}^{GL_2(K)} \Lambda$ is irreducible and supercuspidal.

## Proof

For Frobenius reciprocity, the term $\pi(x)^{-1} T(f(x))$ only depends on the coset $J x$, and it vanishes outside finitely many cosets, so the sum is a finite sum over $J \backslash G$. Reindexing by $x \mapsto x g^{-1}$ shows that the map is a $G$-map. It sends the function supported on $J$ with value $w$ at $1$ to $T(w)$, so it is nonzero. Its kernel is a proper stable subspace of an irreducible representation, so it is $0$. Its image is a nonzero stable subspace of $\pi$, so it is everything.

For level zero, write $g = k_1 \, \mathrm{diag}(a, d) \, k_2$ by the Cartan decomposition, and divide by the central element $d$. If $s = a/d$ is a unit, then $g \in J$. If $v(s) > 1$, an intertwining operator $T$ for $\mathrm{diag}(s, 1)$ satisfies $T = T \Lambda(n(s^{-1} b)) = \Lambda(n(b)) T$ for $v(b) \le 1$, so the image of $T$ is fixed by these $n(b)$, and $T = 0$. If $v(s) < 1$, the Weyl element turns $\mathrm{diag}(s, 1)$ into $\mathrm{diag}(1, s)$, which is $\mathrm{diag}(s^{-1}, 1)$ times a central element.

## Still open

* The inflation of a cuspidal representation of $GL_2(k_K)$ to $J_0$, and the check that it satisfies the hypotheses of `Langlands.LocalGL2.isIrreducible_isSupercuspidal_cIndRep_levelZero`.
* The converse direction of Frobenius reciprocity, and the use of it for exhaustion (Bushnell and Henniart, 15.5 and 15.8).

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Grundlehren 335, Springer, 2006, §11 and chapter 4.
-/

universe u w

namespace Langlands

open SmoothRep

section Frobenius

variable {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {J : Subgroup G} {W : Type w} [AddCommGroup W] [Module ℂ W] {Λ : Representation ℂ J W}
variable {π : SmoothRep G}

open SmoothRep

/-- The term $\pi(x)^{-1} T(f(x))$ of the Frobenius map of a linear map $T : W \to V$. -/
def cIndRepLiftTerm (T : W →ₗ[ℂ] π.V) (f : (cIndRep J Λ).V) (x : G) : π.V :=
  π.ρ x⁻¹ (T (cIndRep.toFun f x))

/-- For a $J$-map $T$, the term $\pi(x)^{-1} T(f(x))$ only depends on the coset $J x$. -/
theorem cIndRepLiftTerm_mul_left (T : W →ₗ[ℂ] π.V) (hT : ∀ (j : J) w, π.ρ j (T w) = T (Λ j w))
    (f : (cIndRep J Λ).V) (j : J) (x : G) :
    cIndRepLiftTerm T f (j * x) = cIndRepLiftTerm T f x := by
  rw [cIndRepLiftTerm, cIndRepLiftTerm, cIndRep.toFun_mul_left, ← hT, mul_inv_rev, map_mul,
    mul_apply_eq_comp, Representation.inv_self_apply]

/-- The term of the Frobenius map is invariant under right equivalence. -/
theorem cIndRepLiftTerm_eq_of_rel (T : W →ₗ[ℂ] π.V) (hT : ∀ (j : J) w, π.ρ j (T w) = T (Λ j w))
    (f : (cIndRep J Λ).V) {x y : G} (h : QuotientGroup.rightRel J x y) :
    cIndRepLiftTerm T f x = cIndRepLiftTerm T f y := by
  have h' := QuotientGroup.rightRel_apply.1 h
  have e : y = (⟨y * x⁻¹, h'⟩ : J) * x := by simp
  rw [e, cIndRepLiftTerm_mul_left T hT]

/-- The term of the Frobenius map on the right cosets $J \backslash G$. -/
def cIndRepLiftQ (T : W →ₗ[ℂ] π.V) (hT : ∀ (j : J) w, π.ρ j (T w) = T (Λ j w))
    (f : (cIndRep J Λ).V) : Quotient (QuotientGroup.rightRel J) → π.V :=
  Quotient.lift (cIndRepLiftTerm T f) fun _ _ h => cIndRepLiftTerm_eq_of_rel T hT f h

/-- The value of `cIndRepLiftQ` on the coset $J x$. -/
theorem cIndRepLiftQ_mk (T : W →ₗ[ℂ] π.V) (hT : ∀ (j : J) w, π.ρ j (T w) = T (Λ j w))
    (f : (cIndRep J Λ).V) (x : G) :
    cIndRepLiftQ T hT f (Quotient.mk _ x) = cIndRepLiftTerm T f x :=
  rfl

/-- The term of the Frobenius map has finite support on $J \backslash G$. -/
theorem cIndRepLiftQ_support_finite (T : W →ₗ[ℂ] π.V) (hT : ∀ (j : J) w, π.ρ j (T w) = T (Λ j w))
    (f : (cIndRep J Λ).V) : (Function.support (cIndRepLiftQ T hT f)).Finite := by
  classical
  obtain ⟨S, hS⟩ := (show cIndRepSpace J Λ from f).2.2.2
  refine (S.finite_toSet.image fun s => (Quotient.mk _ s : Quotient (QuotientGroup.rightRel J))).subset ?_
  intro q hq
  induction q using Quotient.inductionOn with
  | h x =>
  have hx : cIndRep.toFun f x ≠ 0 := by
    intro h0
    apply hq
    rw [cIndRepLiftQ_mk, cIndRepLiftTerm, h0, map_zero, map_zero]
  obtain ⟨s, hs, hxs⟩ := hS x hx
  exact ⟨s, hs, Quotient.sound (QuotientGroup.rightRel_apply.2 hxs)⟩

/-- **The Frobenius map.** A $J$-map $T : W \to V$ to the restriction of $\pi$ gives the $G$-map $f \mapsto \sum_{x \in J \backslash G} \pi(x)^{-1} T(f(x))$ from $c\text{-}\mathrm{Ind}_J^G \Lambda$ to $\pi$. -/
noncomputable def cIndRepLift (T : W →ₗ[ℂ] π.V) (hT : ∀ (j : J) w, π.ρ j (T w) = T (Λ j w)) :
    (cIndRep J Λ).V →ₗ[ℂ] π.V where
  toFun f := ∑ᶠ q, cIndRepLiftQ T hT f q
  map_add' f f' := by
    rw [← finsum_add_distrib (cIndRepLiftQ_support_finite T hT f)
      (cIndRepLiftQ_support_finite T hT f')]
    refine finsum_congr fun q => ?_
    induction q using Quotient.inductionOn with
    | h x => simp only [cIndRepLiftQ_mk, cIndRepLiftTerm, cIndRep.toFun_add, map_add]
  map_smul' c f := by
    rw [RingHom.id_apply, smul_finsum' c (cIndRepLiftQ_support_finite T hT f)]
    refine finsum_congr fun q => ?_
    induction q using Quotient.inductionOn with
    | h x => simp only [cIndRepLiftQ_mk, cIndRepLiftTerm, cIndRep.toFun_smul, map_smul]

/-- The Frobenius map is the finite sum over $J \backslash G$. -/
theorem cIndRepLift_apply (T : W →ₗ[ℂ] π.V) (hT : ∀ (j : J) w, π.ρ j (T w) = T (Λ j w))
    (f : (cIndRep J Λ).V) : cIndRepLift T hT f = ∑ᶠ q, cIndRepLiftQ T hT f q :=
  rfl

/-- Right multiplication by $g$ as a bijection of $J \backslash G$. -/
def rightCosetMulRight (g : G) :
    Quotient (QuotientGroup.rightRel J) ≃ Quotient (QuotientGroup.rightRel J) where
  toFun := Quotient.map (· * g) fun x y h => QuotientGroup.rightRel_apply.2 (by
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.1 h)
  invFun := Quotient.map (· * g⁻¹) fun x y h => QuotientGroup.rightRel_apply.2 (by
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.1 h)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h x => simp [Quotient.map_mk]
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h x => simp [Quotient.map_mk]

/-- The Frobenius map intertwines the actions. -/
theorem cIndRepLift_ρ (T : W →ₗ[ℂ] π.V) (hT : ∀ (j : J) w, π.ρ j (T w) = T (Λ j w))
    (g : G) (f : (cIndRep J Λ).V) :
    cIndRepLift T hT ((cIndRep J Λ).ρ g f) = π.ρ g (cIndRepLift T hT f) := by
  have hm : π.ρ g (∑ᶠ q, cIndRepLiftQ T hT f q) = ∑ᶠ q, π.ρ g (cIndRepLiftQ T hT f q) :=
    (π.ρ g).toAddMonoidHom.map_finsum (cIndRepLiftQ_support_finite T hT f)
  rw [cIndRepLift_apply, cIndRepLift_apply, hm,
    ← finsum_comp_equiv (rightCosetMulRight (J := J) g⁻¹)]
  refine finsum_congr fun q => ?_
  induction q using Quotient.inductionOn with
  | h x =>
  change cIndRepLiftTerm T _ (x * g⁻¹) = π.ρ g (cIndRepLiftTerm T f x)
  rw [cIndRepLiftTerm, cIndRepLiftTerm, cIndRep.toFun_ρ, inv_mul_cancel_right, mul_inv_rev, inv_inv,
    map_mul, mul_apply_eq_comp]

/-- The Frobenius map sends `cIndRepBasic w` to $T(w)$. -/
theorem cIndRepLift_cIndRepBasic (hJ : IsOpen (J : Set G)) (hΛ : IsOpen (Λ.ker : Set J))
    (T : W →ₗ[ℂ] π.V) (hT : ∀ (j : J) w, π.ρ j (T w) = T (Λ j w)) (w : W) :
    cIndRepLift T hT (cIndRepBasic J Λ hJ hΛ w) = T w := by
  classical
  rw [cIndRepLift_apply, finsum_eq_single _ (Quotient.mk _ 1) fun q hq => ?_]
  · rw [cIndRepLiftQ_mk, cIndRepLiftTerm, cIndRep.toFun_cIndRepBasic,
      cIndRepBasicFun_of_mem J Λ w J.one_mem, inv_one, map_one]
    exact congrArg T (LinearMap.congr_fun (map_one Λ) w)
  · induction q using Quotient.inductionOn with
    | h x =>
    have hx : x ∉ J := fun hx => hq (Quotient.sound (QuotientGroup.rightRel_apply.2
      (by simpa using hx)))
    rw [cIndRepLiftQ_mk, cIndRepLiftTerm, cIndRep.toFun_cIndRepBasic,
      cIndRepBasicFun_of_not_mem J Λ w hx, map_zero, map_zero]

/-- **Frobenius reciprocity.** Let $J$ be an open subgroup and $\Lambda$ a representation of $J$ with open kernel such that $c\text{-}\mathrm{Ind}_J^G \Lambda$ is irreducible. If an irreducible smooth representation $\pi$ admits a nonzero $J$-map $\Lambda \to \pi$, then $\pi \cong c\text{-}\mathrm{Ind}_J^G \Lambda$. -/
theorem cIndRep_iso_of_hom (hJ : IsOpen (J : Set G)) (hΛ : IsOpen (Λ.ker : Set J))
    (hind : (cIndRep J Λ).IsIrreducible) (hπ : π.IsIrreducible)
    (T : W →ₗ[ℂ] π.V) (hT0 : T ≠ 0) (hT : ∀ (j : J) w, π.ρ j (T w) = T (Λ j w)) :
    (cIndRep J Λ).Iso π := by
  set Φ := cIndRepLift T hT with hΦ
  obtain ⟨w, hw⟩ : ∃ w, T w ≠ 0 := by
    by_contra h
    push Not at h
    exact hT0 (LinearMap.ext h)
  have hΦw : Φ (cIndRepBasic J Λ hJ hΛ w) ≠ 0 := by
    rw [hΦ, cIndRepLift_cIndRepBasic]
    exact hw
  have hker : LinearMap.ker Φ = ⊥ := by
    refine (hind.2 _ fun g f hf => ?_).resolve_right fun h => hΦw ?_
    · change Φ _ = 0
      rw [hΦ, cIndRepLift_ρ, ← hΦ, LinearMap.mem_ker.1 hf, map_zero]
    · exact LinearMap.mem_ker.1 (h ▸ Submodule.mem_top)
  have hrange : LinearMap.range Φ = ⊤ := by
    refine (hπ.2 _ ?_).resolve_left fun h => hΦw ?_
    · rintro g _ ⟨f, rfl⟩
      exact ⟨(cIndRep J Λ).ρ g f, by rw [hΦ, cIndRepLift_ρ]⟩
    · exact (Submodule.mem_bot ℂ).1 (h ▸ LinearMap.mem_range_self Φ _)
  exact ⟨LinearEquiv.ofBijective Φ
    (And.intro (LinearMap.ker_eq_bot.1 hker) (LinearMap.range_eq_top.1 hrange)),
    fun g f => cIndRepLift_ρ T hT g f⟩

end Frobenius

section Double

variable {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {J : Subgroup G} {W : Type w} [AddCommGroup W] [Module ℂ W] {Λ : Representation ℂ J W}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Intertwining only depends on the double coset $J g J$: if $g$ intertwines $\Lambda$, then so does $j_1 g j_2$ for $j_1, j_2 \in J$. -/
theorem IntertwinesRep.mul_mul {g : G} (hg : IntertwinesRep J Λ g) (j₁ j₂ : J) :
    IntertwinesRep J Λ (j₁ * g * j₂) := by
  obtain ⟨T, hT0, hT⟩ := hg
  have hm : ∀ (a b : J) (v : W), Λ a (Λ b v) = Λ (a * b) v := fun a b v => by
    rw [map_mul, mul_apply_eq_comp]
  refine ⟨Λ j₁ ∘ₗ T ∘ₗ Λ j₂, fun h0 => hT0 (LinearMap.ext fun w => ?_), fun x hx => ?_⟩
  · have e := LinearMap.congr_fun h0 (Λ j₂⁻¹ w)
    simp only [LinearMap.comp_apply, Representation.self_inv_apply, LinearMap.zero_apply] at e
    simpa using congrArg (Λ j₁⁻¹) e
  · set y : J := j₂ * x * j₂⁻¹ with hy
    have hyJ : g * (y : G) * g⁻¹ ∈ J := by
      have e : g * (y : G) * g⁻¹ =
          (j₁ : G)⁻¹ * ((j₁ * g * j₂) * x * (j₁ * g * j₂)⁻¹) * j₁ := by
        rw [hy]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        group
      rw [e]
      exact J.mul_mem (J.mul_mem (J.inv_mem j₁.2) hx) j₁.2
    have e1 := LinearMap.congr_fun (hT y hyJ)
    have exy : j₂ * x = y * j₂ := by rw [hy]; group
    have eJ : j₁ * (⟨g * y * g⁻¹, hyJ⟩ : J) = ⟨(j₁ * g * j₂) * x * (j₁ * g * j₂)⁻¹, hx⟩ * j₁ := by
      refine Subtype.ext ?_
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hy]
      group
    refine LinearMap.ext fun w => ?_
    simp only [LinearMap.comp_apply]
    calc Λ j₁ (T (Λ j₂ (Λ x w))) = Λ j₁ (T (Λ y (Λ j₂ w))) := by rw [hm, hm, exy]
      _ = Λ j₁ (Λ ⟨g * y * g⁻¹, hyJ⟩ (T (Λ j₂ w))) := by
        rw [← LinearMap.comp_apply T, e1]
        rfl
      _ = _ := by rw [hm, hm, eJ]

end Double

end Langlands

namespace Langlands.LocalGL2

open GL2 ValuativeRel SmoothRep

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Conjugation by $\mathrm{diag}(s, 1)$ sends $n(s^{-1} b)$ to $n(b)$. -/
theorem diag_mul_unip_mul_inv (s : Kˣ) (b : K) :
    ((diagTorusHom (s, 1) : torus K) : GL (Fin 2) K) * unip (((s⁻¹ : Kˣ) : K) * b) *
      ((diagTorusHom (s, 1) : torus K) : GL (Fin 2) K)⁻¹ = unip b := by
  rw [diagTorusHom_mul_unip, mul_assoc, mul_inv_cancel, mul_one]
  congr 1
  simp

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- $\mathrm{diag}(a, d) \cdot d^{-1} = \mathrm{diag}(a d^{-1}, 1)$. -/
theorem diag_mul_scalar_inv (a d : Kˣ) :
    ((diagTorusHom (a, d) : torus K) : GL (Fin 2) K) * scalarGL K 2 d⁻¹ =
      ((diagTorusHom (a * d⁻¹, 1) : torus K) : GL (Fin 2) K) := by
  refine Units.ext ?_
  change !![(a : K), 0; 0, (d : K)] * Matrix.scalar (Fin 2) ((d⁻¹ : Kˣ) : K) =
    !![((a * d⁻¹ : Kˣ) : K), 0; 0, ((1 : Kˣ) : K)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

variable {J : Subgroup (GL (Fin 2) K)} {W : Type u} [AddCommGroup W] [Module ℂ W]
  {Λ : Representation ℂ J W}

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Let $J \supseteq GL_2(\mathcal{O}_K)$ and let $\Lambda$ be trivial on the $n(b)$ with $v(b) < 1$, with no nonzero vector fixed by all $n(b)$ with $v(b) \le 1$. Then $\mathrm{diag}(s, 1)$ with $v(s) > 1$ does not intertwine $\Lambda$. -/
theorem not_intertwinesRep_diag (hK : maxCompact K ≤ J)
    (h1 : ∀ (b : K) (hb : valuation K b < 1), Λ ⟨unip b, hK (unip_mem_maxCompact hb.le)⟩ = 1)
    (hcusp : ∀ w : W, (∀ (b : K) (hb : valuation K b ≤ 1),
      Λ ⟨unip b, hK (unip_mem_maxCompact hb)⟩ w = w) → w = 0)
    {s : Kˣ} (hs : 1 < valuation K (s : K)) :
    ¬ IntertwinesRep J Λ ((diagTorusHom (s, 1) : torus K) : GL (Fin 2) K) := by
  rintro ⟨T, hT0, hT⟩
  refine hT0 (LinearMap.ext fun w => hcusp _ fun b hb => ?_)
  have hv : valuation K (((s⁻¹ : Kˣ) : K) * b) < 1 := by
    rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀]
    calc (valuation K (s : K))⁻¹ * valuation K b ≤ (valuation K (s : K))⁻¹ :=
          mul_le_of_le_one_right' hb
      _ < 1 := inv_lt_one_of_one_lt₀ hs
  have hxJ := hK (unip_mem_maxCompact hv.le)
  have hc : ((diagTorusHom (s, 1) : torus K) : GL (Fin 2) K) * unip (((s⁻¹ : Kˣ) : K) * b) *
      ((diagTorusHom (s, 1) : torus K) : GL (Fin 2) K)⁻¹ ∈ J := by
    rw [diag_mul_unip_mul_inv]
    exact hK (unip_mem_maxCompact hb)
  have e := LinearMap.congr_fun (hT ⟨_, hxJ⟩ hc) w
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1 _ hv, one_apply_eq_self] at e
  have e' : (⟨_, hc⟩ : J) = ⟨unip b, hK (unip_mem_maxCompact hb)⟩ :=
    Subtype.ext (diag_mul_unip_mul_inv s b)
  rw [e'] at e
  exact e.symm

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- **Intertwining of level zero types** (Bushnell and Henniart, The local Langlands conjecture for GL(2), chapter 4, the level zero case). Let $J$ be a subgroup of $GL_2(K)$ that contains $GL_2(\mathcal{O}_K)$ and the centre. Let $\Lambda$ be a representation of $J$ that is trivial on the $n(b)$ with $v(b) < 1$, with no nonzero vector fixed by all $n(b)$ with $v(b) \le 1$. Then each $g$ that intertwines $\Lambda$ lies in $J$. -/
theorem mem_of_intertwinesRep_levelZero (hK : maxCompact K ≤ J) (hZ : (scalarGL K 2).range ≤ J)
    (h1 : ∀ (b : K) (hb : valuation K b < 1), Λ ⟨unip b, hK (unip_mem_maxCompact hb.le)⟩ = 1)
    (hcusp : ∀ w : W, (∀ (b : K) (hb : valuation K b ≤ 1),
      Λ ⟨unip b, hK (unip_mem_maxCompact hb)⟩ w = w) → w = 0)
    (g : GL (Fin 2) K) (hg : IntertwinesRep J Λ g) : g ∈ J := by
  obtain ⟨k₁, hk₁, k₂, hk₂, a, d, rfl⟩ := cartan g
  have hsc : ∀ c : Kˣ, scalarGL K 2 c ∈ J := fun c => hZ ⟨c, rfl⟩
  set t : GL (Fin 2) K := ((diagTorusHom (a * d⁻¹, 1) : torus K) : GL (Fin 2) K) with ht
  have htd : ((diagTorusHom (a, d) : torus K) : GL (Fin 2) K) = t * scalarGL K 2 d := by
    rw [ht, ← diag_mul_scalar_inv, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  have hti : IntertwinesRep J Λ t := by
    have := hg.mul_mul ⟨k₁, hK hk₁⟩⁻¹ (⟨k₂, hK hk₂⟩⁻¹ * ⟨_, hsc d⁻¹⟩)
    convert this using 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [htd, map_inv]
    group
  suffices htJ : t ∈ J by
    rw [htd]
    exact J.mul_mem (J.mul_mem (hK hk₁) (J.mul_mem htJ (hsc d))) (hK hk₂)
  rcases lt_trichotomy (valuation K ((a * d⁻¹ : Kˣ) : K)) 1 with hlt | heq | hgt
  · exfalso
    set s := a * d⁻¹
    have hw := hK (weyl_mem_maxCompact (K := K))
    have := hti.mul_mul ⟨weyl, hw⟩ (⟨weyl, hw⟩ * ⟨_, hsc s⁻¹⟩)
    refine not_intertwinesRep_diag hK h1 hcusp (s := s⁻¹) ?_ (by
      convert this using 1
      simp only [Subgroup.coe_mul]
      rw [← mul_assoc, ht, weyl_mul_diagTorusHom_mul_weyl, diag_mul_scalar_inv, one_mul])
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 s.ne_zero, hlt⟩
  · exact hK (diagTorusHom_mem_maxCompact heq (by simp))
  · exact absurd hti (not_intertwinesRep_diag hK h1 hcusp hgt)


variable (K) in
/-- The subgroup $J_0 = K^\times GL_2(\mathcal{O}_K)$ of $GL_2(K)$, the group of the level zero types. -/
noncomputable def levelZeroJ : Subgroup (GL (Fin 2) K) :=
  (scalarGL K 2).range ⊔ maxCompact K

/-- The subgroup $K^\times GL_2(\mathcal{O}_K)$ is open. -/
theorem isOpen_levelZeroJ : IsOpen (levelZeroJ K : Set (GL (Fin 2) K)) :=
  Subgroup.isOpen_mono le_sup_right isOpen_maxCompact

/-- The subgroup $K^\times GL_2(\mathcal{O}_K)$ is compact modulo the centre. -/
theorem isCompactModCenter_levelZeroJ :
    IsCompactModCenter (levelZeroJ K) (scalarGL K 2).range := by
  refine isCompactModCenter_of_le range_scalarGL_le_center le_sup_right isCompact_maxCompact ?_
  have : ((scalarGL K 2).range.subgroupOf (levelZeroJ K) ⊔
      (maxCompact K).subgroupOf (levelZeroJ K)) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    have : (scalarGL K 2).range.Normal :=
      Subgroup.normal_of_le_center range_scalarGL_le_center
    obtain ⟨z, hz, k, hk, hzk⟩ := Subgroup.mem_sup_of_normal_left.1 x.2
    have e : x = (⟨z, Subgroup.mem_sup_left hz⟩ : levelZeroJ K) * ⟨k, Subgroup.mem_sup_right hk⟩ :=
      Subtype.ext hzk.symm
    rw [e]
    exact Subgroup.mul_mem_sup hz hk
  rw [this]
  infer_instance

/-- **Level zero types** (Bushnell and Henniart, The local Langlands conjecture for GL(2), 11.4 and chapter 4, the level zero case). Let $\Lambda$ be a finite-dimensional irreducible representation of $J_0 = K^\times GL_2(\mathcal{O}_K)$ with open kernel. Assume $\Lambda$ is trivial on the $n(b)$ with $v(b) < 1$ and has no nonzero vector fixed by all $n(b)$ with $v(b) \le 1$, as for the inflation of a cuspidal representation of $GL_2(k_K)$. Then $c\text{-}\mathrm{Ind}_{J_0}^{GL_2(K)} \Lambda$ is irreducible and supercuspidal. -/
theorem isIrreducible_isSupercuspidal_cIndRep_levelZero {W : Type u} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] {Λ : Representation ℂ (levelZeroJ K) W}
    (hΛ : IsOpen (Λ.ker : Set (levelZeroJ K))) [Λ.IsIrreducible]
    (h1 : ∀ (b : K) (hb : valuation K b < 1),
      Λ ⟨unip b, le_sup_right (a := (scalarGL K 2).range) (unip_mem_maxCompact hb.le)⟩ = 1)
    (hcusp : ∀ w : W, (∀ (b : K) (hb : valuation K b ≤ 1),
      Λ ⟨unip b, le_sup_right (a := (scalarGL K 2).range) (unip_mem_maxCompact hb)⟩ w = w) →
        w = 0) :
    (cIndRep (levelZeroJ K) Λ).IsIrreducible ∧
      (cIndRep (levelZeroJ K) Λ).IsSupercuspidal (scalarGL K 2) :=
  isIrreducible_isSupercuspidal_cIndRep isOpen_levelZeroJ hΛ isCompactModCenter_levelZeroJ
    (mem_of_intertwinesRep_levelZero le_sup_right le_sup_left h1 hcusp)

end Langlands.LocalGL2
