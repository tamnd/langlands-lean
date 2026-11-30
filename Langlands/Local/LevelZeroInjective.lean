/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.LevelZeroTypes

/-!
# Intertwining of two representations

Let $J$ be an open subgroup of $G$ and let $\Lambda$, $\Lambda'$ be representations of $J$ with open kernels. An element $g \in G$ intertwines $\Lambda$ with $\Lambda'$ if there is a nonzero linear map $T$ with $T \circ \Lambda(x) = \Lambda'(g x g^{-1}) \circ T$ on $J \cap g^{-1} J g$. If $c\text{-}\mathrm{Ind}_J^G \Lambda \cong c\text{-}\mathrm{Ind}_J^G \Lambda'$, then some $g$ intertwines $\Lambda$ with $\Lambda'$. For the level zero types, each such $g$ lies in $J = K^\times GL_2(\mathcal{O}_K)$, so $\Lambda \cong \Lambda'$ (Bushnell and Henniart, The local Langlands conjecture for GL(2), 11.4 and 20.2, at level zero).

## Main definitions

* `Langlands.IntertwinesRep₂`: an element that intertwines $\Lambda$ with $\Lambda'$.

## Main results

* `Langlands.exists_intertwinesRep₂_of_iso`: isomorphic induced representations give an intertwining element.
* `Langlands.exists_equiv_of_intertwinesRep₂_of_mem`: an intertwining element of $J$ gives $\Lambda \cong \Lambda'$.
* `Langlands.LocalGL2.mem_of_intertwinesRep₂_levelZero`: at level zero, each intertwining element lies in $J$.
* `Langlands.LocalGL2.exists_equiv_of_cIndRep_iso_levelZero`: at level zero, $c\text{-}\mathrm{Ind}_J^G \Lambda \cong c\text{-}\mathrm{Ind}_J^G \Lambda'$ gives $\Lambda \cong \Lambda'$.
-/

namespace Langlands

open SmoothRep

universe u w

section Two

variable {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {J : Subgroup G} {W W' : Type w} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
  [Module ℂ W'] {Λ : Representation ℂ J W} {Λ' : Representation ℂ J W'}

variable (J Λ Λ') in
/-- An element $g \in G$ intertwines $\Lambda$ with $\Lambda'$ if there is a nonzero linear map $T : W \to W'$ with $T \circ \Lambda(x) = \Lambda'(g x g^{-1}) \circ T$ for each $x \in J \cap g^{-1} J g$. For $\Lambda' = \Lambda$ this is `Langlands.IntertwinesRep`. -/
def IntertwinesRep₂ (g : G) : Prop :=
  ∃ T : W →ₗ[ℂ] W', T ≠ 0 ∧
    ∀ (x : J) (h : g * x * g⁻¹ ∈ J), T ∘ₗ Λ x = Λ' ⟨g * x * g⁻¹, h⟩ ∘ₗ T

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Intertwining only depends on the double coset $J g J$: if $g$ intertwines $\Lambda$ with $\Lambda'$, then so does $j_1 g j_2$ for $j_1, j_2 \in J$. -/
theorem IntertwinesRep₂.mul_mul {g : G} (hg : IntertwinesRep₂ J Λ Λ' g) (j₁ j₂ : J) :
    IntertwinesRep₂ J Λ Λ' (j₁ * g * j₂) := by
  obtain ⟨T, hT0, hT⟩ := hg
  have hm : ∀ (a b : J) (v : W), Λ a (Λ b v) = Λ (a * b) v := fun a b v => by
    rw [map_mul, mul_apply_eq_comp]
  have hm' : ∀ (a b : J) (v : W'), Λ' a (Λ' b v) = Λ' (a * b) v := fun a b v => by
    rw [map_mul, mul_apply_eq_comp]
  refine ⟨Λ' j₁ ∘ₗ T ∘ₗ Λ j₂, fun h0 => hT0 (LinearMap.ext fun w => ?_), fun x hx => ?_⟩
  · have e := LinearMap.congr_fun h0 (Λ j₂⁻¹ w)
    simp only [LinearMap.comp_apply, Representation.self_inv_apply, LinearMap.zero_apply] at e
    simpa using congrArg (Λ' j₁⁻¹) e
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
    have eJ : j₁ * (⟨g * y * g⁻¹, hyJ⟩ : J) =
        ⟨(j₁ * g * j₂) * x * (j₁ * g * j₂)⁻¹, hx⟩ * j₁ := by
      refine Subtype.ext ?_
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, hy]
      group
    refine LinearMap.ext fun w => ?_
    simp only [LinearMap.comp_apply]
    calc Λ' j₁ (T (Λ j₂ (Λ x w))) = Λ' j₁ (T (Λ y (Λ j₂ w))) := by rw [hm, hm, exy]
      _ = Λ' j₁ (Λ' ⟨g * y * g⁻¹, hyJ⟩ (T (Λ j₂ w))) := by
        rw [← LinearMap.comp_apply T, e1]
        rfl
      _ = _ := by rw [hm', hm', eJ]

variable (J Λ) in
/-- The vectors `cIndRepBasic`, as a linear map $W \to c\text{-}\mathrm{Ind}_J^G \Lambda$. -/
noncomputable def cIndRepBasicLin (hJ : IsOpen (J : Set G)) (hΛ : IsOpen (Λ.ker : Set J)) :
    W →ₗ[ℂ] (cIndRep J Λ).V where
  toFun := cIndRepBasic J Λ hJ hΛ
  map_add' v v' := cIndRep.ext fun x => by
    rw [cIndRep.toFun_add, cIndRep.toFun_cIndRepBasic, cIndRep.toFun_cIndRepBasic,
      cIndRep.toFun_cIndRepBasic]
    by_cases hx : x ∈ J
    · simp only [cIndRepBasicFun_of_mem J Λ _ hx, map_add]
    · simp only [cIndRepBasicFun_of_not_mem J Λ _ hx, add_zero]
  map_smul' c v := cIndRep.ext fun x => by
    rw [RingHom.id_apply, cIndRep.toFun_smul, cIndRep.toFun_cIndRepBasic,
      cIndRep.toFun_cIndRepBasic]
    by_cases hx : x ∈ J
    · simp only [cIndRepBasicFun_of_mem J Λ _ hx, map_smul]
    · simp only [cIndRepBasicFun_of_not_mem J Λ _ hx, smul_zero]

/-- The value of `cIndRepBasicLin`. -/
theorem cIndRepBasicLin_apply (hJ : IsOpen (J : Set G)) (hΛ : IsOpen (Λ.ker : Set J)) (w : W) :
    cIndRepBasicLin J Λ hJ hΛ w = cIndRepBasic J Λ hJ hΛ w :=
  rfl

/-- **Isomorphic induced representations intertwine.** Let $J$ be an open subgroup and let $\Lambda$, $\Lambda'$ be representations of $J$ with open kernels, with $W \neq 0$. If $c\text{-}\mathrm{Ind}_J^G \Lambda \cong c\text{-}\mathrm{Ind}_J^G \Lambda'$, then some $g \in G$ intertwines $\Lambda$ with $\Lambda'$.

The image of $w \mapsto \mathtt{cIndRepBasic}(w)$ is a nonzero $J$-map $W \to c\text{-}\mathrm{Ind}_J^G \Lambda'$. Its value at a point $g$ where it is nonzero intertwines $\Lambda$ with $\Lambda'$. -/
theorem exists_intertwinesRep₂_of_iso [Nontrivial W] (hJ : IsOpen (J : Set G))
    (hΛ : IsOpen (Λ.ker : Set J)) (h : (cIndRep J Λ).Iso (cIndRep J Λ')) :
    ∃ g, IntertwinesRep₂ J Λ Λ' g := by
  obtain ⟨e, he⟩ := h
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hb : cIndRepBasic J Λ hJ hΛ w ≠ 0 := fun h0 => hw (by
    have h1 := congrArg (fun f => cIndRep.toFun f 1) h0
    simp only [cIndRep.toFun_cIndRepBasic, cIndRepBasicFun_of_mem J Λ w J.one_mem] at h1
    exact (LinearMap.congr_fun (map_one Λ) w).symm.trans h1)
  obtain ⟨g, hg⟩ : ∃ g, cIndRep.toFun (e (cIndRepBasic J Λ hJ hΛ w)) g ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hb (e.map_eq_zero_iff.1 (cIndRep.ext fun x => hc x))
  refine ⟨g, cIndRep.eval J Λ' g ∘ₗ e.toLinearMap ∘ₗ cIndRepBasicLin J Λ hJ hΛ,
    fun h0 => hg (LinearMap.congr_fun h0 w), fun x hx => LinearMap.ext fun v => ?_⟩
  simp only [LinearMap.comp_apply, cIndRepBasicLin_apply, LinearEquiv.coe_coe,
    cIndRep.eval_apply]
  rw [← ρ_cIndRepBasic_of_mem, he, cIndRep.toFun_ρ, ← cIndRep.toFun_mul_left]
  congr 1
  group

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **The Schur lemma for two representations.** Let $\Lambda$ and $\Lambda'$ be irreducible. If an element $g \in J$ intertwines $\Lambda$ with $\Lambda'$, then $\Lambda \cong \Lambda'$. -/
theorem exists_equiv_of_intertwinesRep₂_of_mem [Λ.IsIrreducible] [Λ'.IsIrreducible] {g : G}
    (hgJ : g ∈ J) (hg : IntertwinesRep₂ J Λ Λ' g) :
    ∃ e : W ≃ₗ[ℂ] W', ∀ (j : J) w, e (Λ j w) = Λ' j (e w) := by
  obtain ⟨T, hT0, hT⟩ := hg
  set g' : J := ⟨g, hgJ⟩
  set S : W →ₗ[ℂ] W' := Λ' g'⁻¹ ∘ₗ T with hS
  have hSe : ∀ (j : J) w, S (Λ j w) = Λ' j (S w) := fun j w => by
    have h := LinearMap.congr_fun (hT j (J.mul_mem (J.mul_mem hgJ j.2) (J.inv_mem hgJ))) w
    simp only [LinearMap.comp_apply] at h
    have e : (⟨g * j * g⁻¹, J.mul_mem (J.mul_mem hgJ j.2) (J.inv_mem hgJ)⟩ : J) =
        g' * j * g'⁻¹ := rfl
    rw [hS, LinearMap.comp_apply, h, e, LinearMap.comp_apply, ← mul_apply_eq_comp,
      ← map_mul, ← mul_apply_eq_comp, ← map_mul]
    congr 2
    group
  have hS0 : S ≠ 0 := fun h0 => hT0 (LinearMap.ext fun w => by
    have h := LinearMap.congr_fun h0 w
    simp only [hS, LinearMap.comp_apply, LinearMap.zero_apply] at h
    simpa using congrArg (Λ' g') h)
  have hker : LinearMap.ker S = ⊥ := by
    refine (eq_bot_or_eq_top_of_isIrreducible (Λ := Λ) _ fun j v hv => ?_).resolve_right
      fun h => hS0 (LinearMap.ext fun w => LinearMap.mem_ker.1 (h ▸ Submodule.mem_top))
    simp only [Submodule.mem_comap, LinearMap.mem_ker] at hv ⊢
    rw [hSe, hv, map_zero]
  have hrange : LinearMap.range S = ⊤ := by
    refine (eq_bot_or_eq_top_of_isIrreducible (Λ := Λ') _ ?_).resolve_left fun h => hS0 ?_
    · rintro j _ ⟨v, rfl⟩
      exact ⟨Λ j v, hSe j v⟩
    · exact LinearMap.ext fun w => (Submodule.mem_bot ℂ).1 (h ▸ LinearMap.mem_range_self S w)
  exact ⟨LinearEquiv.ofBijective S
    ⟨LinearMap.ker_eq_bot.1 hker, LinearMap.range_eq_top.1 hrange⟩, hSe⟩

end Two

end Langlands

namespace Langlands.LocalGL2

open GL2 ValuativeRel SmoothRep

universe u

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {J : Subgroup (GL (Fin 2) K)} {W W' : Type u} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup W'] [Module ℂ W'] {Λ : Representation ℂ J W} {Λ' : Representation ℂ J W'}

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Let $J \supseteq GL_2(\mathcal{O}_K)$. Let $\Lambda$ be trivial on the $n(b)$ with $v(b) < 1$, and let $\Lambda'$ have no nonzero vector fixed by all $n(b)$ with $v(b) \le 1$. Then $\mathrm{diag}(s, 1)$ with $v(s) > 1$ does not intertwine $\Lambda$ with $\Lambda'$. -/
theorem not_intertwinesRep₂_diag (hK : maxCompact K ≤ J)
    (h1 : ∀ (b : K) (hb : valuation K b < 1), Λ ⟨unip b, hK (unip_mem_maxCompact hb.le)⟩ = 1)
    (hcusp : ∀ w : W', (∀ (b : K) (hb : valuation K b ≤ 1),
      Λ' ⟨unip b, hK (unip_mem_maxCompact hb)⟩ w = w) → w = 0)
    {s : Kˣ} (hs : 1 < valuation K (s : K)) :
    ¬ IntertwinesRep₂ J Λ Λ' ((diagTorusHom (s, 1) : torus K) : GL (Fin 2) K) := by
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
/-- **Intertwining of two level zero types** (Bushnell and Henniart, The local Langlands conjecture for GL(2), chapter 4, the level zero case). Let $J$ be a subgroup of $GL_2(K)$ that contains $GL_2(\mathcal{O}_K)$ and the centre. Let $\Lambda$ be trivial on the $n(b)$ with $v(b) < 1$, and let $\Lambda'$ have no nonzero vector fixed by all $n(b)$ with $v(b) \le 1$. Then each $g$ that intertwines $\Lambda$ with $\Lambda'$ lies in $J$. -/
theorem mem_of_intertwinesRep₂_levelZero (hK : maxCompact K ≤ J)
    (hZ : (scalarGL K 2).range ≤ J)
    (h1 : ∀ (b : K) (hb : valuation K b < 1), Λ ⟨unip b, hK (unip_mem_maxCompact hb.le)⟩ = 1)
    (hcusp : ∀ w : W', (∀ (b : K) (hb : valuation K b ≤ 1),
      Λ' ⟨unip b, hK (unip_mem_maxCompact hb)⟩ w = w) → w = 0)
    (g : GL (Fin 2) K) (hg : IntertwinesRep₂ J Λ Λ' g) : g ∈ J := by
  obtain ⟨k₁, hk₁, k₂, hk₂, a, d, rfl⟩ := cartan g
  have hsc : ∀ c : Kˣ, scalarGL K 2 c ∈ J := fun c => hZ ⟨c, rfl⟩
  set t : GL (Fin 2) K := ((diagTorusHom (a * d⁻¹, 1) : torus K) : GL (Fin 2) K) with ht
  have htd : ((diagTorusHom (a, d) : torus K) : GL (Fin 2) K) = t * scalarGL K 2 d := by
    rw [ht, ← diag_mul_scalar_inv, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  have hti : IntertwinesRep₂ J Λ Λ' t := by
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
    refine not_intertwinesRep₂_diag hK h1 hcusp (s := s⁻¹) ?_ (by
      convert this using 1
      simp only [Subgroup.coe_mul]
      rw [← mul_assoc, ht, weyl_mul_diagTorusHom_mul_weyl, diag_mul_scalar_inv, one_mul])
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact one_lt_inv_iff₀.2 ⟨(Valuation.pos_iff _).2 s.ne_zero, hlt⟩
  · exact hK (diagTorusHom_mem_maxCompact heq (by simp))
  · exact absurd hti (not_intertwinesRep₂_diag hK h1 hcusp hgt)

/-- **Isomorphic level zero induced representations** (Bushnell and Henniart, The local Langlands conjecture for GL(2), 11.4 and 20.2, at level zero). Let $\Lambda$ and $\Lambda'$ be irreducible representations of $J_0 = K^\times GL_2(\mathcal{O}_K)$ with open kernels. Let $\Lambda$ be trivial on the $n(b)$ with $v(b) < 1$, and let $\Lambda'$ have no nonzero vector fixed by all $n(b)$ with $v(b) \le 1$. If $c\text{-}\mathrm{Ind}_{J_0}^{GL_2(K)} \Lambda \cong c\text{-}\mathrm{Ind}_{J_0}^{GL_2(K)} \Lambda'$, then $\Lambda \cong \Lambda'$. -/
theorem exists_equiv_of_cIndRep_iso_levelZero {Λ : Representation ℂ (levelZeroJ K) W}
    {Λ' : Representation ℂ (levelZeroJ K) W'} [Λ.IsIrreducible] [Λ'.IsIrreducible]
    (hΛ : IsOpen (Λ.ker : Set (levelZeroJ K)))
    (h1 : ∀ (b : K) (hb : valuation K b < 1),
      Λ ⟨unip b, le_sup_right (a := (scalarGL K 2).range) (unip_mem_maxCompact hb.le)⟩ = 1)
    (hcusp : ∀ w : W', (∀ (b : K) (hb : valuation K b ≤ 1),
      Λ' ⟨unip b, le_sup_right (a := (scalarGL K 2).range) (unip_mem_maxCompact hb)⟩ w = w) →
        w = 0)
    (h : (cIndRep (levelZeroJ K) Λ).Iso (cIndRep (levelZeroJ K) Λ')) :
    ∃ e : W ≃ₗ[ℂ] W', ∀ (j : levelZeroJ K) w, e (Λ j w) = Λ' j (e w) := by
  have := nontrivial_of_isIrreducible Λ
  obtain ⟨g, hg⟩ := exists_intertwinesRep₂_of_iso isOpen_levelZeroJ hΛ h
  exact exists_equiv_of_intertwinesRep₂_of_mem
    (mem_of_intertwinesRep₂_levelZero le_sup_right le_sup_left h1 hcusp g hg) hg

end Langlands.LocalGL2
