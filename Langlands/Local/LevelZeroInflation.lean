/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.LevelZeroTypes

/-!
# Level zero supercuspidals from cuspidal representations of $GL_2(k_K)$

Let $\sigma$ be an irreducible representation of $GL_2(k_K)$, where $k_K$ is the residue field of $K$, and suppose $\sigma$ is cuspidal: no nonzero vector is fixed by the upper unipotent group. This file inflates $\sigma$ to $GL_2(\mathcal{O}_K)$ along the reduction map, extends it to $J_0 = K^\times GL_2(\mathcal{O}_K)$ by a compatible central character, and proves that the compact induction to $GL_2(K)$ is irreducible and supercuspidal.

## Main definitions

* `Langlands.centralExt`: the extension $\iota(z) k \mapsto \omega(z) \sigma(k)$ of a representation $\sigma$ of $H$ to $\iota(Z_0) H$, for $\iota$ with central image and a character $\omega$ that agrees with $\sigma$ on $\iota(Z_0) \cap H$.
* `Langlands.LocalGL2.redGL`: reduction modulo $\mathfrak{p}_K$, the homomorphism $GL_2(\mathcal{O}_K) \to GL_2(k_K)$.
* `Langlands.LocalGL2.levelZeroRep`: the representation of $J_0$ built from $\sigma$ and $\omega$.

## Main results

* `Langlands.isIrreducible_centralExt`, `Langlands.isOpen_ker_centralExt`: the extension keeps irreducibility and open kernels.
* `Langlands.LocalGL2.redGL_surjective`: the reduction is surjective.
* `Langlands.LocalGL2.redGL_eq_one_of_mem_congruence`: the reduction is trivial on the principal congruence subgroup.
* `Langlands.LocalGL2.isIrreducible_isSupercuspidal_cIndRep_levelZeroRep`: **level zero supercuspidals.** The compact induction of `levelZeroRep σ ω hω` is irreducible and supercuspidal.

## Proof

Each element of $\iota(Z_0) H$ is $\iota(z) k$, and two such forms of one element differ by an element $\iota(z)$ of $H$, on which $\sigma$ is the scalar $\omega(z)$. So the extension is well defined, and it is a homomorphism since $\iota(z)$ is central. Its stable subspaces are those of $\sigma$, since the scalars preserve every subspace.

The reduction of $n(b)$ is $n(\bar b)$, which is $1$ when $v(b) < 1$. Since the reduction is surjective, the inflation of $\sigma$ is irreducible, and $n(\bar b)$ runs over the whole unipotent group of $GL_2(k_K)$ as $b$ runs over $\mathcal{O}_K$. These are the hypotheses of `Langlands.LocalGL2.isIrreducible_isSupercuspidal_cIndRep_levelZero`.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Grundlehren 335, Springer, 2006, §11 and §14.
-/

universe u w

namespace Langlands

section CentralExt

variable {G : Type w} [Group G] {Z₀ : Type*} [Group Z₀] (ι : Z₀ →* G)
variable {H : Subgroup G} {W : Type w} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ H W)
  (ω : Z₀ →* ℂˣ)

omit [Module ℂ W] in
/-- Each element of $\iota(Z_0) H$ is $\iota(z) k$ with $k \in H$. -/
theorem exists_mul_of_mem_sup_range (hι : ι.range ≤ Subgroup.center G) {x : G} (hx : x ∈ ι.range ⊔ H) :
    ∃ z : Z₀, ∃ k ∈ H, x = ι z * k := by
  have : ι.range.Normal := Subgroup.normal_of_le_center hι
  obtain ⟨y, ⟨z, rfl⟩, k, hk, e⟩ := Subgroup.mem_sup_of_normal_left.1 hx
  exact ⟨z, k, hk, e.symm⟩

variable {ι σ ω} in
/-- The value $\omega(z) \sigma(k)$ does not depend on the factorization $\iota(z) k$. -/
theorem smul_eq_smul_of_mul_eq
    (hω : ∀ (z : Z₀) (hz : ι z ∈ H), σ ⟨ι z, hz⟩ = (ω z : ℂ) • 1) {z z' : Z₀} {k k' : G}
    (hk : k ∈ H) (hk' : k' ∈ H) (e : ι z * k = ι z' * k') :
    (ω z : ℂ) • σ ⟨k, hk⟩ = (ω z' : ℂ) • σ ⟨k', hk'⟩ := by
  have e1 : ι (z'⁻¹ * z) = k' * k⁻¹ := by
    rw [map_mul, map_inv]
    calc (ι z')⁻¹ * ι z = (ι z')⁻¹ * (ι z * k) * k⁻¹ := by group
      _ = k' * k⁻¹ := by rw [e]; group
  have hm : ι (z'⁻¹ * z) ∈ H := by rw [e1]; exact H.mul_mem hk' (H.inv_mem hk)
  have e2 : (⟨k', hk'⟩ : H) = ⟨ι (z'⁻¹ * z), hm⟩ * ⟨k, hk⟩ :=
    Subtype.ext (by simp [e1])
  rw [e2, map_mul, hω, smul_mul_assoc, one_mul, smul_smul, ← Units.val_mul, ← map_mul,
    mul_inv_cancel_left]

/-- The function underlying `Langlands.centralExt`. -/
noncomputable def centralExtFun (hι : ι.range ≤ Subgroup.center G) (x : (ι.range ⊔ H : Subgroup G)) : W →ₗ[ℂ] W :=
  (ω (exists_mul_of_mem_sup_range ι hι x.2).choose : ℂ) •
    σ ⟨_, (exists_mul_of_mem_sup_range ι hι x.2).choose_spec.choose_spec.1⟩

variable {ι σ ω} in
/-- The value of `Langlands.centralExtFun` on $\iota(z) k$. -/
theorem centralExtFun_eq (hι : ι.range ≤ Subgroup.center G)
    (hω : ∀ (z : Z₀) (hz : ι z ∈ H), σ ⟨ι z, hz⟩ = (ω z : ℂ) • 1)
    (x : (ι.range ⊔ H : Subgroup G)) {z : Z₀} {k : G} (hk : k ∈ H) (e : (x : G) = ι z * k) :
    centralExtFun ι σ ω hι x = (ω z : ℂ) • σ ⟨k, hk⟩ := by
  exact smul_eq_smul_of_mul_eq hω _ hk
    ((exists_mul_of_mem_sup_range ι hι x.2).choose_spec.choose_spec.2.symm.trans e)

/-- **Extension by a central character.** Let $\iota : Z_0 \to G$ have central image, let $\sigma$ be a representation of a subgroup $H$, and let $\omega$ be a character of $Z_0$ with $\sigma(\iota(z)) = \omega(z)$ when $\iota(z) \in H$. Then $\iota(z) k \mapsto \omega(z) \sigma(k)$ is a representation of $\iota(Z_0) H$. -/
noncomputable def centralExt (hι : ι.range ≤ Subgroup.center G)
    (hω : ∀ (z : Z₀) (hz : ι z ∈ H), σ ⟨ι z, hz⟩ = (ω z : ℂ) • 1) :
    Representation ℂ (ι.range ⊔ H : Subgroup G) W where
  toFun := centralExtFun ι σ ω hι
  map_one' := by
    rw [centralExtFun_eq hι hω 1 (z := 1) H.one_mem (by simp)]
    simp only [map_one, Units.val_one, one_smul]
    exact map_one σ
  map_mul' x y := by
    obtain ⟨z, k, hk, hx⟩ := exists_mul_of_mem_sup_range ι hι x.2
    obtain ⟨z', k', hk', hy⟩ := exists_mul_of_mem_sup_range ι hι y.2
    have hc : k * ι z' = ι z' * k := Subgroup.mem_center_iff.1 (hι ⟨z', rfl⟩) k
    have hxy : ((x * y : (ι.range ⊔ H : Subgroup G)) : G) = ι (z * z') * (k * k') := by
      rw [Subgroup.coe_mul, hx, hy, map_mul, mul_assoc, ← mul_assoc k, hc]
      group
    rw [centralExtFun_eq hι hω _ (H.mul_mem hk hk') hxy, centralExtFun_eq hι hω x hk hx,
      centralExtFun_eq hι hω y hk' hy, smul_mul_smul_comm, ← Units.val_mul, ← map_mul, ← map_mul]
    rfl

variable {ι σ ω}
variable (hι : ι.range ≤ Subgroup.center G)
variable (hω : ∀ (z : Z₀) (hz : ι z ∈ H), σ ⟨ι z, hz⟩ = (ω z : ℂ) • 1)

/-- The value of `Langlands.centralExt` on $\iota(z) k$. -/
theorem centralExt_apply (x : (ι.range ⊔ H : Subgroup G)) {z : Z₀} {k : G} (hk : k ∈ H)
    (e : (x : G) = ι z * k) : centralExt ι σ ω hι hω x = (ω z : ℂ) • σ ⟨k, hk⟩ :=
  centralExtFun_eq hι hω x hk e

/-- On $H$, the representation `Langlands.centralExt` is $\sigma$. -/
theorem centralExt_of_mem (k : H) :
    centralExt ι σ ω hι hω ⟨k, Subgroup.mem_sup_right k.2⟩ = σ k := by
  rw [centralExt_apply hι hω _ k.2 (by simp : (k : G) = ι 1 * k)]
  simp

/-- The extension of an irreducible representation is irreducible: its stable subspaces are those of $\sigma$. -/
theorem isIrreducible_centralExt [σ.IsIrreducible] : (centralExt ι σ ω hι hω).IsIrreducible := by
  let e : Subrepresentation (centralExt ι σ ω hι hω) ≃o Subrepresentation σ :=
    { toFun := fun S => ⟨S.toSubmodule, fun k v hv => by
        rw [← centralExt_of_mem hι hω k]
        exact S.apply_mem_toSubmodule _ hv⟩
      invFun := fun S => ⟨S.toSubmodule, fun x v hv => by
        obtain ⟨z, k, hk, e⟩ := exists_mul_of_mem_sup_range ι hι x.2
        rw [centralExt_apply hι hω x hk e, LinearMap.smul_apply]
        exact S.toSubmodule.smul_mem _ (S.apply_mem_toSubmodule _ hv)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder

/-- If $H$ is open and $\sigma$ has open kernel, the extension has open kernel. -/
theorem isOpen_ker_centralExt [TopologicalSpace G] [IsTopologicalGroup G]
    (hH : IsOpen (H : Set G)) (hσ : IsOpen (σ.ker : Set H)) :
    IsOpen ((centralExt ι σ ω hι hω).ker : Set (ι.range ⊔ H : Subgroup G)) := by
  set U : Subgroup (ι.range ⊔ H : Subgroup G) := (σ.ker.map H.subtype).subgroupOf _
  refine Subgroup.isOpen_mono (H₁ := U) ?_ ?_
  · intro x hx
    obtain ⟨k, hk, e⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 hx)
    have ex : x = ⟨k, Subgroup.mem_sup_right k.2⟩ := Subtype.ext e.symm
    rw [MonoidHom.mem_ker, ex, centralExt_of_mem hι hω k]
    exact hk
  · have ho : IsOpen (Subtype.val '' (σ.ker : Set H)) := hH.isOpenMap_subtype_val _ hσ
    have : (U : Set (ι.range ⊔ H : Subgroup G)) = Subtype.val ⁻¹' (Subtype.val '' (σ.ker : Set H)) := by
      ext x
      simp [U, Subgroup.mem_subgroupOf]
    rw [this]
    exact ho.preimage continuous_subtype_val

end CentralExt

end Langlands

namespace Langlands.LocalGL2

open GL2 ValuativeRel SmoothRep

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

section Reduction

variable (K)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The matrix over $\mathcal{O}_K$ of an element of $GL_2(\mathcal{O}_K)$. -/
def toIntMat (g : maxCompact K) : Matrix (Fin 2) (Fin 2) 𝒪[K] :=
  fun i j => ⟨(g : GL (Fin 2) K).1 i j, g.2.1 i j⟩

variable {K}

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The entries of `toIntMat`. -/
theorem toIntMat_apply (g : maxCompact K) (i j : Fin 2) :
    ((toIntMat K g i j : 𝒪[K]) : K) = (g : GL (Fin 2) K).1 i j :=
  rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The matrix of $1$ is $1$. -/
theorem toIntMat_one : toIntMat K 1 = 1 := by
  ext i j
  rw [toIntMat_apply]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The matrix of a product is the product of the matrices. -/
theorem toIntMat_mul (g h : maxCompact K) : toIntMat K (g * h) = toIntMat K g * toIntMat K h := by
  ext i j
  simp [toIntMat_apply, Matrix.mul_apply, Fin.sum_univ_two]

variable (K) in
omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The isomorphism of $GL_2(\mathcal{O}_K) \le GL_2(K)$ with the group of invertible matrices over $\mathcal{O}_K$, as a homomorphism. -/
def toGLInt : maxCompact K →* GL (Fin 2) 𝒪[K] where
  toFun g := ⟨toIntMat K g, toIntMat K g⁻¹, by rw [← toIntMat_mul, mul_inv_cancel, toIntMat_one],
    by rw [← toIntMat_mul, inv_mul_cancel, toIntMat_one]⟩
  map_one' := Units.ext toIntMat_one
  map_mul' g h := Units.ext (toIntMat_mul g h)

variable (K) in
/-- **Reduction modulo $\mathfrak{p}_K$**, the homomorphism $GL_2(\mathcal{O}_K) \to GL_2(k_K)$. -/
noncomputable def redGL : maxCompact K →* GL (Fin 2) 𝓀[K] :=
  (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪[K])).comp (toGLInt K)

/-- The entries of the reduction. -/
theorem redGL_apply (g : maxCompact K) (i j : Fin 2) :
    (redGL K g).1 i j = IsLocalRing.residue 𝒪[K] (toIntMat K g i j) :=
  rfl

/-- The reduction of $n(b)$ is $n(\bar b)$. -/
theorem redGL_unip {b : K} (hb : valuation K b ≤ 1) :
    redGL K ⟨unip b, unip_mem_maxCompact hb⟩ = unip (IsLocalRing.residue 𝒪[K] ⟨b, hb⟩) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [redGL_apply]
  fin_cases i <;> fin_cases j
  · change IsLocalRing.residue 𝒪[K] (1 : 𝒪[K]) = 1
    exact map_one _
  · rfl
  · change IsLocalRing.residue 𝒪[K] (0 : 𝒪[K]) = 0
    exact map_zero _
  · change IsLocalRing.residue 𝒪[K] (1 : 𝒪[K]) = 1
    exact map_one _

/-- An element of $\mathcal{O}_K$ of valuation less than $1$ has residue $0$. -/
theorem residue_eq_zero_of_lt {b : K} (hb : valuation K b < 1) :
    IsLocalRing.residue 𝒪[K] ⟨b, hb.le⟩ = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.2 hb

/-- The reduction of $n(b)$ with $v(b) < 1$ is $1$. -/
theorem redGL_unip_of_lt {b : K} (hb : valuation K b < 1) :
    redGL K ⟨unip b, unip_mem_maxCompact hb.le⟩ = 1 := by
  rw [redGL_unip hb.le, residue_eq_zero_of_lt hb, unip_zero]

/-- The reduction is surjective: a lift of the entries has a unit determinant. -/
theorem redGL_surjective : Function.Surjective (redGL K) := by
  intro A
  choose M hM using fun i j => IsLocalRing.residue_surjective (R := 𝒪[K]) (A.1 i j)
  have hMA : (IsLocalRing.residue 𝒪[K]).mapMatrix (Matrix.of M) = A.1 := Matrix.ext fun i j => hM i j
  have hdet : IsUnit (Matrix.of M).det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, hMA]
    exact (Matrix.isUnit_iff_isUnit_det _).1 A.isUnit |>.ne_zero
  set u : GL (Fin 2) 𝒪[K] := ((Matrix.isUnit_iff_isUnit_det _).2 hdet).unit
  set g : GL (Fin 2) K := Matrix.GeneralLinearGroup.map (𝒪[K].subtype) u
  have hg : g ∈ maxCompact K := ⟨fun i j => (u.1 i j).2, fun i j => (u⁻¹.1 i j).2⟩
  refine ⟨⟨g, hg⟩, Units.ext (Matrix.ext fun i j => ?_)⟩
  rw [redGL_apply]
  have : toIntMat K ⟨g, hg⟩ i j = M i j := rfl
  rw [this, hM]

/-- The kernel of the reduction contains the principal congruence subgroup. -/
theorem redGL_eq_one_of_mem_congruence {g : GL (Fin 2) K} (hg : g ∈ congruence K 1 one_ne_zero le_rfl) :
    redGL K ⟨g, congruence_one_le_maxCompact hg⟩ = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  have hd : IsSmallMatrix 1 (g.1 - 1) := hg.1
  rw [redGL_apply, Units.val_one]
  by_cases h : i = j
  · subst h
    have key : IsLocalRing.residue 𝒪[K] (toIntMat K ⟨g, congruence_one_le_maxCompact hg⟩ i i - 1) = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        Valuation.Integer.not_isUnit_iff_valuation_lt_one]
      simpa [Matrix.sub_apply, toIntMat_apply] using hd i i
    rw [map_sub, map_one, sub_eq_zero] at key
    rw [key, Matrix.one_apply_eq]
  · have hv : valuation K ((g : GL (Fin 2) K).1 i j) < 1 := by
      simpa [Matrix.sub_apply, Matrix.one_apply_ne h] using hd i j
    rw [Matrix.one_apply_ne h]
    exact residue_eq_zero_of_lt hv

end Reduction

section Inflation

variable {W : Type u} [AddCommGroup W] [Module ℂ W]

/-- The inflation of a representation $\sigma$ of $GL_2(k_K)$ to $GL_2(\mathcal{O}_K)$, extended to $K^\times GL_2(\mathcal{O}_K)$ by a character $\omega$ of $K^\times$ that agrees with $\sigma$ on the integral scalars. -/
noncomputable def levelZeroRep (σ : Representation ℂ (GL (Fin 2) 𝓀[K]) W) (ω : Kˣ →* ℂˣ)
    (hω : ∀ (z : Kˣ) (hz : scalarGL K 2 z ∈ maxCompact K),
      σ (redGL K ⟨scalarGL K 2 z, hz⟩) = (ω z : ℂ) • 1) :
    Representation ℂ (levelZeroJ K) W :=
  centralExt (scalarGL K 2) (σ.comp (redGL K)) ω range_scalarGL_le_center hω

variable {σ : Representation ℂ (GL (Fin 2) 𝓀[K]) W} {ω : Kˣ →* ℂˣ}
  {hω : ∀ (z : Kˣ) (hz : scalarGL K 2 z ∈ maxCompact K),
    σ (redGL K ⟨scalarGL K 2 z, hz⟩) = (ω z : ℂ) • 1}

/-- On $GL_2(\mathcal{O}_K)$ the representation `levelZeroRep` is $\sigma$ composed with reduction. -/
theorem levelZeroRep_of_mem (k : maxCompact K) :
    levelZeroRep σ ω hω ⟨k, le_sup_right (a := (scalarGL K 2).range) k.2⟩ = σ (redGL K k) :=
  centralExt_of_mem range_scalarGL_le_center hω k

/-- The inflation of an irreducible representation is irreducible. -/
theorem isIrreducible_levelZeroRep [σ.IsIrreducible] : (levelZeroRep σ ω hω).IsIrreducible := by
  have : Representation.IsIrreducible (σ.comp (redGL K)) := by
    let e : Subrepresentation (σ.comp (redGL K)) ≃o Subrepresentation σ :=
      { toFun := fun S => ⟨S.toSubmodule, fun h v hv => by
          obtain ⟨g, rfl⟩ := redGL_surjective h
          exact S.apply_mem_toSubmodule g hv⟩
        invFun := fun S => ⟨S.toSubmodule, fun g v hv => S.apply_mem_toSubmodule (redGL K g) hv⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact e.isSimpleOrder
  exact isIrreducible_centralExt range_scalarGL_le_center hω

/-- The inflation has open kernel: it contains the principal congruence subgroup. -/
theorem isOpen_ker_levelZeroRep : IsOpen ((levelZeroRep σ ω hω).ker : Set (levelZeroJ K)) := by
  refine isOpen_ker_centralExt range_scalarGL_le_center hω isOpen_maxCompact ?_
  set U : Subgroup (maxCompact K) := (congruence K 1 one_ne_zero le_rfl).subgroupOf (maxCompact K)
  refine Subgroup.isOpen_mono (H₁ := U) ?_ ?_
  · intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    have e : x = ⟨x.1, congruence_one_le_maxCompact (Subgroup.mem_subgroupOf.1 hx)⟩ := rfl
    rw [e, redGL_eq_one_of_mem_congruence (Subgroup.mem_subgroupOf.1 hx), map_one]
  · exact (isOpen_congruence _ _ _).preimage continuous_subtype_val

/-- **Level zero supercuspidals.** Let $\sigma$ be an irreducible cuspidal representation of $GL_2(k_K)$: no nonzero vector is fixed by the upper unipotent group. Inflate it to $GL_2(\mathcal{O}_K)$ and extend it to $K^\times GL_2(\mathcal{O}_K)$ by a compatible central character $\omega$. Then the compact induction to $GL_2(K)$ is irreducible and supercuspidal. -/
theorem isIrreducible_isSupercuspidal_cIndRep_levelZeroRep [FiniteDimensional ℂ W]
    [σ.IsIrreducible] (hcusp : ∀ w : W, (∀ c : 𝓀[K], σ (unip c) w = w) → w = 0) :
    (cIndRep (levelZeroJ K) (levelZeroRep σ ω hω)).IsIrreducible ∧
      (cIndRep (levelZeroJ K) (levelZeroRep σ ω hω)).IsSupercuspidal (scalarGL K 2) := by
  have : (levelZeroRep σ ω hω).IsIrreducible := isIrreducible_levelZeroRep
  refine isIrreducible_isSupercuspidal_cIndRep_levelZero isOpen_ker_levelZeroRep ?_ ?_
  · intro b hb
    rw [levelZeroRep_of_mem ⟨unip b, unip_mem_maxCompact hb.le⟩, redGL_unip_of_lt hb, map_one]
  · intro w hw
    refine hcusp w fun c => ?_
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective c
    have := hw x.1 x.2
    rwa [levelZeroRep_of_mem ⟨unip x.1, unip_mem_maxCompact x.2⟩, redGL_unip x.2] at this

end Inflation

end Langlands.LocalGL2
