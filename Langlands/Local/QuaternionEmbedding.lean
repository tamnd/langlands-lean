/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.QuaternionMatching
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Quadratic extensions in a quaternion algebra and matching

Let $D$ be a division algebra of dimension $4$ over a field $K$. The file `Langlands.Local.QuaternionMatching` shows that each $d \in D^\times$ of degree $2$ matches an element of $GL_2(K)$. This file treats the converse: a regular elliptic $g \in GL_2(K)$ matches some $d \in D^\times$ exactly when the quadratic field $K[X]/(\chi_g)$ embeds in $D$, and this holds when that field splits $D$. Over a nonarchimedean local field each quadratic extension splits the quaternion division algebra. This local input is the one named hypothesis `Langlands.LocalQuaternionSplitting`.

## Main definitions

* `Langlands.Quaternion.orbitMap`: for a $K$-algebra map $\rho : D \to M_2(L)$ and $v \in L^2$, the $K$-linear map $d \mapsto \rho(d) v$.
* `Langlands.Quaternion.embedding`: the $K$-algebra map $L \to D$ built from $\rho : D \to M_2(L)$ when $[L : K] = 2$.
* `Langlands.LocalQuaternionSplitting`: the hypothesis that each separable quadratic extension $L$ of a nonarchimedean local field $K$ splits the quaternion division algebra $D$ over $K$, that is $L \otimes_K D \cong M_2(L)$.

## Main results

* `Langlands.Quaternion.nonempty_algHom_of_algEquiv`: let $D$ be a division algebra of dimension $4$ over $K$ and $L / K$ a field extension of degree $2$. If $L \otimes_K D \cong M_2(L)$ as $L$-algebras, then $L$ embeds in $D$ as a $K$-algebra.
* `Langlands.isMatching_iff_minpoly_eq`: if the characteristic polynomial $\chi_g$ of $g$ is irreducible, then $g$ matches $d$ exactly when the minimal polynomial of $d$ is $\chi_g$.
* `Langlands.exists_isMatching_iff_nonempty_algHom`: such a $g$ matches some $d \in D^\times$ exactly when $K[X]/(\chi_g)$ embeds in $D$.
* `Langlands.exists_isMatching_of_splits`: over any field, if each separable quadratic extension of $K$ splits $D$, then each regular elliptic $g$ matches some $d \in D^\times$.
* `Langlands.exists_algHom_of_localQuaternionSplitting`: under `LocalQuaternionSplitting`, each separable quadratic extension of a nonarchimedean local field $K$ embeds in the quaternion division algebra over $K$.
* `Langlands.exists_isMatching_of_isRegularElliptic`: under `LocalQuaternionSplitting`, each regular elliptic $g \in GL_2(K)$ matches some $d \in D^\times$.

## Proof notes

Let $\rho : D \to M_2(L)$ be a $K$-algebra map and $v = (1, 0)$. The $K$-linear map $d \mapsto \rho(d) v$ from $D$ to $L^2$ is injective: if $\rho(d) v = 0$ with $d \ne 0$, then $v = \rho(d^{-1}) \rho(d) v = 0$. Both sides have dimension $4$ over $K$, so it is a bijection $e$. For $\ell \in L$ let $\psi(\ell) = e^{-1}(\ell v)$. Then $\rho(\psi(\ell)) v = \ell v$, and since the scalar $\ell'$ commutes with each matrix, $\rho(\psi(\ell) \psi(\ell')) v = \rho(\psi(\ell)) (\ell' v) = \ell' \ell v$. So $\psi$ is multiplicative, and it is a $K$-algebra map $L \to D$. A splitting $L \otimes_K D \cong M_2(L)$ gives $\rho$ on $1 \otimes D$.

For the matching, if $\chi_g^2$ is the characteristic polynomial of left multiplication by $d$, then by Cayley and Hamilton $\chi_g(d)^2 = 0$, so $\chi_g(d) = 0$ in the division ring $D$. As $\chi_g$ is irreducible and monic, it is the minimal polynomial of $d$. Conversely `Quaternion.charpoly_lmul_eq_minpoly_sq` gives the matching from the minimal polynomial. An embedding $\iota$ of $K[X]/(\chi_g)$ gives $d = \iota(X)$ with minimal polynomial $\chi_g$, and $d \ne 0$ since $\chi_g \ne X$.

## Still open

* `Langlands.LocalQuaternionSplitting` itself. It is the statement $\mathrm{inv}_L(D \otimes_K L) = [L : K] \cdot \mathrm{inv}_K(D) = 2 \cdot \tfrac12 = 0$ of local class field theory. Mathlib has neither the Brauer group of a local field nor the valuation of a local division algebra, so this file does not prove it, not even for an explicit model of $D$ such as the cyclic algebra of the unramified quadratic extension and a uniformizer.
* The converse that an embedded quadratic field splits $D$ (the double centralizer theorem) is not needed here and is not proved.

## References

* J.-P. Serre, Local fields, Graduate Texts in Mathematics 67, Springer, 1979, chapter XIII, section 3, proposition 7 and its corollary.
* R. S. Pierce, Associative algebras, Graduate Texts in Mathematics 88, Springer, 1982, sections 13.3 and 17.10.
* C. J. Bushnell, G. Henniart, The local Langlands conjecture for GL(2), Grundlehren 335, Springer, 2006, section 56.
-/

open Polynomial Module Matrix
open scoped TensorProduct

namespace Langlands.Quaternion

variable {K : Type*} [Field K] {D : Type*} [DivisionRing D] [Algebra K D]
  {L : Type*} [Field L] [Algebra K L]

/-- For a $K$-algebra map $\rho : D \to M_2(L)$ and $v \in L^2$, the $K$-linear map $d \mapsto \rho(d) v$ from $D$ to $L^2$. -/
def orbitMap (ρ : D →ₐ[K] Matrix (Fin 2) (Fin 2) L) (v : Fin 2 → L) :
    D →ₗ[K] (Fin 2 → L) where
  toFun d := ρ d *ᵥ v
  map_add' x y := by rw [map_add, Matrix.add_mulVec]
  map_smul' c x := by rw [map_smul, Matrix.smul_mulVec, RingHom.id_apply]

/-- The value of `orbitMap` at $d$ is $\rho(d) v$. -/
theorem orbitMap_apply (ρ : D →ₐ[K] Matrix (Fin 2) (Fin 2) L) (v : Fin 2 → L) (d : D) :
    orbitMap ρ v d = ρ d *ᵥ v := rfl

/-- If $v \ne 0$, then $d \mapsto \rho(d) v$ is injective: if $\rho(d) v = 0$ with $d \ne 0$, then $v = \rho(d^{-1}) \rho(d) v = 0$. -/
theorem orbitMap_injective (ρ : D →ₐ[K] Matrix (Fin 2) (Fin 2) L) {v : Fin 2 → L}
    (hv : v ≠ 0) : Function.Injective (orbitMap ρ v) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro d hd
  by_contra h
  apply hv
  rw [orbitMap_apply] at hd
  calc v = ρ (d⁻¹ * d) *ᵥ v := by rw [inv_mul_cancel₀ h, map_one, one_mulVec]
    _ = 0 := by rw [map_mul, ← mulVec_mulVec, hd, mulVec_zero]

/-- If $[L : K] = 2$, then $L^2$ has dimension $4$ over $K$. -/
theorem finrank_fin_two_fun (h2 : finrank K L = 2) : finrank K (Fin 2 → L) = 4 := by
  have : FiniteDimensional K L := Module.finite_of_finrank_eq_succ h2
  rw [Module.finrank_pi_fintype]
  simp [h2]

/-- If $D$ has dimension $4$ and $[L : K] = 2$, then $d \mapsto \rho(d) (1, 0)$ is a $K$-linear bijection $D \to L^2$, since it is injective between spaces of the same dimension. -/
noncomputable def orbitEquiv (h4 : finrank K D = 4) (h2 : finrank K L = 2)
    (ρ : D →ₐ[K] Matrix (Fin 2) (Fin 2) L) : D ≃ₗ[K] (Fin 2 → L) :=
  have : FiniteDimensional K D := Module.finite_of_finrank_eq_succ h4
  have : FiniteDimensional K L := Module.finite_of_finrank_eq_succ h2
  LinearEquiv.ofBijective (orbitMap ρ (Pi.single 0 1))
    ⟨orbitMap_injective ρ (by simp), (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [h4, finrank_fin_two_fun h2])).1 (orbitMap_injective ρ (by simp))⟩

/-- The value of `orbitEquiv` at $d$ is $\rho(d) (1, 0)$. -/
theorem orbitEquiv_apply (h4 : finrank K D = 4) (h2 : finrank K L = 2)
    (ρ : D →ₐ[K] Matrix (Fin 2) (Fin 2) L) (d : D) :
    orbitEquiv h4 h2 ρ d = ρ d *ᵥ Pi.single 0 1 := rfl

/-- Let $D$ be a division algebra of dimension $4$ over $K$, $L / K$ an extension of degree $2$ and $\rho : D \to M_2(L)$ a $K$-algebra map. The $K$-algebra map $L \to D$ that sends $\ell$ to the unique $d$ with $\rho(d) (1, 0) = \ell (1, 0)$. -/
noncomputable def embedding (h4 : finrank K D = 4) (h2 : finrank K L = 2)
    (ρ : D →ₐ[K] Matrix (Fin 2) (Fin 2) L) : L →ₐ[K] D :=
  let e := orbitEquiv h4 h2 ρ
  have he : ∀ l : L, ρ (e.symm (l • Pi.single 0 1)) *ᵥ Pi.single 0 1 = l • Pi.single 0 1 :=
    fun l => by rw [← orbitEquiv_apply h4 h2, LinearEquiv.apply_symm_apply]
  { toFun := fun l => e.symm (l • Pi.single 0 1)
    map_one' := by
      rw [one_smul, LinearEquiv.symm_apply_eq, orbitEquiv_apply, map_one, one_mulVec]
    map_mul' := fun l l' => by
      rw [LinearEquiv.symm_apply_eq, orbitEquiv_apply, map_mul, ← mulVec_mulVec, he,
        mulVec_smul, he, smul_smul, mul_comm]
    map_zero' := by rw [zero_smul, map_zero]
    map_add' := fun l l' => by rw [add_smul, map_add]
    commutes' := fun c => by
      rw [LinearEquiv.symm_apply_eq, orbitEquiv_apply, AlgHom.commutes,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mulVec,
        one_mulVec, smul_assoc, one_smul] }

/-- Let $D$ be a division algebra of dimension $4$ over $K$ and $L / K$ a field extension of degree $2$. If $L$ splits $D$, that is $L \otimes_K D \cong M_2(L)$ as $L$-algebras, then $L$ embeds in $D$ as a $K$-algebra. -/
theorem nonempty_algHom_of_algEquiv (h4 : finrank K D = 4) (h2 : finrank K L = 2)
    (φ : (L ⊗[K] D) ≃ₐ[L] Matrix (Fin 2) (Fin 2) L) : Nonempty (L →ₐ[K] D) :=
  ⟨embedding h4 h2 ((φ.toAlgHom.restrictScalars K).comp Algebra.TensorProduct.includeRight)⟩

/-- If $p^2$ is the characteristic polynomial of left multiplication by $d$ on a finite dimensional division algebra $D$, then $p(d) = 0$. By Cayley and Hamilton $p(d)^2 = 0$. -/
theorem aeval_eq_zero_of_sq_eq_charpoly [FiniteDimensional K D] {d : D} {p : K[X]}
    (h : p ^ 2 = LinearMap.charpoly (Algebra.lmul K D d)) : aeval d p = 0 := by
  have h0 := LinearMap.aeval_self_charpoly (Algebra.lmul K D d)
  rw [← h, aeval_algHom_apply] at h0
  have h1 : aeval d p ^ 2 = 0 := by simpa using LinearMap.congr_fun h0 1
  exact (pow_eq_zero_iff two_ne_zero).1 h1

end Langlands.Quaternion

namespace Langlands

open Quaternion

universe u

section General

variable {K : Type u} [Field K] {D : Type u} [DivisionRing D] [Algebra K D] [FiniteDimensional K D]

/-- Let $D$ be a division algebra of dimension $4$ over $K$ and $g \in GL_2(K)$ with irreducible characteristic polynomial $\chi_g$. Then $g$ matches $d \in D^\times$ exactly when the minimal polynomial of $d$ is $\chi_g$. -/
theorem isMatching_iff_minpoly_eq (h4 : finrank K D = 4) {g : GL (Fin 2) K}
    (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) K).charpoly) (d : Dˣ) :
    IsMatching K g d ↔ minpoly K (d : D) = (g : Matrix (Fin 2) (Fin 2) K).charpoly := by
  constructor
  · intro h
    exact (minpoly.eq_of_irreducible_of_monic hg (aeval_eq_zero_of_sq_eq_charpoly h)
      (Matrix.charpoly_monic _)).symm
  · intro h
    have h2 : (minpoly K (d : D)).natDegree = 2 := by
      rw [h, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    change _ ^ 2 = _
    rw [charpoly_lmul_eq_minpoly_sq h4 h2, h]

/-- Let $D$ be a division algebra of dimension $4$ over $K$ and $g \in GL_2(K)$ with irreducible characteristic polynomial $\chi_g$. Then $g$ matches some $d \in D^\times$ exactly when the field $K[X]/(\chi_g)$ embeds in $D$. -/
theorem exists_isMatching_iff_nonempty_algHom (h4 : finrank K D = 4) {g : GL (Fin 2) K}
    (hg : Irreducible (g : Matrix (Fin 2) (Fin 2) K).charpoly) :
    (∃ d : Dˣ, IsMatching K g d) ↔
      Nonempty (AdjoinRoot (g : Matrix (Fin 2) (Fin 2) K).charpoly →ₐ[K] D) := by
  set f := (g : Matrix (Fin 2) (Fin 2) K).charpoly with hf
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨Ideal.Quotient.liftₐ _ (aeval (d : D)) fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, aeval_eq_zero_of_sq_eq_charpoly hd, mul_zero]⟩
  · rintro ⟨ι⟩
    have hroot : aeval (ι (AdjoinRoot.root f)) f = 0 := by
      rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
    have hmin : minpoly K (ι (AdjoinRoot.root f)) = f :=
      (minpoly.eq_of_irreducible_of_monic hg hroot (Matrix.charpoly_monic _)).symm
    have hne : ι (AdjoinRoot.root f) ≠ 0 := by
      intro h0
      rw [h0, minpoly.zero] at hmin
      have := congrArg natDegree hmin
      rw [natDegree_X, hf, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
      omega
    exact ⟨Units.mk0 _ hne, (isMatching_iff_minpoly_eq h4 hg _).2 hmin⟩

/-- If $f$ is monic, irreducible and separable, then the field $K[X]/(f)$ is separable over $K$. -/
theorem isSeparable_adjoinRoot {f : K[X]} [Fact (Irreducible f)] (hm : f.Monic)
    (hs : f.Separable) : Algebra.IsSeparable K (AdjoinRoot f) := by
  have hr : IsSeparable K (AdjoinRoot.root f) := by
    rw [IsSeparable, AdjoinRoot.minpoly_root (Fact.out : Irreducible f).ne_zero, hm.leadingCoeff,
      inv_one, map_one, mul_one]
    exact hs
  have := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K (AdjoinRoot f)).2 hr
  rw [IntermediateField.adjoin_root_eq_top] at this
  exact Algebra.IsSeparable.of_algHom K _ (IntermediateField.topEquiv (F := K)
    (E := AdjoinRoot f)).symm.toAlgHom

/-- Let $D$ be a division algebra of dimension $4$ over a field $K$. If each separable quadratic extension $L$ of $K$ splits $D$, then each regular elliptic $g \in GL_2(K)$ matches some $d \in D^\times$. -/
theorem exists_isMatching_of_splits (h4 : finrank K D = 4)
    (hsplit : ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsSeparable K L],
      finrank K L = 2 → Nonempty ((L ⊗[K] D) ≃ₐ[L] Matrix (Fin 2) (Fin 2) L))
    {g : GL (Fin 2) K} (hg : IsRegularElliptic K g) : ∃ d : Dˣ, IsMatching K g d := by
  set f := (g : Matrix (Fin 2) (Fin 2) K).charpoly with hf
  have : Fact (Irreducible f) := ⟨hg.1⟩
  have hm : f.Monic := Matrix.charpoly_monic _
  have := isSeparable_adjoinRoot hm hg.2
  have h2 : finrank K (AdjoinRoot f) = 2 := by
    rw [(AdjoinRoot.powerBasis hg.1.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨φ⟩ := hsplit (AdjoinRoot f) h2
  exact (exists_isMatching_iff_nonempty_algHom h4 hg.1).2 (nonempty_algHom_of_algEquiv h4 h2 φ)

end General

/-- **Quadratic extensions split the local quaternion algebra.** Let $K$ be a nonarchimedean local field and $D$ the quaternion division algebra over $K$. Each separable quadratic extension $L$ of $K$ splits $D$: $L \otimes_K D \cong M_2(L)$. This is local class field theory: $\mathrm{inv}_L(D \otimes_K L) = [L : K] \cdot \mathrm{inv}_K(D) = 2 \cdot \tfrac12 = 0$. See Serre, Local fields, chapter XIII, section 3, proposition 7, and Pierce, Associative algebras, section 17.10. Mathlib does not have the Brauer group of a local field, so this is a named hypothesis. -/
def LocalQuaternionSplitting : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (D : Type u) [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D],
    finrank K D = 4 → ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsSeparable K L],
      finrank K L = 2 → Nonempty ((L ⊗[K] D) ≃ₐ[L] Matrix (Fin 2) (Fin 2) L)

/-- Under `LocalQuaternionSplitting`, each separable quadratic extension $L$ of a nonarchimedean local field $K$ embeds in the quaternion division algebra $D$ over $K$. -/
theorem exists_algHom_of_localQuaternionSplitting (H : LocalQuaternionSplitting.{u})
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (D : Type u) [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    (h4 : finrank K D = 4) (L : Type u) [Field L] [Algebra K L] [Algebra.IsSeparable K L]
    (h2 : finrank K L = 2) : Nonempty (L →ₐ[K] D) := by
  obtain ⟨φ⟩ := H K D h4 L h2
  exact nonempty_algHom_of_algEquiv h4 h2 φ

/-- **Each regular elliptic element matches.** Let $K$ be a nonarchimedean local field and $D$ the quaternion division algebra over $K$. Under `LocalQuaternionSplitting`, each regular elliptic $g \in GL_2(K)$ matches some $d \in D^\times$, namely each $d$ whose minimal polynomial is the characteristic polynomial of $g$ (`isMatching_iff_minpoly_eq`). With `exists_isMatching_of_isCentral` this is the matching of regular elliptic classes in the statement `JacquetLanglandsGL2`. -/
theorem exists_isMatching_of_isRegularElliptic (H : LocalQuaternionSplitting.{u})
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (D : Type u) [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    (h4 : finrank K D = 4) {g : GL (Fin 2) K} (hg : IsRegularElliptic K g) :
    ∃ d : Dˣ, IsMatching K g d :=
  exists_isMatching_of_splits h4 (fun L _ _ _ h2 => H K D h4 L h2) hg

end Langlands
