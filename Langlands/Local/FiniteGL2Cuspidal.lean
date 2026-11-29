/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.FiniteGL2Kirillov
import Langlands.Smooth.Bruhat
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Cuspidal representations of GL₂ over a finite field

Let $k$ be a finite field with $q$ elements, $l$ a quadratic extension with Frobenius $\sigma$ and $\theta : l^\times \to \mathbb{C}^\times$ a character. The character $\theta$ is regular if $\theta \ne \theta \circ \sigma$. For regular $\theta$ this file constructs the cuspidal representation $\rho_\theta$ of $\mathrm{GL}_2(k)$ in its Kirillov model on the functions $k^\times \to \mathbb{C}$.

The construction is as follows. A matrix $g = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ acts by `opM g = opE a b c d` of `Langlands.Local.FiniteGL2Kirillov`, the operator given by the Bruhat decomposition of $g$. Multiplicativity `opM (M * N) = opM M ∘ opM N` is proved by writing $N$ either as an upper triangular matrix or as $B w n$ with $B$ upper triangular and $n$ upper unipotent. It then follows from the compatibility of `opE` with right multiplication by upper triangular matrices and by $w$. That compatibility uses the relations $W^2 = \theta(-1)$ and the braid relation, which hold when $\theta$ is nontrivial on the elements of norm $1$. A regular character has this property, since $\theta(x / \sigma x) \ne 1$ for some $x$.

The properties of $\rho_\theta$ are read off from the Kirillov model.

* An upper unipotent matrix $n(b)$ acts by multiplication by $u \mapsto \psi(b u)$. A vector fixed by all $n(b)$ therefore vanishes, so $\rho_\theta$ is cuspidal.
* A scalar matrix $a$ acts by $\theta(a)$.
* Averaging $\psi(-b u_0) \rho_\theta(n(b)) v$ over $b \in k$ isolates the value of $v$ at $u_0$. So every nonzero invariant subspace contains a delta function. The diagonal matrices $\mathrm{diag}(a, 1)$ translate delta functions, so the subspace is everything and $\rho_\theta$ is irreducible.
* The space has dimension $q - 1$.

## Main definitions

* `Langlands.FiniteGL2.IsRegular`: the character `θ` differs from `θ ∘ σ`.
* `Langlands.FiniteGL2.cuspidalRep`: the representation `ρ θ` of `GL (Fin 2) k` on `kˣ → ℂ`.

## Main results

* `Langlands.FiniteGL2.cuspidalRep_cuspidal`: `ρ θ` has no nonzero vector fixed by the matrices `Langlands.GL2.unip c`.
* `Langlands.FiniteGL2.cuspidalRep_scalar`: the scalar matrix `c` acts by `θ c`, so the central character of `ρ θ` is the restriction of `θ` to `kˣ`.
* `Langlands.FiniteGL2.cuspidalRep_isIrreducible`: `ρ θ` is irreducible.
* `Langlands.FiniteGL2.finrank_cuspidalRep`: `ρ θ` has dimension `q - 1`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Langlands.FiniteGL2

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {l : Type*} [Field l] [Fintype l] [DecidableEq l] [Algebra k l]
  [hl : Fact (Module.finrank k l = 2)]

section MatrixOps

variable (θ : MulChar l ℂ) (ψ : AddChar k ℂ)

/-- The operator attached to a 2 by 2 matrix. -/
noncomputable def opM (M : Matrix (Fin 2) (Fin 2) k) : (kˣ → ℂ) →ₗ[ℂ] (kˣ → ℂ) :=
  opE θ ψ (M 0 0) (M 0 1) (M 1 0) (M 1 1)

/-- The identity matrix acts trivially. -/
theorem opM_one : opM θ ψ 1 = LinearMap.id := by
  simp [opM, opE, upperOp_one]

/-- An upper triangular matrix acts by `upperOp`. -/
theorem opM_upper (α β δ : k) : opM θ ψ !![α, β; 0, δ] = upperOp θ ψ α β δ := by
  simp [opM, opE]

/-- Right multiplication by an upper triangular matrix, at the level of matrices. -/
theorem opM_mul_upper {M : Matrix (Fin 2) (Fin 2) k} (hM : M.det ≠ 0) {α β δ : k} (hα : α ≠ 0)
    (hδ : δ ≠ 0) : opM θ ψ (M * !![α, β; 0, δ]) = opM θ ψ M ∘ₗ upperOp θ ψ α β δ := by
  rw [Matrix.det_fin_two] at hM
  simp only [opM]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    mul_zero, add_zero]
  exact opE_mul_upper θ ψ hM hα hδ

variable {ψ}

/-- Right multiplication by the Weyl element, at the level of matrices. -/
theorem opM_mul_w (hψ : ψ ≠ 1) (hreg : ∃ u : l, Algebra.norm k u = 1 ∧ θ u ≠ 1)
    {M : Matrix (Fin 2) (Fin 2) k} (hM : M.det ≠ 0) :
    opM θ ψ (M * !![0, 1; -1, 0]) = opM θ ψ M ∘ₗ kirW θ ψ := by
  rw [Matrix.det_fin_two] at hM
  simp only [opM]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    mul_zero, add_zero, zero_add, mul_one, mul_neg]
  exact opE_mul_w θ ψ hψ hreg hM

/-- The operators attached to invertible matrices are multiplicative. -/
theorem opM_mul (hψ : ψ ≠ 1) (hreg : ∃ u : l, Algebra.norm k u = 1 ∧ θ u ≠ 1)
    {M N : Matrix (Fin 2) (Fin 2) k} (hM : M.det ≠ 0) (hN : N.det ≠ 0) :
    opM θ ψ (M * N) = opM θ ψ M ∘ₗ opM θ ψ N := by
  have hN2 := hN
  rw [Matrix.det_fin_two] at hN2
  by_cases hγ : N 1 0 = 0
  · have hN' : N = !![N 0 0, N 0 1; 0, N 1 1] := by
      rw [← hγ]; exact Matrix.eta_fin_two N
    have h00 : N 0 0 ≠ 0 := by rintro h; simp [h, hγ] at hN2
    have h11 : N 1 1 ≠ 0 := by rintro h; simp [h, hγ] at hN2
    have hopN : opM θ ψ N = upperOp θ ψ (N 0 0) (N 0 1) (N 1 1) := by
      rw [opM, opE, ite_eq_left hγ]
    rw [hopN]
    conv_lhs => rw [hN']
    exact opM_mul_upper θ ψ hM h00 h11
  set γ := N 1 0 with hγdef
  set Δ := N 0 0 * N 1 1 - N 0 1 * N 1 0 with hΔ
  have hγ' : N 1 0 ≠ 0 := hγ
  have hdec : N = !![-Δ / γ, -N 0 0; 0, -γ] * !![0, 1; -1, 0] * !![1, N 1 1 / γ; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hΔ, hγdef] <;> field_simp
    ring
  have hopN : opM θ ψ N =
      upperOp θ ψ (-Δ / γ) (-N 0 0) (-γ) ∘ₗ kirW θ ψ ∘ₗ upperOp θ ψ 1 (N 1 1 / γ) 1 := by
    rw [opM, opE, ite_eq_right hγ]
  have hb : (!![-Δ / γ, -N 0 0; 0, -γ] : Matrix (Fin 2) (Fin 2) k).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; field_simp; simpa [hΔ] using hN2
  have hw : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) k).det = 1 := by
    rw [Matrix.det_fin_two_of]; ring
  have hMb : (M * !![-Δ / γ, -N 0 0; 0, -γ]).det ≠ 0 := by
    rw [Matrix.det_mul]; exact mul_ne_zero hM hb
  have hMbw : (M * !![-Δ / γ, -N 0 0; 0, -γ] * !![0, 1; -1, 0]).det ≠ 0 := by
    rw [Matrix.det_mul, hw, mul_one]; exact hMb
  have hΔ0 : Δ ≠ 0 := by simpa [hΔ] using hN2
  rw [hopN]
  conv_lhs => rw [hdec, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [opM_mul_upper θ ψ hMbw one_ne_zero one_ne_zero, opM_mul_w θ hψ hreg hMb,
    opM_mul_upper θ ψ hM (div_ne_zero (neg_ne_zero.2 hΔ0) hγ) (neg_ne_zero.2 hγ)]
  simp only [LinearMap.comp_assoc]

/-- The determinant of an element of `GL (Fin 2) k` is nonzero. -/
theorem det_ne_zero' (g : GL (Fin 2) k) : (g : Matrix (Fin 2) (Fin 2) k).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

/-- The Kirillov model of the cuspidal representation attached to a regular character. -/
noncomputable def kirRep (hψ : ψ ≠ 1) (hreg : ∃ u : l, Algebra.norm k u = 1 ∧ θ u ≠ 1) :
    Representation ℂ (GL (Fin 2) k) (kˣ → ℂ) where
  toFun g := opM θ ψ g
  map_one' := by simp only [Units.val_one, opM_one]; rfl
  map_mul' g h := by
    simp only [Units.val_mul]
    rw [opM_mul θ hψ hreg (det_ne_zero' g) (det_ne_zero' h)]
    rfl

end MatrixOps

section Internal

variable (θ : MulChar l ℂ) {ψ : AddChar k ℂ}

/-- Evaluation of the Kirillov model representation. -/
theorem kirRep_apply (hψ : ψ ≠ 1) (hreg : ∃ u : l, Algebra.norm k u = 1 ∧ θ u ≠ 1)
    (g : GL (Fin 2) k) : kirRep θ hψ hreg g = opM θ ψ g := rfl

/-- The diagonal matrix with entries `a` and `1`. -/
noncomputable def diagL (a : kˣ) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a : k), 0; 0, 1] (by simp [Matrix.det_fin_two_of])

/-- An upper unipotent matrix acts by multiplication by `ψ (b * u)`. -/
theorem kirRep_unip_apply (hψ : ψ ≠ 1) (hreg : ∃ u : l, Algebra.norm k u = 1 ∧ θ u ≠ 1)
    (b : k) (f : kˣ → ℂ) (u : kˣ) : kirRep θ hψ hreg (GL2.unip b) f u = ψ (b * u) * f u := by
  show opM θ ψ !![1, b; 0, 1] f u = _
  rw [opM_upper, upperOp_apply]
  simp [centralChar_one]

/-- The matrix `diag a 1` acts by translation by `a`. -/
theorem kirRep_diagL_apply (hψ : ψ ≠ 1) (hreg : ∃ u : l, Algebra.norm k u = 1 ∧ θ u ≠ 1)
    (a : kˣ) (f : kˣ → ℂ) (u : kˣ) : kirRep θ hψ hreg (diagL a) f u = f (a * u) := by
  show opM θ ψ !![(a : k), 0; 0, 1] f u = _
  rw [opM_upper, upperOp_apply]
  simp [centralChar_one, ← Units.val_mul]

/-- The Kirillov model has no nonzero vector fixed by the upper unipotent matrices. -/
theorem kirRep_cuspidal (hψ : ψ ≠ 1) (hreg : ∃ u : l, Algebra.norm k u = 1 ∧ θ u ≠ 1)
    (v : kˣ → ℂ) (hv : ∀ b : k, kirRep θ hψ hreg (GL2.unip b) v = v) : v = 0 := by
  funext u
  obtain ⟨y, hy⟩ := AddChar.ne_one_iff.1 hψ
  have h := congr_fun (hv (y / u)) u
  rw [kirRep_unip_apply, div_mul_cancel₀ _ u.ne_zero] at h
  have : (ψ y - 1) * v u = 0 := by rw [sub_mul, h, one_mul, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hy)

/-- The Kirillov model is irreducible. -/
theorem kirRep_isIrreducible (hψ : ψ ≠ 1) (hreg : ∃ u : l, Algebra.norm k u = 1 ∧ θ u ≠ 1) :
    (kirRep θ hψ hreg).IsIrreducible := by
  set ρ := kirRep θ hψ hreg
  have hsingle : ∀ σ : Subrepresentation ρ, ∀ v ∈ σ, v ≠ 0 →
      ∀ u : kˣ, (Pi.single u 1 : kˣ → ℂ) ∈ σ := by
    intro σ v hv hv0 u
    obtain ⟨u0, hu0⟩ : ∃ u0, v u0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (funext h)
    have hw : ∑ b : k, ψ (-(b * u0)) • ρ (GL2.unip b) v =
        ((Fintype.card k : ℂ) * v u0) • (Pi.single u0 1 : kˣ → ℂ) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, kirRep_unip_apply, ρ]
      have : ∀ b : k, ψ (-(b * u0)) * (ψ (b * x) * v x) = ψ (b * (x - u0)) * v x := by
        intro b
        rw [← mul_assoc, ← AddChar.map_add_eq_mul]
        congr 2; ring
      simp_rw [this, ← Finset.sum_mul, sum_psi_mul hψ, sub_eq_zero, Pi.single_apply]
      by_cases hx : x = u0
      · subst hx; simp
      · have : (x : k) ≠ u0 := fun h => hx (Units.ext h)
        simp [hx, this]
    have hmem0 : (Pi.single u0 1 : kˣ → ℂ) ∈ σ := by
      have hq := card_k_ne_zero (k := k)
      have : (Pi.single u0 1 : kˣ → ℂ) =
          ((Fintype.card k : ℂ) * v u0)⁻¹ • ∑ b : k, ψ (-(b * u0)) • ρ (GL2.unip b) v := by
        rw [hw, smul_smul, inv_mul_cancel₀ (mul_ne_zero hq hu0), one_smul]
      rw [this]
      exact σ.toSubmodule.smul_mem _ (σ.toSubmodule.sum_mem fun b _ =>
        σ.toSubmodule.smul_mem _ (σ.apply_mem_toSubmodule _ hv))
    have : (Pi.single u 1 : kˣ → ℂ) = ρ (diagL (u0 * u⁻¹)) (Pi.single u0 1) := by
      funext x
      rw [kirRep_diagL_apply, Pi.single_apply, Pi.single_apply]
      congr 1
      apply propext
      constructor
      · rintro rfl; group
      · intro h
        calc x = (u0 * u⁻¹)⁻¹ * (u0 * u⁻¹ * x) := by group
          _ = u := by rw [h]; group
    rw [this]
    exact σ.apply_mem_toSubmodule _ hmem0
  have hnt : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro h
    have h1 : (Pi.single 1 1 : kˣ → ℂ) ∈ (⊤ : Subrepresentation ρ) :=
      show _ ∈ (⊤ : Submodule ℂ (kˣ → ℂ)) from Submodule.mem_top
    rw [← h] at h1
    have h2 : (Pi.single 1 1 : kˣ → ℂ) = 0 := (Submodule.mem_bot ℂ).1 h1
    have := congr_fun h2 1
    simp at this
  refine { toNontrivial := ⟨⟨⊥, ⊤, hnt⟩⟩, eq_bot_or_eq_top := fun σ => ?_ }
  by_cases h : ∃ v ∈ σ, v ≠ 0
  · right
    obtain ⟨v, hv, hv0⟩ := h
    apply Subrepresentation.ext
    refine Submodule.eq_top_iff'.2 fun f => ?_
    have hf : f = ∑ u : kˣ, f u • (Pi.single u 1 : kˣ → ℂ) := by
      funext x
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hf]
    exact σ.toSubmodule.sum_mem fun u _ => σ.toSubmodule.smul_mem _ (hsingle σ v hv hv0 u)
  · left
    push Not at h
    apply Subrepresentation.ext
    exact (Submodule.eq_bot_iff _).2 h

end Internal

section Public

variable (k l) in
/-- The Frobenius automorphism of `l` acting on `lˣ`. -/
noncomputable def frobUnits : lˣ →* lˣ := Units.map (frob k l : l →* l)

omit hl in
/-- The Frobenius automorphism on units is the Frobenius automorphism on `l`. -/
theorem coe_frobUnits (x : lˣ) : ((frobUnits k l x : lˣ) : l) = frob k l x := rfl

variable (k) in
/-- A character `θ` of `lˣ` is regular if it is different from its Frobenius conjugate `θ ∘ σ`. -/
def IsRegular (θ : lˣ →* ℂˣ) : Prop := θ ≠ θ.comp (frobUnits k l)

/-- A fixed nontrivial additive character of `k`. -/
noncomputable def psi0 : AddChar k ℂ :=
  Classical.choose (AddChar.exists_apply_ne_zero.2 (one_ne_zero : (1 : k) ≠ 0))

/-- The fixed additive character `psi0` is nontrivial. -/
theorem psi0_ne_one : (psi0 : AddChar k ℂ) ≠ 1 := by
  intro h
  have := Classical.choose_spec (AddChar.exists_apply_ne_zero.2 (one_ne_zero : (1 : k) ≠ 0))
  exact this (by rw [show Classical.choose _ = (psi0 : AddChar k ℂ) from rfl, h,
    one_apply])

/-- The norm commutes with inversion. -/
theorem norm_inv' (y : l) : Algebra.norm k y⁻¹ = (Algebra.norm k y)⁻¹ := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [inv_zero, (norm_eq_zero_iff (k := k) (0 : l)).2 rfl, inv_zero]
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, inv_mul_cancel₀ hy, map_one]

/-- A regular character is nontrivial on the elements of norm `1`. -/
theorem exists_norm_one_of_isRegular {θ : lˣ →* ℂˣ} (hθ : IsRegular k θ) :
    ∃ u : l, Algebra.norm k u = 1 ∧ MulChar.ofUnitHom θ u ≠ 1 := by
  obtain ⟨x, hx⟩ : ∃ x, θ x ≠ θ (frobUnits k l x) := by
    by_contra h
    push Not at h
    exact hθ (MonoidHom.ext h)
  have hx0 : (x : l) ≠ 0 := x.ne_zero
  have hNx : Algebra.norm k (x : l) ≠ 0 := (norm_eq_zero_iff (k := k) _).not.2 hx0
  refine ⟨(x : l) * (frob k l x)⁻¹, ?_, ?_⟩
  · rw [map_mul, norm_inv', norm_frob, mul_inv_cancel₀ hNx]
  · rw [map_mul, theta_inv, ← coe_frobUnits, MulChar.ofUnitHom_coe, MulChar.ofUnitHom_coe]
    intro h
    apply hx
    exact Units.ext (mul_inv_eq_one₀ (θ (frobUnits k l x)).ne_zero |>.1 h)

/-- The cuspidal representation of `GL (Fin 2) k` attached to a regular character `θ` of `lˣ`, realized in its Kirillov model on functions `kˣ → ℂ`. -/
noncomputable def cuspidalRep (θ : lˣ →* ℂˣ) (hθ : IsRegular k θ) :
    Representation ℂ (GL (Fin 2) k) (kˣ → ℂ) :=
  kirRep (MulChar.ofUnitHom θ) psi0_ne_one (exists_norm_one_of_isRegular hθ)

/-- The representation `cuspidalRep θ` is cuspidal: it has no nonzero vector fixed by the upper unipotent matrices `GL2.unip c`. -/
theorem cuspidalRep_cuspidal {θ : lˣ →* ℂˣ} (hθ : IsRegular k θ) (w : kˣ → ℂ)
    (hw : ∀ c : k, cuspidalRep θ hθ (GL2.unip c) w = w) : w = 0 :=
  kirRep_cuspidal _ _ _ w fun b => hw b

/-- The scalar matrix `c` acts on `cuspidalRep θ` by `θ c`. So the central character of `cuspidalRep θ` is the restriction of `θ` to `kˣ`. -/
theorem cuspidalRep_scalar {θ : lˣ →* ℂˣ} (hθ : IsRegular k θ) (c : kˣ) :
    cuspidalRep θ hθ (Units.map (Matrix.scalar (Fin 2) : k →+* Matrix (Fin 2) (Fin 2) k).toMonoidHom c) =
      (θ (Units.map (algebraMap k l : k →* l) c) : ℂ) • 1 := by
  have hs : Matrix.scalar (Fin 2) (c : k) = !![(c : k), 0; 0, c] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [cuspidalRep, kirRep_apply]
  change opM _ psi0 (Matrix.scalar (Fin 2) (c : k)) = _
  rw [hs, opM_upper, upperOp_scalar _ _ c.ne_zero, centralChar,
    show algebraMap k l c = ((Units.map (algebraMap k l : k →* l) c : lˣ) : l) from rfl,
    MulChar.ofUnitHom_coe]
  rfl

/-- The representation `cuspidalRep θ` is irreducible. -/
theorem cuspidalRep_isIrreducible {θ : lˣ →* ℂˣ} (hθ : IsRegular k θ) :
    (cuspidalRep θ hθ).IsIrreducible :=
  kirRep_isIrreducible _ _ _

/-- The representation `cuspidalRep θ` is irreducible, as an instance. -/
instance instIsIrreducibleCuspidalRep {θ : lˣ →* ℂˣ} (hθ : IsRegular k θ) :
    (cuspidalRep θ hθ).IsIrreducible :=
  cuspidalRep_isIrreducible hθ

/-- The space of `cuspidalRep θ` has dimension `q - 1`. -/
theorem finrank_cuspidalRep : Module.finrank ℂ (kˣ → ℂ) = Fintype.card k - 1 := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_units]

end Public

end Langlands.FiniteGL2
