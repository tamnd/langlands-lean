/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.FiniteGL2Iso
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Galois.Basic

/-!
# Exhaustion for the cuspidal representations of GL_2 over a finite field

Let `l / k` be a quadratic extension of finite fields, with `q = |k|`. We prove that every irreducible cuspidal representation of `GL_2(k)` is isomorphic to one of the representations `cuspidalRep θ` built from a regular character `θ` of `lˣ`. Together with `cuspidalRep_equiv_iff` this classifies the cuspidal representations of `GL_2(k)`.

## Main definitions

* `Langlands.FiniteGL2.tri`: the upper triangular matrix `!![a, b; 0, d]`.
* `Langlands.FiniteGL2.IsTriang`: an element of `GL_2(k)` is conjugate to an upper triangular matrix.
* `Langlands.FiniteGL2.xi`: a faithful character of the cyclic group `lˣ`.
* `Langlands.FiniteGL2.theta`: the characters `xi ^ (j + i (q - 1))` of `lˣ`.
* `Langlands.FiniteGL2.psiSum`: a class function on `GL_2(k)` built from the characters `theta j i`.

## Main results

* `Langlands.FiniteGL2.exists_equiv_cuspidalRep`: every irreducible representation of `GL_2(k)` with no nonzero vector fixed by the upper unipotent matrices is isomorphic to `cuspidalRep θ` for a regular character `θ`.
* `Langlands.FiniteGL2.finrank_mul_char_eq_of_isTriang`: two cuspidal representations with the same central character have proportional characters on the triangulable elements.
* `Langlands.FiniteGL2.exists_conj_ellip`: an element with no eigenvalue in `k` is conjugate to `ellip r` for some `r` in `l` not fixed by the Frobenius.

## Proof

Let `π` be irreducible and cuspidal. Its central character is a power `xiK ^ j` of the restriction of `xi` to `kˣ`. The characters `theta j i`, for `i < q + 1`, all have this central character, and one of `theta j 0` and `theta j 1` is regular.

The character of a cuspidal representation vanishes on non-scalar upper triangular matrices with distinct diagonal entries. On the matrices with equal diagonal entries it is determined by the central character and the dimension. So two cuspidal representations with the same central character have proportional characters on every triangulable element.

The class function `psiSum j` is the sum over `i < q + 1` of the character of `cuspidalRep (theta j i)` when `theta j i` is regular, and of `-2 μ (det g)` when `theta j i = μ ∘ N`. It vanishes on the elliptic elements, because the values `theta j i r` sum to zero over `i`. Every other element is triangulable. Pairing `psiSum j` with the characters of `π` and of `cuspidalRep (theta j i₀)` for a regular `theta j i₀`, the proportionality gives two proportional numbers. By the orthogonality of characters, the second is nonzero and the first counts the `i` with `π` isomorphic to `cuspidalRep (theta j i)`. So such an `i` exists.

This argument avoids an explicit list of the conjugacy classes of `GL_2(k)`, and it needs no hypothesis on the characteristic of `k`.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §6.
-/

open Finset

set_option linter.unusedSectionVars false

namespace Langlands.FiniteGL2

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {l : Type*} [Field l] [Fintype l] [DecidableEq l] [Algebra k l]
  [hl : Fact (Module.finrank k l = 2)]

section Roots

open Polynomial

omit [DecidableEq k] [DecidableEq l] hl in
/-- An element of `l` fixed by the Frobenius automorphism lies in `k`. -/
theorem mem_range_of_frob_eq {x : l} (h : frob k l x = x) : ∃ a : k, algebraMap k l a = x := by
  have : ∀ f : Gal(l/k), f x = x := by
    intro f
    obtain ⟨n, rfl⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k l).2 f
    simp only
    induction (n : ℕ) with
    | zero => simp
    | succ m ih => rw [pow_succ, AlgEquiv.mul_apply]; exact (congrArg _ h).trans ih
  exact (IsGalois.mem_range_algebraMap_iff_fixed x).2 this

omit [DecidableEq k] [DecidableEq l] in
/-- A monic quadratic polynomial over `k` without roots in `k` has a root in `l`. -/
theorem exists_root_quadratic {t Δ : k} (h : ∀ x : k, x ^ 2 - t * x + Δ ≠ 0) :
    ∃ r : l, r ^ 2 - algebraMap k l t * r + algebraMap k l Δ = 0 := by
  set f : k[X] := C 1 * X ^ 2 + C (-t) * X + C Δ with hf
  have hdeg : f.natDegree = 2 := natDegree_quadratic one_ne_zero
  have hmon : f.Monic := leadingCoeff_quadratic one_ne_zero
  have hf0 : f ≠ 0 := hmon.ne_zero
  have hirr : Irreducible f := by
    have hu : ¬ IsUnit f := fun hu => by
      have := natDegree_eq_zero_of_isUnit hu
      omega
    rw [irreducible_iff_lt_natDegree_lt hf0 hu]
    intro q hq hdq hdvd
    rw [hdeg, show 2 / 2 = 1 from rfl, Finset.mem_Ioc] at hdq
    have hq1 : q.natDegree = 1 := by omega
    rw [hq.eq_X_add_C hq1, ← sub_neg_eq_add, ← C_neg, dvd_iff_isRoot] at hdvd
    apply h (-q.coeff 0)
    simpa [hf, IsRoot, sub_eq_add_neg] using hdvd
  have := Fact.mk hirr
  have hfin : Module.finrank k (AdjoinRoot f) = 2 := by
    rw [(AdjoinRoot.powerBasis hf0).finrank, AdjoinRoot.powerBasis_dim, hdeg]
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := k) (K := AdjoinRoot f) (L := l)
    (by rw [hfin, hl.out])
  refine ⟨φ (AdjoinRoot.root f), ?_⟩
  have := congrArg φ (AdjoinRoot.aeval_eq (R := k) (f := f) f)
  rw [← Polynomial.aeval_algHom_apply, AdjoinRoot.mk_self, map_zero] at this
  simpa [hf, sub_eq_add_neg, Algebra.smul_def] using this

end Roots

section Conj

/-- The upper triangular matrix `!![a, b; 0, d]` with `a` and `d` units. -/
noncomputable def tri (a d : kˣ) (b : k) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a : k), b; 0, d]
    (by rw [Matrix.det_fin_two_of]; simp)

/-- The matrix of `tri a d b`. -/
theorem tri_val (a d : kˣ) (b : k) :
    (tri a d b : Matrix (Fin 2) (Fin 2) k) = !![(a : k), b; 0, d] := rfl

/-- The matrix of `ellip r`. -/
theorem ellip_val (r : lˣ) : ((ellip r : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) =
    !![0, 1; -Algebra.norm k (r : l), Algebra.trace k l r] := rfl

/-- An element of `GL (Fin 2) k` is triangulable if it is conjugate to an upper triangular matrix. -/
def IsTriang (g : GL (Fin 2) k) : Prop :=
  ∃ h : GL (Fin 2) k, ∃ a d : kˣ, ∃ b : k, g = h * tri a d b * h⁻¹

/-- The inverse of an upper triangular matrix is upper triangular. -/
theorem tri_inv (a d : kˣ) (b : k) : (tri a d b)⁻¹ = tri a⁻¹ d⁻¹ (-b / (a * d)) := by
  rw [inv_eq_iff_mul_eq_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tri_val, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

/-- The inverse of a triangulable element is triangulable. -/
theorem IsTriang.inv {g : GL (Fin 2) k} (hg : IsTriang g) : IsTriang g⁻¹ := by
  obtain ⟨h, a, d, b, rfl⟩ := hg
  exact ⟨h, a⁻¹, d⁻¹, -b / (a * d), by rw [← tri_inv]; group⟩

/-- An element with an eigenvalue in `k` is triangulable. -/
theorem isTriang_of_root (g : GL (Fin 2) k) {e : k}
    (he : e ^ 2 - (g.1 0 0 + g.1 1 1) * e + (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) = 0) :
    IsTriang g := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 ≠ 0 := by
    have := det_ne_zero' g
    rwa [Matrix.det_fin_two] at this
  by_cases hc : g.1 1 0 = 0
  · have ha : g.1 0 0 ≠ 0 := fun h => hdet (by rw [h, hc]; ring)
    have hd : g.1 1 1 ≠ 0 := fun h => hdet (by rw [h, hc]; ring)
    refine ⟨1, Units.mk0 _ ha, Units.mk0 _ hd, g.1 0 1, ?_⟩
    rw [one_mul, inv_one, mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tri_val, hc]
  · have he0 : e ≠ 0 := by
      rintro rfl
      apply hdet
      linear_combination he
    have hμ : g.1 0 0 + g.1 1 1 - e ≠ 0 := by
      intro h
      apply hdet
      linear_combination he + e * h
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![e - g.1 1 1, 1; g.1 1 0, 0]
      (by rw [Matrix.det_fin_two_of]; simpa using hc), Units.mk0 e he0, Units.mk0 _ hμ, 1, ?_⟩
    rw [eq_mul_inv_iff_mul_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tri_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    all_goals first | ring1 | linear_combination he | linear_combination -he

/-- An element without eigenvalues in `k` is conjugate to `ellip r` for some `r` not in `k`. -/
theorem exists_conj_ellip (g : GL (Fin 2) k)
    (hg : ∀ e : k, e ^ 2 - (g.1 0 0 + g.1 1 1) * e + (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) ≠ 0) :
    ∃ (h : GL (Fin 2) k) (r : lˣ), frob k l r ≠ r ∧ g = h * ellip r * h⁻¹ := by
  set a := g.1 0 0
  set b := g.1 0 1
  set c := g.1 1 0
  set d := g.1 1 1
  have hb : b ≠ 0 := fun hb => hg a (by rw [hb]; ring)
  have hΔ : a * d - b * c ≠ 0 := by
    have := det_ne_zero' g
    rwa [Matrix.det_fin_two] at this
  obtain ⟨r, hr⟩ := exists_root_quadratic (l := l) hg
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hΔ
    apply (algebraMap k l).injective
    simpa using hr
  have hσ : frob k l r ≠ r := by
    intro h
    obtain ⟨x, rfl⟩ := mem_range_of_frob_eq h
    apply hg x
    apply (algebraMap k l).injective
    simpa using hr
  have hσroot : frob k l r ^ 2 - algebraMap k l (a + d) * frob k l r +
      algebraMap k l (a * d - b * c) = 0 := by
    have := congrArg (frob k l) hr
    simpa [frob_algebraMap] using this
  have hsum : r + frob k l r = algebraMap k l (a + d) := by
    have : (r - frob k l r) * (r + frob k l r - algebraMap k l (a + d)) = 0 := by
      linear_combination hr - hσroot
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hσ)))
  have htr : Algebra.trace k l r = a + d :=
    (algebraMap k l).injective (by rw [algebraMap_trace, hsum])
  have hN : Algebra.norm k r = a * d - b * c :=
    (algebraMap k l).injective (by rw [algebraMap_norm]; linear_combination r * hsum - hr)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; -a / b, 1 / b]
    (by rw [Matrix.det_fin_two_of]; simpa using hb), Units.mk0 r hr0, hσ, ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ellip_val, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.mkOfDetNeZero,
      htr, hN]
  all_goals field_simp
  all_goals ring

end Conj

section CuspChar

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin 2) k) V)

/-- The scalar matrix with entry `c`. -/
noncomputable def scal (c : kˣ) : GL (Fin 2) k :=
  Units.map (Matrix.scalar (Fin 2) : k →+* Matrix (Fin 2) (Fin 2) k).toMonoidHom c

/-- The matrix of `scal c`. -/
theorem scal_val (c : kˣ) : (scal c : Matrix (Fin 2) (Fin 2) k) = !![(c : k), 0; 0, c] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scal]

/-- Scalar matrices are central. -/
theorem scal_mul_comm (c : kˣ) (g : GL (Fin 2) k) : scal c * g = g * scal c :=
  Units.ext (Matrix.scalar_commute (c : k) (fun _ => Commute.all _ _) _).eq

/-- The upper triangular matrix with equal diagonal entries is a scalar times a unipotent. -/
theorem tri_self (a : kˣ) (b : k) : tri a a b = scal a * GL2.unip (b / a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tri_val, scal_val, GL2.unip_val, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

/-- An upper triangular matrix is a diagonal matrix times a unipotent. -/
theorem tri_mul_unip (a d : kˣ) (x : k) : tri a d (a * x) = tri a d 0 * GL2.unip x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tri_val, GL2.unip_val, Matrix.mul_apply, Fin.sum_univ_two]

/-- Conjugating an upper triangular matrix by a unipotent changes its upper right entry. -/
theorem unip_conj_tri (a d : kˣ) (b y : k) :
    GL2.unip y * tri a d b * (GL2.unip y)⁻¹ = tri a d (b + y * (d - a)) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tri_val, GL2.unip_val, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Conjugating `unip 1` by `diagL c` gives `unip c`. -/
theorem diagL_conj_unip (c : kˣ) : diagL c * GL2.unip 1 * (diagL c)⁻¹ = GL2.unip (c : k) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagL, GL2.unip_val, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.GeneralLinearGroup.mkOfDetNeZero]

variable {π}

/-- In a cuspidal representation, the sum of the unipotent operators vanishes. -/
theorem sum_unip_eq_zero (hπ : ∀ v : V, (∀ c : k, π (GL2.unip c) v = v) → v = 0) :
    ∑ c : k, π (GL2.unip c) = 0 := by
  ext v
  rw [LinearMap.sum_apply, LinearMap.zero_apply]
  apply hπ
  intro c
  rw [map_sum]
  simp_rw [← mul_apply_eq_comp, ← map_mul, ← GL2.unip_add]
  exact Equiv.sum_comp (Equiv.addLeft c) (fun x => π (GL2.unip x) v)

/-- In a cuspidal representation, the character of a non-scalar diagonalizable upper triangular matrix vanishes. -/
theorem char_tri_eq_zero (hπ : ∀ v : V, (∀ c : k, π (GL2.unip c) v = v) → v = 0) {a d : kˣ}
    (had : a ≠ d) (b : k) : π.character (tri a d b) = 0 := by
  have hda : (d : k) - a ≠ 0 := sub_ne_zero.2 (fun h => had (Units.ext h.symm))
  have hconst : ∀ x : k, π.character (tri a d (a * x)) = π.character (tri a d b) := by
    intro x
    rw [← π.char_conj (tri a d b) (GL2.unip ((a * x - b) / (d - a))), unip_conj_tri]
    congr 2
    field_simp
    ring
  have hsum : ∑ x : k, π.character (tri a d (a * x)) = 0 := by
    simp_rw [tri_mul_unip, Representation.character, map_mul, ← map_sum, ← Finset.mul_sum,
      sum_unip_eq_zero hπ, mul_zero, map_zero]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact (mul_eq_zero.1 hsum).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- In a cuspidal representation, the character takes the same value at all nontrivial unipotent matrices. -/
theorem char_unip_eq (c : kˣ) : π.character (GL2.unip (c : k)) = π.character (GL2.unip 1) := by
  rw [← diagL_conj_unip, Representation.char_conj]

variable [FiniteDimensional ℂ V]

/-- In a cuspidal representation, `(q - 1) χ(unip 1) = -dim V`. -/
theorem char_unip_one (hπ : ∀ v : V, (∀ c : k, π (GL2.unip c) v = v) → v = 0) :
    ((Fintype.card k : ℂ) - 1) * π.character (GL2.unip 1) = -(Module.finrank ℂ V : ℂ) := by
  have hsum : ∑ c : k, π.character (GL2.unip c) = 0 := by
    have := congrArg (LinearMap.trace ℂ V) (sum_unip_eq_zero hπ)
    rwa [map_sum, map_zero] at this
  have hterm : ∀ c : k, π.character (GL2.unip c) =
      (if c = 0 then (Module.finrank ℂ V : ℂ) - π.character (GL2.unip 1) else 0) +
        π.character (GL2.unip 1) := by
    intro c
    split_ifs with hc
    · rw [hc, GL2.unip_zero, Representation.char_one]
      ring
    · rw [zero_add, ← char_unip_eq (Units.mk0 c hc), Units.val_mk0]
  rw [Finset.sum_congr rfl (fun c _ => hterm c)] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  linear_combination hsum

end CuspChar

section Compare

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {π : Representation ℂ (GL (Fin 2) k) V}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {σ : Representation ℂ (GL (Fin 2) k) W}

omit [DecidableEq k] in
/-- The number `q - 1` is nonzero in `ℂ`. -/
theorem card_sub_one_ne_zero' : (Fintype.card k : ℂ) - 1 ≠ 0 := by
  rw [sub_ne_zero]
  exact_mod_cast (Fintype.one_lt_card (α := k)).ne'

/-- The character of `scal a * unip x` when the scalar matrices act by `ω`. -/
theorem char_scal_mul {ω : kˣ → ℂ} (hω : ∀ z, π (scal z) = ω z • 1) (a : kˣ) (x : k) :
    π.character (scal a * GL2.unip x) = ω a * π.character (GL2.unip x) := by
  rw [Representation.character, map_mul, hω, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  rfl

/-- Two cuspidal representations with the same central character have proportional characters on triangulable elements. The constant of proportionality is the ratio of the dimensions. -/
theorem finrank_mul_char_eq_of_isTriang
    (hπ : ∀ v : V, (∀ c : k, π (GL2.unip c) v = v) → v = 0)
    (hσ : ∀ w : W, (∀ c : k, σ (GL2.unip c) w = w) → w = 0) {ω : kˣ → ℂ}
    (hωπ : ∀ z, π (scal z) = ω z • 1) (hωσ : ∀ z, σ (scal z) = ω z • 1) {g : GL (Fin 2) k}
    (hg : IsTriang g) :
    (Module.finrank ℂ W : ℂ) * π.character g = Module.finrank ℂ V * σ.character g := by
  obtain ⟨h, a, d, b, rfl⟩ := hg
  rw [π.char_conj, σ.char_conj]
  by_cases had : a = d
  · subst had
    rw [tri_self, char_scal_mul hωπ, char_scal_mul hωσ]
    by_cases hx : b / a = 0
    · rw [hx, GL2.unip_zero, Representation.char_one, Representation.char_one]
      ring
    · rw [← Units.val_mk0 hx, char_unip_eq, char_unip_eq]
      have h1 := char_unip_one hπ
      have h2 := char_unip_one hσ
      apply mul_left_cancel₀ (card_sub_one_ne_zero' (k := k))
      linear_combination ((Module.finrank ℂ W : ℂ) * ω a) * h1 -
        ((Module.finrank ℂ V : ℂ) * ω a) * h2
  · rw [char_tri_eq_zero hπ had, char_tri_eq_zero hσ had, mul_zero, mul_zero]

/-- An irreducible representation is nonzero. -/
theorem exists_ne_zero_of_isIrreducible [π.IsIrreducible] : ∃ v : V, v ≠ 0 := by
  have : Nontrivial π.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GL (Fin 2) k)) _
  exact exists_ne (0 : π.asModule)

/-- **Schur's lemma.** In an irreducible representation, scalar matrices act by scalars. -/
theorem exists_scal_eq [π.IsIrreducible] (z : kˣ) : ∃ c : ℂ, π (scal z) = c • 1 := by
  let f : Representation.IntertwiningMap π π := ⟨π (scal z), fun g => by
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, scal_mul_comm]⟩
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := π)).2 f
  refine ⟨c, LinearMap.ext fun v => ?_⟩
  have := congrArg (fun F : Representation.IntertwiningMap π π => F v) hc
  simpa [f] using this.symm

end Compare

section Faithful

variable (l) in
/-- A faithful character of the cyclic group `lˣ`. -/
noncomputable def xi : lˣ →* ℂˣ :=
  haveI : NeZero (Nat.card lˣ) := ⟨Nat.card_pos.ne'⟩
  (rootsOfUnity (Nat.card lˣ) ℂ).subtype.comp
    (mulEquivOfCyclicCardEq (Complex.card_rootsOfUnity (Nat.card lˣ)).symm).toMonoidHom

/-- The character `xi` is faithful. -/
theorem xi_injective : Function.Injective (xi l) := by
  intro x y h
  unfold xi at h
  exact (MulEquiv.injective _) (Subtype.val_injective h)

variable (k l) in
/-- The restriction of `xi` to `kˣ`. -/
noncomputable def xiK : kˣ →* ℂˣ := (xi l).comp (Units.map (algebraMap k l : k →* l))

/-- The character `xiK` is faithful. -/
theorem xiK_injective : Function.Injective (xiK k l) := fun _ _ h =>
  Units.ext ((algebraMap k l).injective (congrArg Units.val (xi_injective h)))

/-- The group `kˣ` has `q - 1` elements. -/
theorem natCard_units_k : Nat.card kˣ = Fintype.card k - 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_units]

/-- The group `lˣ` has `(q - 1) (q + 1)` elements. -/
theorem natCard_units_l : Nat.card lˣ = (Fintype.card k - 1) * (Fintype.card k + 1) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_units, card_l k l]
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card k = m + 1 := ⟨Fintype.card k - 1, by
    have := Fintype.card_pos (α := k); omega⟩
  rw [hm, show (m + 1) ^ 2 = m * (m + 2) + 1 by ring, Nat.add_sub_cancel, Nat.add_sub_cancel]

/-- The Frobenius automorphism of `lˣ` is the power map `x ↦ x ^ q`. -/
theorem frobUnits_eq_pow (x : lˣ) : frobUnits k l x = x ^ Fintype.card k :=
  Units.ext (by rw [coe_frobUnits, frob_apply, Units.val_pow_eq_pow_val])

/-- The norm of `x`, viewed in `lˣ`, is `x ^ (q + 1)`. -/
theorem map_normUnits (x : lˣ) :
    Units.map (algebraMap k l : k →* l) (normUnits k l x) = x ^ (Fintype.card k + 1) :=
  Units.ext (by
    rw [Units.coe_map, MonoidHom.coe_ofClass, coe_normUnits, algebraMap_norm, frob_apply,
      Units.val_pow_eq_pow_val, pow_succ, mul_comm])

/-- The values of `xiK` are `(q - 1)`-th roots of unity. -/
theorem xiK_pow_card_sub_one (z : kˣ) : xiK k l z ^ (Fintype.card k - 1) = 1 := by
  rw [← map_pow, ← natCard_units_k, pow_card_eq_one', map_one]

/-- In an irreducible representation, the scalar matrices act through a power of `xiK`. -/
theorem exists_central_exp {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (π : Representation ℂ (GL (Fin 2) k) V) [π.IsIrreducible] :
    ∃ j : ℕ, ∀ z : kˣ, π (scal z) = ((xiK k l z : ℂˣ) : ℂ) ^ j • 1 := by
  obtain ⟨β, hβ⟩ := IsCyclic.exists_generator (α := kˣ)
  obtain ⟨c, hc⟩ := exists_scal_eq (π := π) β
  obtain ⟨v, hv⟩ := exists_ne_zero_of_isIrreducible (π := π)
  have hscal : ∀ (z : kˣ) (n : ℕ), scal (z ^ n) = scal z ^ n := fun z n => map_pow _ z n
  have : NeZero (Nat.card kˣ) := ⟨Nat.card_pos.ne'⟩
  have hcN : c ^ Nat.card kˣ = 1 := by
    have h1 : π (scal (β ^ Nat.card kˣ)) v = v := by
      rw [pow_card_eq_one', show scal (1 : kˣ) = 1 from map_one _, map_one]
      rfl
    rw [hscal, map_pow, hc, smul_pow, one_pow, LinearMap.smul_apply, one_apply_eq_self] at h1
    exact smul_left_injective ℂ hv (h1.trans (one_smul ℂ v).symm)
  have hprim : IsPrimitiveRoot ((xiK k l β : ℂˣ) : ℂ) (Nat.card kˣ) := by
    rw [IsPrimitiveRoot.coe_units_iff, ← orderOf_eq_card_of_forall_mem_zpowers hβ,
      ← orderOf_injective _ (xiK_injective (k := k) (l := l)) β]
    exact IsPrimitiveRoot.orderOf _
  obtain ⟨j, -, hj⟩ := hprim.eq_pow_of_pow_eq_one hcN
  refine ⟨j, fun z => ?_⟩
  obtain ⟨m, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hβ z)
  rw [hscal, map_pow, hc, smul_pow, one_pow, map_pow, Units.val_pow_eq_pow_val, ← pow_mul,
    mul_comm, pow_mul, hj]

variable (k l) in
/-- The characters `xi ^ (j + i (q - 1))` of `lˣ`. They all have the same restriction to `kˣ`. -/
noncomputable def theta (j i : ℕ) : lˣ →* ℂˣ := xi l ^ (j + i * (Fintype.card k - 1))

/-- The value of `theta j i`. -/
theorem theta_apply (j i : ℕ) (x : lˣ) :
    ((theta k l j i x : ℂˣ) : ℂ) = ((xi l x : ℂˣ) : ℂ) ^ (j + i * (Fintype.card k - 1)) := by
  rw [theta, MonoidHom.pow_apply, Units.val_pow_eq_pow_val]

/-- The restriction of `theta j i` to `kˣ` is `xiK ^ j`. -/
theorem theta_algebraMap (j i : ℕ) (z : kˣ) :
    ((theta k l j i (Units.map (algebraMap k l : k →* l) z) : ℂˣ) : ℂ) =
      ((xiK k l z : ℂˣ) : ℂ) ^ j := by
  rw [theta_apply, show xi l (Units.map (algebraMap k l : k →* l) z) = xiK k l z from rfl,
    pow_add, pow_mul', ← Units.val_pow_eq_pow_val (xiK k l z) (Fintype.card k - 1),
    xiK_pow_card_sub_one, Units.val_one, one_pow, mul_one]

/-- If `q + 1` does not divide `n`, then `xi ^ n` is regular. -/
theorem isRegular_xi_pow {n : ℕ} (hn : ¬ (Fintype.card k + 1) ∣ n) : IsRegular k (xi l ^ n) := by
  intro h
  apply hn
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := lˣ)
  have h1 := DFunLike.congr_fun h γ
  rw [MonoidHom.comp_apply, frobUnits_eq_pow, MonoidHom.pow_apply, MonoidHom.pow_apply, map_pow,
    ← pow_mul, mul_comm, pow_mul] at h1
  set ζ := xi l γ
  have hq : 1 ≤ Fintype.card k := Fintype.card_pos
  have h2 : (ζ ^ n) ^ (Fintype.card k - 1) = 1 := by
    have : (ζ ^ n) ^ Fintype.card k = (ζ ^ n) ^ (Fintype.card k - 1) * ζ ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel hq]
    rw [this] at h1
    exact (mul_eq_right.1 h1.symm)
  rw [← pow_mul] at h2
  have h3 := orderOf_dvd_of_pow_eq_one h2
  rw [orderOf_injective _ xi_injective γ, orderOf_eq_card_of_forall_mem_zpowers hγ,
    natCard_units_l (k := k), mul_comm n] at h3
  have hpos : 0 < Fintype.card k - 1 := by
    have := Fintype.one_lt_card (α := k); omega
  exact Nat.dvd_of_mul_dvd_mul_left hpos h3

/-- If `xi ^ n` is not regular, then it factors through the norm. -/
theorem xi_pow_eq_of_not_isRegular {n : ℕ} (hn : ¬ IsRegular k (xi l ^ n)) (x : lˣ) :
    (((xi l ^ n) x : ℂˣ) : ℂ) =
      ((xiK k l (normUnits k l x) : ℂˣ) : ℂ) ^ (n / (Fintype.card k + 1)) := by
  have hd : (Fintype.card k + 1) ∣ n := by
    by_contra hd
    exact hn (isRegular_xi_pow hd)
  obtain ⟨m, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ (Nat.succ_pos _), xiK, MonoidHom.comp_apply, map_normUnits,
    MonoidHom.pow_apply, map_pow, pow_mul, Units.val_pow_eq_pow_val]

/-- One of `theta j 0` and `theta j 1` is regular. -/
theorem exists_isRegular_theta (j : ℕ) : ∃ i < 2, IsRegular k (theta k l j i) := by
  by_contra h
  push Not at h
  have hq := Fintype.one_lt_card (α := k)
  have h0 : (Fintype.card k + 1) ∣ j := by
    by_contra hd
    exact h 0 (by norm_num) (by simpa [theta] using isRegular_xi_pow (l := l) hd)
  have h1 : (Fintype.card k + 1) ∣ j + (Fintype.card k - 1) := by
    by_contra hd
    exact h 1 (by norm_num) (by simpa [theta] using isRegular_xi_pow (l := l) hd)
  have h2 := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right h0).1 h1)
  omega

/-- For `x` not fixed by Frobenius, the values `theta j i x` sum to zero over `i < q + 1`. -/
theorem sum_theta_eq_zero (j : ℕ) {x : lˣ} (hx : frob k l x ≠ x) :
    ∑ i ∈ range (Fintype.card k + 1), ((theta k l j i x : ℂˣ) : ℂ) = 0 := by
  have hq : 1 ≤ Fintype.card k := Fintype.card_pos
  set ζ : ℂ := ((xi l x : ℂˣ) : ℂ) ^ (Fintype.card k - 1)
  have hζ : ζ ≠ 1 := by
    intro h1
    apply hx
    have h2 : xi l (x ^ (Fintype.card k - 1)) = xi l 1 := by
      rw [map_pow, map_one]
      exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact h1)
    have h3 := xi_injective h2
    rw [← coe_frobUnits, frobUnits_eq_pow, ← pow_sub_one_mul (by omega : Fintype.card k ≠ 0), h3,
      one_mul]
  have hζq : ζ ^ (Fintype.card k + 1) = 1 := by
    rw [← pow_mul, ← Units.val_pow_eq_pow_val, ← map_pow, ← natCard_units_l (k := k) (l := l), pow_card_eq_one',
      map_one, Units.val_one]
  have : ∀ i, ((theta k l j i x : ℂˣ) : ℂ) = ((xi l x : ℂˣ) : ℂ) ^ j * ζ ^ i := by
    intro i
    rw [theta_apply, pow_add, ← pow_mul, mul_comm i]
  simp_rw [this, ← Finset.mul_sum, geom_sum_eq hζ, hζq, sub_self, zero_div, mul_zero]

end Faithful

section Psi

open scoped Classical in
variable (k l) in
/-- One term of the class function `Ψ`. For regular `theta j i` it is the character of `cuspidalRep (theta j i)`. Otherwise `theta j i` factors as `μ ∘ N` and the term is `-2 μ (det g)`. -/
noncomputable def psiTerm (j i : ℕ) (g : GL (Fin 2) k) : ℂ :=
  if h : IsRegular k (theta k l j i) then (cuspidalRep (theta k l j i) h).character g
  else -2 * ((xiK k l (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) ^
    ((j + i * (Fintype.card k - 1)) / (Fintype.card k + 1))

variable (k l) in
/-- The class function `Ψ`, the sum of the terms `psiTerm j i` over `i < q + 1`. -/
noncomputable def psiSum (j : ℕ) (g : GL (Fin 2) k) : ℂ :=
  ∑ i ∈ range (Fintype.card k + 1), psiTerm k l j i g

/-- The function `psiTerm j i` is a class function. -/
theorem psiTerm_conj (j i : ℕ) (g h : GL (Fin 2) k) :
    psiTerm k l j i (h * g * h⁻¹) = psiTerm k l j i g := by
  unfold psiTerm
  split_ifs with hr
  · exact Representation.char_conj _ g h
  · rw [show Matrix.GeneralLinearGroup.det (h * g * h⁻¹) = Matrix.GeneralLinearGroup.det g by
      rw [map_mul, map_mul, map_inv, mul_comm (Matrix.GeneralLinearGroup.det h),
        mul_inv_cancel_right]]

/-- The determinant of `ellip r` is the norm of `r`. -/
theorem det_ellip (r : lˣ) : Matrix.GeneralLinearGroup.det (ellip r : GL (Fin 2) k) =
    normUnits k l r :=
  Units.ext (by simp [ellip_val, Matrix.det_fin_two_of, coe_normUnits])

/-- The value of `psiTerm j i` at `ellip r` for `r` not fixed by Frobenius. -/
theorem psiTerm_ellip (j i : ℕ) {r : lˣ} (hr : frob k l r ≠ r) :
    psiTerm k l j i (ellip r) =
      -(((theta k l j i r : ℂˣ) : ℂ) + ((theta k l j i (frobUnits k l r) : ℂˣ) : ℂ)) := by
  unfold psiTerm
  split_ifs with hreg
  · rw [character_cuspidalRep_ellip, ite_eq_right hr]
  · have hfix : theta k l j i (frobUnits k l r) = theta k l j i r := by
      have := DFunLike.congr_fun (not_not.1 hreg) r
      exact this.symm
    rw [hfix, det_ellip, theta, xi_pow_eq_of_not_isRegular hreg]
    ring

/-- The class function `Ψ` vanishes at `ellip r` for `r` not fixed by Frobenius. -/
theorem psiSum_ellip (j : ℕ) {r : lˣ} (hr : frob k l r ≠ r) :
    psiSum k l j (ellip r) = 0 := by
  have hr' : frob k l (frobUnits k l r) ≠ (frobUnits k l r : l) := by
    rw [coe_frobUnits, frob_frob]
    exact fun h => hr h.symm
  unfold psiSum
  simp_rw [psiTerm_ellip j _ hr, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    sum_theta_eq_zero j hr, sum_theta_eq_zero j hr', add_zero, neg_zero]

/-- The class function `Ψ` vanishes at every element that is not triangulable. -/
theorem psiSum_eq_zero_of_not_isTriang (j : ℕ) {g : GL (Fin 2) k} (hg : ¬ IsTriang g) :
    psiSum k l j g = 0 := by
  have hroot : ∀ e : k,
      e ^ 2 - (g.1 0 0 + g.1 1 1) * e + (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) ≠ 0 :=
    fun e he => hg (isTriang_of_root g he)
  obtain ⟨h, r, hr, rfl⟩ := exists_conj_ellip (l := l) g hroot
  unfold psiSum
  simp_rw [psiTerm_conj]
  exact psiSum_ellip j hr

/-- The determinant of `unip c` is `1`. -/
theorem det_unip (c : k) : Matrix.GeneralLinearGroup.det (GL2.unip c) = 1 :=
  Units.ext (by simp [GL2.unip_val, Matrix.det_fin_two_of])

/-- In a cuspidal representation, a sum of the operators `σ g⁻¹` weighted by a function of `det g` vanishes. -/
theorem sum_det_smul_eq_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ (GL (Fin 2) k) W}
    (hσ : ∀ w : W, (∀ c : k, σ (GL2.unip c) w = w) → w = 0) (F : kˣ → ℂ) :
    ∑ g : GL (Fin 2) k, F (Matrix.GeneralLinearGroup.det g) • σ g⁻¹ = 0 := by
  ext v
  rw [LinearMap.sum_apply, LinearMap.zero_apply]
  apply hσ
  intro c
  rw [map_sum]
  simp_rw [LinearMap.smul_apply, map_smul, ← mul_apply_eq_comp, ← map_mul]
  refine Fintype.sum_equiv (Equiv.mulRight (GL2.unip c)⁻¹) _ _ (fun g => ?_)
  simp only [Equiv.coe_mulRight, mul_inv_rev, inv_inv, map_mul, map_inv, det_unip, inv_one,
    mul_one]

/-- The character version of `sum_det_smul_eq_zero`. -/
theorem sum_det_mul_char_eq_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ (GL (Fin 2) k) W}
    (hσ : ∀ w : W, (∀ c : k, σ (GL2.unip c) w = w) → w = 0) (F : kˣ → ℂ) :
    ∑ g : GL (Fin 2) k, F (Matrix.GeneralLinearGroup.det g) * σ.character g⁻¹ = 0 := by
  have := congrArg (LinearMap.trace ℂ W) (sum_det_smul_eq_zero hσ F)
  rw [map_sum, map_zero] at this
  simpa only [map_smul, smul_eq_mul, Representation.character] using this

open scoped Classical in
/-- The inner product of `psiTerm j i` with the character of an irreducible cuspidal representation `σ`. It is `|G|` if `theta j i` is regular and `σ` is isomorphic to `cuspidalRep (theta j i)`, and `0` otherwise. -/
theorem sum_psiTerm_mul_char (j i : ℕ) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ (GL (Fin 2) k) W) [σ.IsIrreducible]
    (hσ : ∀ w : W, (∀ c : k, σ (GL2.unip c) w = w) → w = 0) :
    ∑ g : GL (Fin 2) k, psiTerm k l j i g * σ.character g⁻¹ =
      (Nat.card (GL (Fin 2) k) : ℂ) * if ∃ h : IsRegular k (theta k l j i),
        Nonempty (σ.Equiv (cuspidalRep (theta k l j i) h)) then 1 else 0 := by
  have hG : (Nat.card (GL (Fin 2) k) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  by_cases hreg : IsRegular k (theta k l j i)
  · have : Invertible (Nat.card (GL (Fin 2) k) : ℂ) := invertibleOfNonzero hG
    have horth := Representation.char_orthonormal (cuspidalRep (theta k l j i) hreg) σ
    simp only [psiTerm, dite_eq_left hreg]
    rw [eq_comm, ← eq_inv_mul_iff_mul_eq₀ hG, horth]
    split_ifs with h1 h2 h2
    · simp
    · obtain ⟨_, e⟩ := h1
      exact (h2 e).elim
    · exact (h1 ⟨hreg, h2⟩).elim
    · simp
  · have hB : ¬ ∃ h : IsRegular k (theta k l j i),
        Nonempty (σ.Equiv (cuspidalRep (theta k l j i) h)) := fun ⟨h, _⟩ => hreg h
    rw [ite_eq_right hB, mul_zero]
    simp only [psiTerm, dite_eq_right hreg]
    exact sum_det_mul_char_eq_zero hσ
      (fun z => -2 * ((xiK k l z : ℂˣ) : ℂ) ^ ((j + i * (Fintype.card k - 1)) /
        (Fintype.card k + 1)))

open scoped Classical in
/-- The inner product of `Ψ` with the character of an irreducible cuspidal representation `σ` counts the indices `i` with `σ` isomorphic to `cuspidalRep (theta j i)`. -/
theorem sum_psiSum_mul_char (j : ℕ) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ (GL (Fin 2) k) W) [σ.IsIrreducible]
    (hσ : ∀ w : W, (∀ c : k, σ (GL2.unip c) w = w) → w = 0) :
    ∑ g : GL (Fin 2) k, psiSum k l j g * σ.character g⁻¹ =
      (Nat.card (GL (Fin 2) k) : ℂ) * ((range (Fintype.card k + 1)).filter fun i =>
        ∃ h : IsRegular k (theta k l j i),
          Nonempty (σ.Equiv (cuspidalRep (theta k l j i) h))).card := by
  simp_rw [psiSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [sum_psiTerm_mul_char j _ σ hσ, ← Finset.mul_sum]
  rw [Finset.sum_boole]

end Psi

section Main

open scoped Classical in
/-- **Exhaustion.** Every irreducible representation of `GL_2(k)` with no nonzero vector fixed by the upper unipotent matrices `GL2.unip c` is isomorphic to `cuspidalRep θ` for some regular character `θ` of `lˣ`. -/
theorem exists_equiv_cuspidalRep {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin 2) k) V) [π.IsIrreducible]
    (hπ : ∀ v : V, (∀ c : k, π (GL2.unip c) v = v) → v = 0) :
    ∃ (θ : lˣ →* ℂˣ) (hθ : IsRegular k θ), Nonempty ((cuspidalRep θ hθ).Equiv π) := by
  have : FiniteDimensional ℂ V := π.asModuleEquiv.finiteDimensional
  obtain ⟨j, hj⟩ := exists_central_exp (l := l) π
  obtain ⟨i₀, hi₀, h₀⟩ := exists_isRegular_theta (k := k) (l := l) j
  set ρ := cuspidalRep (theta k l j i₀) h₀ with hρdef
  have hρ : ∀ z : kˣ, ρ (scal z) = ((xiK k l z : ℂˣ) : ℂ) ^ j • 1 := by
    intro z
    rw [← theta_algebraMap j i₀ z]
    exact cuspidalRep_scalar h₀ z
  have hρc : ∀ w, (∀ c : k, ρ (GL2.unip c) w = w) → w = 0 := cuspidalRep_cuspidal h₀
  have hcmp : (Module.finrank ℂ (kˣ → ℂ) : ℂ) * ∑ g, psiSum k l j g * π.character g⁻¹ =
      Module.finrank ℂ V * ∑ g, psiSum k l j g * ρ.character g⁻¹ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : IsTriang g⁻¹
    · have := finrank_mul_char_eq_of_isTriang hπ hρc hj hρ hg
      linear_combination psiSum k l j g * this
    · have hg' : ¬ IsTriang g := fun h => hg (by simpa using h.inv)
      rw [psiSum_eq_zero_of_not_isTriang j hg']
      ring
  rw [sum_psiSum_mul_char j π hπ, sum_psiSum_mul_char j ρ hρc] at hcmp
  have hpos : ((range (Fintype.card k + 1)).filter fun i => ∃ h : IsRegular k (theta k l j i),
      Nonempty (ρ.Equiv (cuspidalRep (theta k l j i) h))).card ≠ 0 := by
    refine Finset.card_ne_zero.2 ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, h₀, ?_⟩⟩
    · have := Fintype.card_pos (α := k)
      omega
    · exact ⟨Representation.Equiv.refl _⟩
  obtain ⟨v, hv⟩ := exists_ne_zero_of_isIrreducible (π := π)
  have : Nontrivial V := ⟨⟨v, 0, hv⟩⟩
  have hV : Module.finrank ℂ V ≠ 0 := Module.finrank_pos.ne'
  have hG : Nat.card (GL (Fin 2) k) ≠ 0 := Nat.card_pos.ne'
  have hne : ((range (Fintype.card k + 1)).filter fun i => ∃ h : IsRegular k (theta k l j i),
      Nonempty (π.Equiv (cuspidalRep (theta k l j i) h))).card ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, mul_zero, mul_zero] at hcmp
    exact mul_ne_zero (Nat.cast_ne_zero.2 hV)
      (mul_ne_zero (Nat.cast_ne_zero.2 hG) (Nat.cast_ne_zero.2 hpos)) hcmp.symm
  obtain ⟨i, hi⟩ := Finset.card_ne_zero.1 hne
  obtain ⟨-, h, ⟨e⟩⟩ := Finset.mem_filter.1 hi
  exact ⟨theta k l j i, h, ⟨e.symm⟩⟩

end Main

end Langlands.FiniteGL2
