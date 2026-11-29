/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.SupercuspidalLFactor
import Langlands.Local.PSInputPropsProof
import Langlands.Local.PSStGoodVectorProof
import Langlands.Local.GL1Epsilon
import Langlands.Smooth.CuspidalCoefficients
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-!
# The zeta integrals of a supercuspidal representation of GL(2)

Let $K$ be a nonarchimedean local field with residue field of $q$ elements, $\varpi$ a uniformizer and $\pi$ an irreducible admissible supercuspidal representation of $GL_2(K)$. This file proves `Langlands.LocalGL2.SupercuspidalZetaLaurent`: each zeta integral $Z(\Phi, s, f)$ of $\pi$ is a Laurent polynomial in $X = q^{-s}$ for $\mathrm{Re}(s)$ large. With `Langlands.LocalGL2.supercuspidalLFactor_of_zetaLaurent` this gives `Langlands.LocalGL2.SupercuspidalLFactor`: $L(s, \pi) = 1$.

## Main results

* `Langlands.LocalGL2.sczl_center`: Schur's lemma for the centre. Each central element acts by a scalar.
* `Langlands.LocalGL2.sczl_support`: a coefficient $f(g) = \lambda(\pi(g) v)$ is supported on $C \varpi^{\mathbb{Z}}$ for a compact set $C$.
* `Langlands.LocalGL2.sczl_map_mul_unipotent`: the right multiplication by an element of $N$ preserves the Haar measure of $M_2(K)$.
* `Langlands.LocalGL2.supercuspidalZetaLaurent_holds`: the input `Langlands.LocalGL2.SupercuspidalZetaLaurent`.
* `Langlands.LocalGL2.supercuspidalLFactor_holds`: the input `Langlands.LocalGL2.SupercuspidalLFactor`.
* `Langlands.LocalGL2.sczl_struct`: the shape of a supercuspidal coefficient.
* `Langlands.LocalGL2.sczl_integrable`: the truncated integrals converge for $\mathrm{Re}(s)$ large.
* `Langlands.LocalGL2.sczl_vanish`: the truncated integrals vanish.
* `Langlands.LocalGL2.gl2OddInputs_of_four`: `Langlands.LocalGL2.GL2OddInputs` from the four remaining inputs.
* `Langlands.localLanglandsGL2_odd_of_four`: `Langlands.LocalLanglandsGL2Odd` from the four remaining inputs.

## Proof

Write $F_s(x) = f(x) |\det x|^{s - 3/2}$ for $x$ invertible and $F_s(x) = 0$ otherwise, so that $Z(\Phi, s, f) = \int \Phi F_s$.

1. Schur's lemma gives $c \neq 0$ with $\pi(\varpi) = c$. A coefficient is supported on the set of the $x = \varpi^j y$ with $y$ in a compact set $C$, and there $f(x) = c^j f(y)$. So $|F_s|$ is bounded on each bounded set of $M_2(K)$ for $\mathrm{Re}(s)$ large, and $F_s$ is integrable there.
2. Let $M \in \mathbb{Z}$ and let $L_M$ be the set of the $x$ with $\mathrm{ord}(\det x) \ge M$. The linear form $v \mapsto \int_{L_M} F_s$ is invariant under $N$, because the right multiplication by $n \in N$ preserves the Haar measure and $L_M$. Supercuspidal representations have zero Jacquet module (`Langlands.LocalGL2.psSupercuspidalJacquet_holds`), so this linear form is $0$.
3. Choose $M$ such that $\Phi = \Phi(0)$ on the part of $L_M$ where $f \neq 0$. Then $\int_{L_M} \Phi F_s = \Phi(0) \int_{L_M} F_s = 0$. The support of $\Phi$ is bounded, so outside $L_M$ only the finitely many shells $\mathrm{ord}(\det x) = m$ with $m_0 \le m < M$ remain. On the shell $m$ the factor $|\det x|^{s - 3/2}$ is $(q^{-(s - 3/2)})^m$. This gives a Laurent polynomial in $q^{-s}$.

The invariance of the Haar measure under the right multiplication by $n \in N$ uses the modulus character $g \mapsto$ `addEquivAddHaarChar` of $x \mapsto x g$. It is a homomorphism to a commutative group, and each element of $N$ is a commutator $t n' t^{-1} n'^{-1}$ with $t$ diagonal.

## References

* R. Godement, H. Jacquet, Zeta functions of simple algebras, LNM 260, Springer, 1972, theorem 3.3 and proposition 4.4.
* C. J. Bushnell, G. Henniart, The local Langlands conjecture for GL(2), Grundlehren 335, Springer, 2006, section 24.2.
-/

namespace Langlands

universe u

open MeasureTheory ValuativeRel GL2 LocalGL1

open scoped Pointwise

namespace LocalGL2

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

section Center

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The scalar matrices commute with each element of $GL_2(K)$. -/
theorem sczl_scalar_comm (z : Kˣ) (g : GL (Fin 2) K) :
    scalarGL K 2 z * g = g * scalarGL K 2 z := by
  refine Units.ext ?_
  change Matrix.scalar (Fin 2) (z : K) * g.1 = g.1 * Matrix.scalar (Fin 2) (z : K)
  exact (Matrix.scalar_commute (z : K) (fun r => Commute.all _ r) g.1)

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
/-- **Schur's lemma for the centre.** In an irreducible admissible representation of $GL_2(K)$, each central element $z$ acts by a scalar. The space $V^U$ for the stabilizer $U$ of a vector $v \neq 0$ is finite dimensional and stable under $\pi(z)$, so $\pi(z)$ has an eigenvector. Its eigenspace is stable and nonzero, so it is $V$. -/
theorem sczl_center (π : IrrRep (GL (Fin 2) K)) (z : Kˣ) :
    ∃ c : ℂ, ∀ w, π.1.ρ (scalarGL K 2 z) w = c • w := by
  obtain ⟨hirr, hadm⟩ := π.2
  have := hirr.1
  obtain ⟨v, hv⟩ := exists_ne (0 : π.1.V)
  set W := fixedVectors π.1.ρ (vecStabilizer π.1.ρ v) with hW
  have hfd : FiniteDimensional ℂ W := hadm _ (π.1.smooth v)
  have hmaps : ∀ w ∈ W, π.1.ρ (scalarGL K 2 z) w ∈ W := by
    intro w hw u hu
    rw [← mul_apply_eq_comp, ← map_mul, ← sczl_scalar_comm, map_mul, mul_apply_eq_comp,
      hw u hu]
  let T : Module.End ℂ W := (π.1.ρ (scalarGL K 2 z)).restrict hmaps
  have hvW : v ∈ W := fun u hu => hu
  have : Nontrivial W := ⟨⟨⟨v, hvW⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  refine ⟨c, ?_⟩
  have hst : IsStableSubspace π.1.ρ (Module.End.eigenspace (π.1.ρ (scalarGL K 2 z)) c) := by
    intro h x hx
    rw [Submodule.mem_comap, Module.End.mem_eigenspace_iff]
    rw [Module.End.mem_eigenspace_iff] at hx
    rw [← mul_apply_eq_comp, ← map_mul, sczl_scalar_comm, map_mul, mul_apply_eq_comp, hx,
      map_smul]
  have hwmem : (w : π.1.V) ∈ Module.End.eigenspace (π.1.ρ (scalarGL K 2 z)) c := by
    rw [Module.End.mem_eigenspace_iff]
    have := congrArg Subtype.val hw.apply_eq_smul
    simpa [T] using this
  rcases hirr.2 _ hst with h | h
  · rw [h, Submodule.mem_bot] at hwmem
    exact (hw.2 (Subtype.ext hwmem)).elim
  · intro x
    have : x ∈ Module.End.eigenspace (π.1.ρ (scalarGL K 2 z)) c := h ▸ Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.1 this

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
/-- The scalar of a central element is not zero. -/
theorem sczl_center_ne_zero (π : IrrRep (GL (Fin 2) K)) {z : Kˣ} {c : ℂ}
    (hc : ∀ w, π.1.ρ (scalarGL K 2 z) w = c • w) : c ≠ 0 := by
  have := π.2.1.1
  obtain ⟨v, hv⟩ := exists_ne (0 : π.1.V)
  rintro rfl
  have h := hc (π.1.ρ ((scalarGL K 2 z)⁻¹) v)
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, zero_smul] at h
  exact hv h

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
/-- The powers of a central element act by the powers of its scalar. -/
theorem sczl_center_zpow (π : IrrRep (GL (Fin 2) K)) {z : Kˣ} {c : ℂ}
    (hc : ∀ w, π.1.ρ (scalarGL K 2 z) w = c • w) (j : ℤ) (w : π.1.V) :
    π.1.ρ (scalarGL K 2 (z ^ j)) w = c ^ j • w := by
  have hc0 := sczl_center_ne_zero π hc
  have hnat : ∀ n : ℕ, ∀ w, π.1.ρ (scalarGL K 2 (z ^ n)) w = c ^ n • w := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      rw [pow_succ, map_mul, map_mul, mul_apply_eq_comp, hc, map_smul, ih, smul_smul, pow_succ,
        mul_comm]
  rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, hnat]
  · rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    have h1 : π.1.ρ (scalarGL K 2 (z ^ n)) (π.1.ρ (scalarGL K 2 (z ^ n)⁻¹) w) = w := by
      rw [map_inv]
      exact Representation.self_inv_apply _ _ _
    rw [hnat] at h1
    have hcn : c ^ n ≠ 0 := pow_ne_zero _ hc0
    calc _ = (c ^ n)⁻¹ • (c ^ n • π.1.ρ (scalarGL K 2 (z ^ n)⁻¹) w) := by
          rw [smul_smul, inv_mul_cancel₀ hcn, one_smul]
      _ = _ := by rw [h1]

end Center

section Support

/-- A scalar matrix $w \cdot 1$ with $\mathrm{ord}(w) = 0$ is in $GL_2(\mathcal{O}_K)$. -/
theorem sczl_scalar_mem_maxCompact {w : Kˣ} (hw : ord K (w : K) = 0) :
    scalarGL K 2 w ∈ maxCompact K := by
  have h1 : ∀ y : Kˣ, ord K (y : K) = 0 → IsIntegralMatrix (scalarGL K 2 y).1 := by
    intro y hy i j
    change valuation K (Matrix.scalar (Fin 2) (y : K) i j) ≤ 1
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
      exact ((valuation_eq_one_iff y.ne_zero).2 hy).le
    · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij]
  refine ⟨h1 w hw, ?_⟩
  rw [← map_inv]
  refine h1 w⁻¹ ?_
  rw [Units.val_inv_eq_inv_val, ord_inv w.ne_zero, hw, neg_zero]

/-- **The support of a coefficient.** If $\pi$ is supercuspidal, then for each $v$ and each smooth $\lambda$ there is a compact set $C$ such that $f(g) = \lambda(\pi(g) v) \neq 0$ implies $g = y \varpi^j$ with $y \in C$ and $j \in \mathbb{Z}$. -/
theorem sczl_support (π : SmoothRep (GL (Fin 2) K)) (hsc : π.IsSupercuspidal (scalarGL K 2))
    (v : π.V) (l : smoothVectors π.ρ.dual) :
    ∃ C : Set (GL (Fin 2) K), IsCompact C ∧ ∀ g, π.coeff v l g ≠ 0 →
      ∃ y ∈ C, ∃ j : ℤ, g = y * scalarGL K 2 (unif K ^ j) := by
  obtain ⟨C₀, hC₀, hsupp⟩ := hsc v l
  refine ⟨C₀ * (maxCompact K : Set (GL (Fin 2) K)), hC₀.mul isCompact_maxCompact,
    fun g hg => ?_⟩
  obtain ⟨c, hc, z, rfl⟩ := hsupp g hg
  refine ⟨c * scalarGL K 2 (z * unif K ^ (-ord K (z : K))),
    Set.mul_mem_mul hc (sczl_scalar_mem_maxCompact (ord_mul_unif_zpow z)), ord K (z : K), ?_⟩
  rw [mul_assoc, ← map_mul, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

end Support

section RightMul

/-- The right multiplication $x \mapsto x g$ as a continuous additive equivalence of $M_2(K)$. -/
noncomputable def sczlRight (g : GL (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K ≃ₜ+ Matrix (Fin 2) (Fin 2) K where
  toFun x := x * g.1
  invFun x := x * (g⁻¹).1
  left_inv x := by
    change x * g.1 * (g⁻¹).1 = x
    rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  right_inv x := by
    change x * (g⁻¹).1 * g.1 = x
    rw [Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  map_add' x y := Matrix.add_mul _ _ _
  continuous_toFun := continuous_id.matrix_mul continuous_const
  continuous_invFun := continuous_id.matrix_mul continuous_const

/-- The modulus of the right multiplication by $g$. -/
noncomputable def sczlMod (g : GL (Fin 2) K) : NNReal :=
  letI := matrixBorel K 2
  haveI : BorelSpace (Matrix (Fin 2) (Fin 2) K) := ⟨rfl⟩
  haveI : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → K))
  addEquivAddHaarChar (sczlRight g)

/-- The modulus is multiplicative. -/
theorem sczlMod_mul (g h : GL (Fin 2) K) : sczlMod (g * h) = sczlMod g * sczlMod h := by
  let := matrixBorel K 2
  have : BorelSpace (Matrix (Fin 2) (Fin 2) K) := ⟨rfl⟩
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → K))
  have e : sczlRight (g * h) = (sczlRight g).trans (sczlRight h) := by
    ext x : 1
    change x * (g * h).1 = x * g.1 * h.1
    rw [Units.val_mul, Matrix.mul_assoc]
  unfold sczlMod
  rw [e, addEquivAddHaarChar_trans]

/-- The modulus of $1$ is $1$. -/
theorem sczlMod_one : sczlMod (1 : GL (Fin 2) K) = 1 := by
  let := matrixBorel K 2
  have : BorelSpace (Matrix (Fin 2) (Fin 2) K) := ⟨rfl⟩
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → K))
  have e : sczlRight (1 : GL (Fin 2) K) = ContinuousAddEquiv.refl _ := by
    ext x : 1
    change x * (1 : GL (Fin 2) K).1 = x
    rw [Units.val_one, Matrix.mul_one]
  unfold sczlMod
  rw [e, addEquivAddHaarChar_refl]

/-- The modulus of a commutator is $1$. -/
theorem sczlMod_commutator (g h : GL (Fin 2) K) : sczlMod (g * h * g⁻¹ * h⁻¹) = 1 := by
  have hg : sczlMod g * sczlMod g⁻¹ = 1 := by rw [← sczlMod_mul, mul_inv_cancel, sczlMod_one]
  have hh : sczlMod h * sczlMod h⁻¹ = 1 := by rw [← sczlMod_mul, mul_inv_cancel, sczlMod_one]
  rw [sczlMod_mul, sczlMod_mul, sczlMod_mul]
  calc _ = (sczlMod g * sczlMod g⁻¹) * (sczlMod h * sczlMod h⁻¹) := by ring
    _ = 1 := by rw [hg, hh, one_mul]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- An element of $N$ is $n(x)$ for its upper right entry $x$. -/
theorem sczl_eq_unip {n : GL (Fin 2) K} (hn : n ∈ unipotent K) : n = unip (n.1 0 1) := by
  obtain ⟨h10, h00, h11⟩ := hn
  refine Units.ext ?_
  rw [unip_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10, h00, h11]

/-- Each element of $N$ is a commutator: $n(x) = t \, n(y) \, t^{-1} \, n(y)^{-1}$ with $t = \mathrm{diag}(\varpi, 1)$ and $y = x / (\varpi - 1)$. -/
theorem sczl_unip_eq_commutator (x : K) :
    ∃ g h : GL (Fin 2) K, unip x = g * h * g⁻¹ * h⁻¹ := by
  have hϖ : (unif K : K) - 1 ≠ 0 := by
    intro h
    have h1 : (unif K : K) = 1 := sub_eq_zero.1 h
    have := ord_unif (K := K)
    rw [h1, ord_one] at this
    exact zero_ne_one this
  set t : GL (Fin 2) K := ((diagTorusHom (unif K, 1) : torus K) : GL (Fin 2) K)
  refine ⟨t, unip (x / ((unif K : K) - 1)), ?_⟩
  have ht : t * unip (x / ((unif K : K) - 1)) * t⁻¹ =
      unip ((unif K : K) * (x / ((unif K : K) - 1)) / ((1 : Kˣ) : K)) := by
    rw [diagTorusHom_mul_unip, mul_inv_cancel_right]
  have hinv : (unip (x / ((unif K : K) - 1)))⁻¹ = unip (-(x / ((unif K : K) - 1))) := by
    rw [inv_eq_of_mul_eq_one_right]
    rw [← unip_add, add_neg_cancel, unip_zero]
  rw [ht, hinv, ← unip_add, Units.val_one, div_one]
  congr 1
  field_simp
  ring

/-- **The right multiplication by an element of $N$ preserves the Haar measure** of $M_2(K)$. -/
theorem sczl_map_mul_unipotent {n : GL (Fin 2) K} (hn : n ∈ unipotent K) :
    letI := matrixBorel K 2
    MeasurePreserving (fun x : Matrix (Fin 2) (Fin 2) K => x * n.1) (matrixHaar K 2)
      (matrixHaar K 2) := by
  let := matrixBorel K 2
  have : BorelSpace (Matrix (Fin 2) (Fin 2) K) := ⟨rfl⟩
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → K))
  have : (matrixHaar K 2).IsAddHaarMeasure := by unfold matrixHaar; infer_instance
  have : (matrixHaar K 2).Regular := by unfold matrixHaar; infer_instance
  have hmod : sczlMod n = 1 := by
    obtain ⟨g, h, e⟩ := sczl_unip_eq_commutator (n.1 0 1)
    rw [sczl_eq_unip hn, e, sczlMod_commutator]
  have key := addEquivAddHaarChar_smul_map (matrixHaar K 2) (sczlRight n)
  change sczlMod n • _ = _ at key
  rw [hmod, one_smul] at key
  exact ⟨(sczlRight n).continuous.measurable, key⟩

end RightMul

section Boxes

open Topology Filter

variable (K) in
/-- The box of the matrices with entries in $\varpi^N \mathcal{O}_K$. -/
def sczlBox (N : ℤ) : Set (Matrix (Fin 2) (Fin 2) K) :=
  {x | ∀ i j, x i j ∈ ordBall K N}

variable (K) in
/-- The set of the matrices $x$ with $\det x = 0$ or $\mathrm{ord}(\det x) \ge M$. -/
def sczlLev (M : ℤ) : Set (Matrix (Fin 2) (Fin 2) K) :=
  {x | x.det ∈ ordBall K M}

/-- The box is a product of balls. -/
theorem sczlBox_eq (N : ℤ) :
    sczlBox K N = Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 => ordBall K N := by
  ext x
  exact ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩

/-- The boxes are compact. -/
theorem isCompact_sczlBox (N : ℤ) : IsCompact (sczlBox K N) := by
  rw [sczlBox_eq]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_ordBall N

/-- The boxes are open. -/
theorem isOpen_sczlBox (N : ℤ) : IsOpen (sczlBox K N) := by
  rw [sczlBox_eq]
  exact isOpen_set_pi Set.finite_univ fun _ _ =>
    isOpen_set_pi Set.finite_univ fun _ _ => isOpen_ordBall N

/-- The boxes get smaller when $N$ increases. -/
theorem sczlBox_anti {M N : ℤ} (h : M ≤ N) : sczlBox K N ⊆ sczlBox K M :=
  fun _ hx i j => ordBall_anti h (hx i j)

/-- The sets $\mathrm{ord}(\det x) \ge M$ get smaller when $M$ increases. -/
theorem sczlLev_anti {M N : ℤ} (h : M ≤ N) : sczlLev K N ⊆ sczlLev K M :=
  fun _ hx => ordBall_anti h hx

/-- The sets $\mathrm{ord}(\det x) \ge M$ are closed. -/
theorem isClosed_sczlLev (M : ℤ) : IsClosed (sczlLev K M) :=
  (isCompact_ordBall M).isClosed.preimage continuous_id.matrix_det

/-- A matrix with entries in $\varpi^N \mathcal{O}_K$ has $\mathrm{ord}(\det x) \ge 2N$. -/
theorem sczlBox_subset_lev (N : ℤ) : sczlBox K N ⊆ sczlLev K (2 * N) := by
  intro x hx
  change x.det ∈ ordBall K (2 * N)
  rw [Matrix.det_fin_two, sub_eq_add_neg, two_mul]
  exact add_mem_ordBall (mul_mem_ordBall_add (hx 0 0) (hx 1 1))
    (neg_mem_ordBall (mul_mem_ordBall_add (hx 0 1) (hx 1 0)))

/-- Each compact set of $M_2(K)$ is in a box. -/
theorem sczl_exists_box_superset {S : Set (Matrix (Fin 2) (Fin 2) K)} (hS : IsCompact S) :
    ∃ N : ℤ, S ⊆ sczlBox K N := by
  have hcov : S ⊆ ⋃ N : ℤ, sczlBox K N := by
    intro x _
    choose f hf using fun p : Fin 2 × Fin 2 => exists_mem_ordBall (x p.1 p.2)
    refine Set.mem_iUnion.2 ⟨-∑ p, |f p|, fun i j => ordBall_anti ?_ (hf (i, j))⟩
    have h1 : |f (i, j)| ≤ ∑ p, |f p| :=
      Finset.single_le_sum (f := fun p => |f p|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))
    have h2 := neg_abs_le (f (i, j))
    linarith
  refine hS.elim_directed_cover _ (fun N => isOpen_sczlBox N) hcov ?_
  intro M N
  exact ⟨min M N, sczlBox_anti (min_le_left M N), sczlBox_anti (min_le_right M N)⟩

/-- The boxes form a basis of the neighbourhoods of $0$. -/
theorem sczl_exists_box_subset {S : Set (Matrix (Fin 2) (Fin 2) K)} (hS : S ∈ 𝓝 0) :
    ∃ N : ℤ, sczlBox K N ⊆ S := by
  by_contra! h
  choose x hxB hxS using fun n : ℕ => Set.not_subset.1 (h n)
  have ht : Tendsto x atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    intro T hT
    obtain ⟨N, hN⟩ := exists_ordBall_subset hT
    rw [Filter.mem_map, Filter.mem_atTop_sets]
    refine ⟨N.toNat, fun n hn => hN (ordBall_anti ?_ (hxB n i j))⟩
    omega
  obtain ⟨n, hn⟩ := (ht.eventually_mem hS).exists
  exact hxS n hn

end Boxes

section Integrand

open Topology Filter

variable (π : SmoothRep (GL (Fin 2) K)) (l : Module.Dual ℂ π.V)

/-- A matrix coefficient is locally constant, so it is continuous. -/
theorem sczl_continuous_coeff (u : π.V) : Continuous (π.coeff u l) := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  have hH : IsOpen (vecStabilizer π.ρ u : Set (GL (Fin 2) K)) := π.smooth u
  have h1 : (vecStabilizer π.ρ u : Set (GL (Fin 2) K)) ∈ 𝓝 (g⁻¹ * g) := by
    rw [inv_mul_cancel]
    exact hH.mem_nhds (vecStabilizer π.ρ u).one_mem
  refine (continuousAt_const : ContinuousAt (fun _ => π.coeff u l g) g).congr ?_
  filter_upwards [(continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds h1]
    with g' hg'
  obtain ⟨k, hk, rfl⟩ : ∃ k ∈ vecStabilizer π.ρ u, g' = g * k := ⟨g⁻¹ * g', hg', by group⟩
  change l (π.ρ g u) = l (π.ρ (g * k) u)
  rw [map_mul, mul_apply_eq_comp, hk]

open scoped Classical in
/-- The coefficient $f(x) = \lambda(\pi(x) u)$ on the invertible matrices, extended by $0$. -/
noncomputable def sczlG (u : π.V) (x : Matrix (Fin 2) (Fin 2) K) : ℂ :=
  if h : IsUnit x.det then π.coeff u l (Matrix.nonsingInvUnit x h) else 0

open scoped Classical in
/-- The integrand $F_s(x) = f(x) |\det x|^{s - 3/2}$ of the zeta integrals, extended by $0$. -/
noncomputable def sczlF (u : π.V) (s : ℂ) (x : Matrix (Fin 2) (Fin 2) K) : ℂ :=
  if h : IsUnit x.det then π.coeff u l (Matrix.nonsingInvUnit x h) *
    (normAbs K x.det : ℂ) ^ (s + (((2 : ℕ) : ℂ) - 1) / 2 - ((2 : ℕ) : ℂ)) else 0

/-- The integrand is the coefficient times $|\det x|^{s - 3/2}$. -/
theorem sczlF_eq (u : π.V) (s : ℂ) (x : Matrix (Fin 2) (Fin 2) K) :
    sczlF π l u s x = sczlG π l u x *
      (normAbs K x.det : ℂ) ^ (s + (((2 : ℕ) : ℂ) - 1) / 2 - ((2 : ℕ) : ℂ)) := by
  unfold sczlF sczlG
  split_ifs <;> simp

/-- The zeta integral is the integral of $\Phi F_s$. -/
theorem gjZeta_eq_sczlF (Φ : Matrix (Fin 2) (Fin 2) K → ℂ) (v : π.V) (s : ℂ) :
    gjZeta K π Φ v l s = letI := matrixBorel K 2
      ∫ x, Φ x * sczlF π l v s x ∂(matrixHaar K 2) := by
  unfold gjZeta sczlF
  congr 1
  funext x
  split_ifs <;> simp [mul_assoc]

/-- The integrand is linear in the vector: sums. -/
theorem sczlF_add (u u' : π.V) (s : ℂ) (x : Matrix (Fin 2) (Fin 2) K) :
    sczlF π l (u + u') s x = sczlF π l u s x + sczlF π l u' s x := by
  unfold sczlF
  split_ifs <;> simp [SmoothRep.coeff, add_mul]

/-- The integrand is linear in the vector: differences. -/
theorem sczlF_sub (u u' : π.V) (s : ℂ) (x : Matrix (Fin 2) (Fin 2) K) :
    sczlF π l (u - u') s x = sczlF π l u s x - sczlF π l u' s x := by
  unfold sczlF
  split_ifs <;> simp [SmoothRep.coeff, sub_mul]

/-- The integrand is linear in the vector: scalars. -/
theorem sczlF_smul (a : ℂ) (u : π.V) (s : ℂ) (x : Matrix (Fin 2) (Fin 2) K) :
    sczlF π l (a • u) s x = a * sczlF π l u s x := by
  unfold sczlF
  split_ifs <;> simp [SmoothRep.coeff, mul_assoc]

/-- The integrand of $0$ is $0$. -/
theorem sczlF_zero (s : ℂ) (x : Matrix (Fin 2) (Fin 2) K) : sczlF π l 0 s x = 0 := by
  unfold sczlF
  split_ifs <;> simp [SmoothRep.coeff]

/-- For $\det n = 1$ the integrand of $\pi(n) u$ is the right translate by $n$ of the integrand of $u$. -/
theorem sczlF_rho {n : GL (Fin 2) K} (hn : n.1.det = 1) (u : π.V) (s : ℂ)
    (x : Matrix (Fin 2) (Fin 2) K) :
    sczlF π l (π.ρ n u) s x = sczlF π l u s (x * n.1) := by
  have hd : (x * n.1).det = x.det := by rw [Matrix.det_mul, hn, mul_one]
  unfold sczlF
  by_cases h : IsUnit x.det
  · have h' : IsUnit (x * n.1).det := hd ▸ h
    simp only [h, h', ↓reduceDIte]
    have e : Matrix.nonsingInvUnit (x * n.1) h' = Matrix.nonsingInvUnit x h * n := Units.ext rfl
    rw [e, hd]
    simp only [SmoothRep.coeff, map_mul, mul_apply_eq_comp]
  · have h' : ¬ IsUnit (x * n.1).det := hd ▸ h
    simp only [h, h', ↓reduceDIte]

/-- The integrand is locally constant near each invertible matrix. -/
theorem sczlF_eventually_eq (u : π.V) (s : ℂ) {x₀ : Matrix (Fin 2) (Fin 2) K}
    (hx₀ : IsUnit x₀.det) : ∀ᶠ x in 𝓝 x₀, sczlF π l u s x = sczlF π l u s x₀ := by
  have hH : IsOpen (vecStabilizer π.ρ u : Set (GL (Fin 2) K)) := π.smooth u
  have hN1 := nonsingInvUnit_mem_nhds (hH.mem_nhds (vecStabilizer π.ρ u).one_mem)
  have hN2 : {x : Matrix (Fin 2) (Fin 2) K | valuation K (x.det - 1) < 1} ∈ 𝓝 1 :=
    ((isOpen_valuation_sub_lt 1 1).preimage continuous_id.matrix_det).mem_nhds (by simp)
  set g₀ := Matrix.nonsingInvUnit x₀ hx₀
  have hg₀ : g₀.1 = x₀ := rfl
  have hφ0 : (g₀⁻¹).1 * x₀ = 1 := by
    rw [← hg₀, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hmem : {x | ∃ h : IsUnit x.det, Matrix.nonsingInvUnit x h ∈ vecStabilizer π.ρ u} ∩
      {x : Matrix (Fin 2) (Fin 2) K | valuation K (x.det - 1) < 1} ∈ 𝓝 ((g₀⁻¹).1 * x₀) := by
    rw [hφ0]
    exact Filter.inter_mem hN1 hN2
  filter_upwards [(continuous_const.matrix_mul continuous_id).continuousAt.preimage_mem_nhds hmem]
    with x hx
  obtain ⟨⟨h, hv⟩, hd⟩ := hx
  set y := (g₀⁻¹).1 * x
  have hxy : x = g₀.1 * y := by
    change x = g₀.1 * ((g₀⁻¹).1 * x)
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have hdet : x.det = x₀.det * y.det := by rw [hxy, Matrix.det_mul, hg₀]
  have hx : IsUnit x.det := by rw [hdet]; exact hx₀.mul h
  have hy1 : normAbs K y.det = 1 := by
    refine normAbs_eq_one ?_
    have := Valuation.map_eq_of_sub_lt (valuation K) (y := y.det) (x := 1) (by rw [map_one]; exact hd)
    simpa using this
  have e : Matrix.nonsingInvUnit x hx = g₀ * Matrix.nonsingInvUnit y h :=
    Units.ext (by rw [Units.val_mul]; exact hxy)
  unfold sczlF
  have hv' : π.ρ (Matrix.nonsingInvUnit y h) u = u := hv
  simp only [hx, hx₀, ↓reduceDIte]
  rw [e, hdet, normAbs_mul, hy1, mul_one]
  change l (π.ρ (g₀ * _) u) * _ = l (π.ρ g₀ u) * _
  rw [map_mul, mul_apply_eq_comp, hv']

/-- The integrand is a.e. strongly measurable. -/
theorem sczlF_aestronglyMeasurable (u : π.V) (s : ℂ) :
    letI := matrixBorel K 2
    AEStronglyMeasurable (sczlF π l u s) (matrixHaar K 2) := by
  let := matrixBorel K 2
  have : BorelSpace (Matrix (Fin 2) (Fin 2) K) := ⟨rfl⟩
  set U : Set (Matrix (Fin 2) (Fin 2) K) := {x | x.det ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun continuous_id.matrix_det continuous_const
  have hcont : ContinuousOn (sczlF π l u s) U := fun x hx =>
    (continuousAt_const.congr ((sczlF_eventually_eq π l u s (isUnit_iff_ne_zero.2 hx)).mono
      fun _ h => h.symm)).continuousWithinAt
  have heq : U.indicator (sczlF π l u s) = sczlF π l u s := by
    funext x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have h : ¬ IsUnit x.det := fun h => hx h.ne_zero
      unfold sczlF
      simp only [h, ↓reduceDIte]
  rw [← heq]
  exact (aestronglyMeasurable_indicator_iff hU.measurableSet).2
    (hcont.aestronglyMeasurable hU.measurableSet)

end Integrand

section Bounds

open Topology Filter

/-- $\varpi^j$ is in the ball $\mathrm{ord} \ge j$. -/
theorem sczl_unif_zpow_mem (j : ℤ) : ((unif K : K) ^ j) ∈ ordBall K j := by
  rw [mem_ordBall_of_ne_zero (zpow_ne_zero _ (Units.ne_zero _)), ord_zpow, ord_unif, mul_one]

/-- The norm of $|y|^w$ is $(q^{-\mathrm{Re}\, w})^{\mathrm{ord}(y)}$. -/
theorem sczl_norm_normAbs_cpow {y : K} (hy : y ≠ 0) (w : ℂ) :
    ‖(normAbs K y : ℂ) ^ w‖ = ((residueCard K : ℝ) ^ (-w.re)) ^ ord K y := by
  rw [normAbs_cpow hy, norm_zpow, Complex.norm_natCast_cpow_of_pos residueCard_pos',
    Complex.neg_re]

/-- **The shape of a supercuspidal coefficient.** Let $\varpi$ act by the scalar $c$. There are $B \ge 0$, $D$ and $b$ such that each $x$ with $f(x) \neq 0$ is invertible, has $\mathrm{ord}(\det x) = d + 2j$ with $|d| \le D$, has entries in $\varpi^{b + j} \mathcal{O}_K$, and has $|f(x)| \le B |c|^j$. -/
theorem sczl_struct (π : IrrRep (GL (Fin 2) K)) (hsc : π.1.IsSupercuspidal (scalarGL K 2))
    (u : π.1.V) (l : smoothVectors π.1.ρ.dual) {c : ℂ}
    (hc : ∀ w, π.1.ρ (scalarGL K 2 (unif K)) w = c • w) :
    ∃ B : ℝ, ∃ D b : ℤ, 0 ≤ B ∧ ∀ x, sczlG π.1 (l : Module.Dual ℂ π.1.V) u x ≠ 0 →
      ∃ j d : ℤ, x.det ≠ 0 ∧ |d| ≤ D ∧ ord K x.det = d + 2 * j ∧ x ∈ sczlBox K (b + j) ∧
        ‖sczlG π.1 (l : Module.Dual ℂ π.1.V) u x‖ ≤ B * ‖c‖ ^ j := by
  obtain ⟨C, hC, hsupp⟩ := sczl_support π.1 hsc u l
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn
    (sczl_continuous_coeff π.1 (l : Module.Dual ℂ π.1.V) u).continuousOn
  obtain ⟨b, hb⟩ := sczl_exists_box_superset ((hC.union hC.inv).image Units.continuous_val)
  refine ⟨max B 0, -2 * b, b, le_max_right _ _, fun x hx => ?_⟩
  have hdet : IsUnit x.det := by
    by_contra h
    unfold sczlG at hx
    simp only [h, ↓reduceDIte, ne_eq, not_true_eq_false] at hx
  have hG : sczlG π.1 (l : Module.Dual ℂ π.1.V) u x =
      π.1.coeff u l (Matrix.nonsingInvUnit x hdet) := by
    unfold sczlG
    simp only [hdet, ↓reduceDIte]
  rw [hG] at hx ⊢
  obtain ⟨y, hy, j, hgy⟩ := hsupp _ hx
  have hxv : x = y.1 * Matrix.diagonal fun _ => (unif K : K) ^ j := by
    have : x = (y * scalarGL K 2 (unif K ^ j)).1 := by rw [← hgy]; rfl
    rw [this, Units.val_mul]
    congr 1
    change Matrix.scalar (Fin 2) ((unif K ^ j : Kˣ) : K) = _
    rw [Matrix.scalar_apply, Units.val_zpow_eq_zpow_val]
  have hyB : y.1 ∈ sczlBox K b := hb ⟨y, Or.inl hy, rfl⟩
  have hyiB : (y⁻¹).1 ∈ sczlBox K b := hb ⟨y⁻¹, Or.inr (Set.inv_mem_inv.2 hy), rfl⟩
  have h1 : (y⁻¹).1.det * y.1.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  have hy0 : y.1.det ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have hyi0 : (y⁻¹).1.det ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have h2 : ord K (y⁻¹).1.det + ord K y.1.det = 0 := by
    rw [← ord_mul hyi0 hy0, h1, ord_one]
  have h3 : 2 * b ≤ ord K y.1.det :=
    (mem_ordBall_of_ne_zero hy0).1 (sczlBox_subset_lev b hyB)
  have h4 : 2 * b ≤ ord K (y⁻¹).1.det :=
    (mem_ordBall_of_ne_zero hyi0).1 (sczlBox_subset_lev b hyiB)
  have hϖ : (unif K : K) ^ j ≠ 0 := zpow_ne_zero _ (Units.ne_zero _)
  have hϖo : ord K ((unif K : K) ^ j) = j := by rw [ord_zpow, ord_unif, mul_one]
  refine ⟨j, ord K y.1.det, hdet.ne_zero, abs_le.2 ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · rw [hxv, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two,
      ord_mul hy0 (mul_ne_zero hϖ hϖ), ord_mul hϖ hϖ, hϖo]
    ring
  · intro i k
    rw [hxv, Matrix.mul_diagonal]
    exact mul_mem_ordBall_add (hyB i k) (sczl_unif_zpow_mem j)
  · have hcoeff : π.1.coeff u l (Matrix.nonsingInvUnit x hdet) =
        c ^ j * π.1.coeff u l y := by
      rw [hgy]
      simp only [SmoothRep.coeff, map_mul, mul_apply_eq_comp]
      rw [sczl_center_zpow π hc j u, map_smul, map_smul, smul_eq_mul]
    rw [hcoeff, norm_mul, norm_zpow, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB y hy).trans (le_max_left _ _))
      (zpow_nonneg (norm_nonneg _) _)

/-- **The truncated integrals converge.** For $\mathrm{Re}(s)$ large, $F_s$ is integrable on each set $\mathrm{ord}(\det x) \ge M$. -/
theorem sczl_integrable (π : IrrRep (GL (Fin 2) K)) (hsc : π.1.IsSupercuspidal (scalarGL K 2))
    (u : π.1.V) (l : smoothVectors π.1.ρ.dual) :
    ∃ s₀ : ℝ, ∀ s : ℂ, s₀ < s.re → ∀ M : ℤ, letI := matrixBorel K 2
      Integrable ((sczlLev K M).indicator (sczlF π.1 (l : Module.Dual ℂ π.1.V) u s))
        (matrixHaar K 2) := by
  let := matrixBorel K 2
  have : BorelSpace (Matrix (Fin 2) (Fin 2) K) := ⟨rfl⟩
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) K) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → K))
  have : (matrixHaar K 2).IsAddHaarMeasure := by unfold matrixHaar; infer_instance
  obtain ⟨c, hc⟩ := sczl_center π (unif K)
  have hc0 := sczl_center_ne_zero π hc
  obtain ⟨B, D, b, hB0, hstr⟩ := sczl_struct π hsc u l hc
  set q : ℝ := (residueCard K : ℝ) with hqdef
  have hq : 1 < q := by rw [hqdef]; exact_mod_cast one_lt_residueCard (K := K)
  have hq0 : 0 < q := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖c‖ hq
  refine ⟨3 / 2 + n / 2, fun s hs M => ?_⟩
  set w := s + (((2 : ℕ) : ℂ) - 1) / 2 - ((2 : ℕ) : ℂ)
  have hwre : w.re = s.re - 3 / 2 := by simp [w]; ring
  set t := s.re - 3 / 2
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht : (n : ℝ) < 2 * t := by simp only [t]; linarith
  set r : ℝ := q ^ (-t)
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq.le (by linarith)
  set ρ : ℝ := ‖c‖ * r ^ (2 : ℤ)
  have hρ0 : 0 < ρ := mul_pos (norm_pos_iff.2 hc0) (zpow_pos hr0 _)
  have hρ1 : ρ ≤ 1 := by
    have e1 : r ^ (2 : ℤ) = q ^ (-t + -t) := by
      rw [Real.rpow_add hq0, zpow_two]
    have e2 : q ^ (-t + -t) ≤ q ^ (-(n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
    rw [Real.rpow_neg hq0.le, Real.rpow_natCast] at e2
    have hqn : 0 < q ^ n := pow_pos hq0 n
    calc ρ ≤ ‖c‖ * (q ^ n)⁻¹ := by
          rw [← e1] at e2
          exact mul_le_mul_of_nonneg_left e2 (norm_nonneg _)
      _ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hqn]
          exact hn.le
  set j₀ : ℤ := (M - D) / 2
  set R : ℝ := B * r ^ (-D) * ρ ^ j₀
  have hR0 : 0 ≤ R := mul_nonneg (mul_nonneg hB0 (zpow_nonneg hr0.le _)) (zpow_nonneg hρ0.le _)
  have key : ∀ x ∈ sczlLev K M, sczlF π.1 (l : Module.Dual ℂ π.1.V) u s x ≠ 0 →
      x ∈ sczlBox K (b + j₀) ∧ ‖sczlF π.1 (l : Module.Dual ℂ π.1.V) u s x‖ ≤ R := by
    intro x hxM hF
    rw [sczlF_eq] at hF ⊢
    have hG := left_ne_zero_of_mul hF
    obtain ⟨j, d, hx0, hd, hord, hbox, hnorm⟩ := hstr x hG
    have hM : M ≤ ord K x.det := (mem_ordBall_of_ne_zero hx0).1 hxM
    have hdD := abs_le.1 hd
    have hj : j₀ ≤ j := by simp only [j₀]; omega
    refine ⟨sczlBox_anti (by omega) hbox, ?_⟩
    rw [norm_mul, sczl_norm_normAbs_cpow hx0, hwre, hord, zpow_add₀ hr0.ne', zpow_mul]
    calc ‖sczlG π.1 (l : Module.Dual ℂ π.1.V) u x‖ * (r ^ d * (r ^ (2 : ℤ)) ^ j)
        ≤ B * ‖c‖ ^ j * (r ^ d * (r ^ (2 : ℤ)) ^ j) :=
          mul_le_mul_of_nonneg_right hnorm
            (mul_nonneg (zpow_nonneg hr0.le _) (zpow_nonneg (zpow_nonneg hr0.le _) _))
      _ = B * r ^ d * ρ ^ j := by rw [mul_zpow]; ring
      _ ≤ R := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (zpow_le_zpow_right_of_le_one₀ hr0 hr1 (by omega)) hB0)
            (zpow_le_zpow_right_of_le_one₀ hρ0 hρ1 hj) (zpow_nonneg hρ0.le _)
            (mul_nonneg hB0 (zpow_nonneg hr0.le _))
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := sczlBox K (b + j₀)) ?_ ?_
  · refine Measure.integrableOn_of_bounded (isCompact_sczlBox _).measure_lt_top.ne
      ((sczlF_aestronglyMeasurable _ _ u s).indicator (isClosed_sczlLev M).measurableSet)
      (M := R) (ae_of_all _ fun x => ?_)
    by_cases hxM : x ∈ sczlLev K M
    · rw [Set.indicator_of_mem hxM]
      by_cases hF : sczlF π.1 (l : Module.Dual ℂ π.1.V) u s x = 0
      · rw [hF, norm_zero]; exact hR0
      · exact (key x hxM hF).2
    · rw [Set.indicator_of_notMem hxM, norm_zero]; exact hR0
  · intro x hx
    by_cases hxM : x ∈ sczlLev K M
    · rw [Set.indicator_of_mem hxM]
      by_contra hF
      exact hx (key x hxM hF).1
    · rw [Set.indicator_of_notMem hxM]

end Bounds

section Vanishing

open Topology Filter

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- An element of $N$ has determinant $1$. -/
theorem sczl_det_unipotent {n : GL (Fin 2) K} (hn : n ∈ unipotent K) : n.1.det = 1 := by
  obtain ⟨h10, h00, h11⟩ := hn
  rw [Matrix.det_fin_two, h10, h00, h11]
  ring

/-- The set $\mathrm{ord}(\det x) \ge M$ is stable under the right multiplication by $n$ with $\det n = 1$. -/
theorem sczlLev_mul_iff {n : GL (Fin 2) K} (hn : n.1.det = 1) (M : ℤ)
    (x : Matrix (Fin 2) (Fin 2) K) : x * n.1 ∈ sczlLev K M ↔ x ∈ sczlLev K M := by
  change (x * n.1).det ∈ ordBall K M ↔ x.det ∈ ordBall K M
  rw [Matrix.det_mul, hn, mul_one]

variable (π : SmoothRep (GL (Fin 2) K)) (l : Module.Dual ℂ π.V)

/-- The truncated integrand is linear in the vector: sums. -/
theorem sczl_ind_add (M : ℤ) (u u' : π.V) (s : ℂ) (x : Matrix (Fin 2) (Fin 2) K) :
    (sczlLev K M).indicator (sczlF π l (u + u') s) x =
      (sczlLev K M).indicator (sczlF π l u s) x + (sczlLev K M).indicator (sczlF π l u' s) x := by
  by_cases hx : x ∈ sczlLev K M
  · simp only [Set.indicator_of_mem hx, sczlF_add]
  · simp only [Set.indicator_of_notMem hx, add_zero]

/-- The truncated integrand is linear in the vector: differences. -/
theorem sczl_ind_sub (M : ℤ) (u u' : π.V) (s : ℂ) (x : Matrix (Fin 2) (Fin 2) K) :
    (sczlLev K M).indicator (sczlF π l (u - u') s) x =
      (sczlLev K M).indicator (sczlF π l u s) x - (sczlLev K M).indicator (sczlF π l u' s) x := by
  by_cases hx : x ∈ sczlLev K M
  · simp only [Set.indicator_of_mem hx, sczlF_sub]
  · simp only [Set.indicator_of_notMem hx, sub_zero]

/-- The truncated integrand is linear in the vector: scalars. -/
theorem sczl_ind_smul (M : ℤ) (a : ℂ) (u : π.V) (s : ℂ) (x : Matrix (Fin 2) (Fin 2) K) :
    (sczlLev K M).indicator (sczlF π l (a • u) s) x =
      a * (sczlLev K M).indicator (sczlF π l u s) x := by
  by_cases hx : x ∈ sczlLev K M
  · simp only [Set.indicator_of_mem hx, sczlF_smul]
  · simp only [Set.indicator_of_notMem hx, mul_zero]

/-- The truncated integrand of $0$ is $0$. -/
theorem sczl_ind_zero (M : ℤ) (s : ℂ) (x : Matrix (Fin 2) (Fin 2) K) :
    (sczlLev K M).indicator (sczlF π l 0 s) x = 0 := by
  by_cases hx : x ∈ sczlLev K M
  · simp only [Set.indicator_of_mem hx, sczlF_zero]
  · simp only [Set.indicator_of_notMem hx]

/-- For $\det n = 1$ the truncated integrand of $\pi(n) u$ is the right translate of the truncated integrand of $u$. -/
theorem sczl_ind_rho {n : GL (Fin 2) K} (hn : n.1.det = 1) (M : ℤ) (u : π.V) (s : ℂ)
    (x : Matrix (Fin 2) (Fin 2) K) :
    (sczlLev K M).indicator (sczlF π l (π.ρ n u) s) x =
      (sczlLev K M).indicator (sczlF π l u s) (x * n.1) := by
  by_cases hx : x ∈ sczlLev K M
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((sczlLev_mul_iff hn M x).2 hx),
      sczlF_rho π l hn]
  · rw [Set.indicator_of_notMem hx,
      Set.indicator_of_notMem (fun h => hx ((sczlLev_mul_iff hn M x).1 h))]

/-- **The truncated integrals vanish.** Since $\pi$ is supercuspidal, its Jacquet module is $0$, so each $u$ is a sum of the vectors $\pi(n) v - v$ with $n \in N$. The truncated integral of $\pi(n) v$ is the one of $v$, because the right translation by $n$ preserves the Haar measure and the sets $\mathrm{ord}(\det x) \ge M$. -/
theorem sczl_vanish (π : IrrRep (GL (Fin 2) K)) (hsc : π.1.IsSupercuspidal (scalarGL K 2))
    (u : π.1.V) (l : smoothVectors π.1.ρ.dual) :
    ∃ s₀ : ℝ, ∀ s : ℂ, s₀ < s.re → ∀ M : ℤ, letI := matrixBorel K 2
      ∫ x, (sczlLev K M).indicator (sczlF π.1 (l : Module.Dual ℂ π.1.V) u s) x
        ∂(matrixHaar K 2) = 0 := by
  let := matrixBorel K 2
  have : BorelSpace (Matrix (Fin 2) (Fin 2) K) := ⟨rfl⟩
  have hJ := psSupercuspidalJacquet_holds K π hsc
  have hu : u ∈ π.1.jacquetKer (unipotent K) :=
    (π.1.jacquetMk_eq_zero_iff _ u).1 (@Subsingleton.elim _ hJ _ _)
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨n, v⟩, rfl⟩ := hx
    obtain ⟨s₁, h₁⟩ := sczl_integrable π hsc (π.1.ρ n v) l
    obtain ⟨s₂, h₂⟩ := sczl_integrable π hsc v l
    refine ⟨max s₁ s₂, fun s hs M => ?_⟩
    rw [max_lt_iff] at hs
    have hn : (n : GL (Fin 2) K) ∈ unipotent K := n.2
    have hdet := sczl_det_unipotent hn
    have hmp := sczl_map_mul_unipotent hn
    have hemb : MeasurableEmbedding
        (fun x : Matrix (Fin 2) (Fin 2) K => x * (n : GL (Fin 2) K).1) :=
      (sczlRight (n : GL (Fin 2) K)).toHomeomorph.measurableEmbedding
    change ∫ x, (sczlLev K M).indicator
      (sczlF π.1 (l : Module.Dual ℂ π.1.V) (π.1.ρ n v - v) s) x ∂(matrixHaar K 2) = 0
    simp only [sczl_ind_sub]
    rw [integral_sub (h₁ s hs.1 M) (h₂ s hs.2 M), sub_eq_zero]
    simp only [sczl_ind_rho π.1 _ hdet]
    exact hmp.integral_comp hemb _
  | zero => exact ⟨0, fun s _ M => by simp only [sczl_ind_zero, integral_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨s₁, h₁⟩ := hx
    obtain ⟨s₂, h₂⟩ := hy
    obtain ⟨s₃, h₃⟩ := sczl_integrable π hsc x l
    obtain ⟨s₄, h₄⟩ := sczl_integrable π hsc y l
    refine ⟨max (max s₁ s₂) (max s₃ s₄), fun s hs M => ?_⟩
    simp only [max_lt_iff] at hs
    simp only [sczl_ind_add]
    rw [integral_add (h₃ s hs.2.1 M) (h₄ s hs.2.2 M), h₁ s hs.1.1 M, h₂ s hs.1.2 M, add_zero]
  | smul a x _ hx =>
    obtain ⟨s₁, h₁⟩ := hx
    refine ⟨s₁, fun s hs M => ?_⟩
    simp only [sczl_ind_smul]
    rw [integral_const_mul, h₁ s hs M, mul_zero]

end Vanishing

section Main

open Topology Filter

/-- **The shells.** On the shell $\mathrm{ord}(\det x) = m$ the integrand $F_s$ is $\kappa^m$ times the coefficient, with $\kappa = q^{-(s - 3/2)}$. -/
theorem sczl_shell (π : SmoothRep (GL (Fin 2) K)) (l : Module.Dual ℂ π.V) (u : π.V) (s : ℂ)
    (m : ℤ) (x : Matrix (Fin 2) (Fin 2) K) :
    (sczlLev K m).indicator (sczlF π l u s) x - (sczlLev K (m + 1)).indicator (sczlF π l u s) x =
      ((residueCard K : ℂ) ^ (-(s + (((2 : ℕ) : ℂ) - 1) / 2 - ((2 : ℕ) : ℂ)))) ^ m *
        ((sczlLev K m).indicator (sczlG π l u) x -
          (sczlLev K (m + 1)).indicator (sczlG π l u) x) := by
  by_cases h1 : x ∈ sczlLev K (m + 1)
  · have h0 : x ∈ sczlLev K m := sczlLev_anti (by omega) h1
    simp only [Set.indicator_of_mem h0, Set.indicator_of_mem h1, sub_self, mul_zero]
  · by_cases h0 : x ∈ sczlLev K m
    · have hx0 : x.det ≠ 0 := by
        intro h
        apply h1
        change x.det ∈ ordBall K (m + 1)
        rw [h]
        exact zero_mem_ordBall _
      have hord : ord K x.det = m := by
        have e1 : m ≤ ord K x.det := (mem_ordBall_of_ne_zero hx0).1 h0
        have e2 : ¬ (m + 1 ≤ ord K x.det) := fun h => h1 ((mem_ordBall_of_ne_zero hx0).2 h)
        omega
      simp only [Set.indicator_of_mem h0, Set.indicator_of_notMem h1, sub_zero]
      rw [sczlF_eq, normAbs_cpow hx0, hord, mul_comm]
    · simp only [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1, sub_zero, mul_zero]

variable (K) in
/-- **The zeta integrals of a supercuspidal representation are Laurent polynomials in $q^{-s}$.** Write $\Phi F_s$ as $\Phi(0)$ times the truncation of $F_s$ to $\mathrm{ord}(\det x) \ge M$, whose integral vanishes, plus finitely many shells $\mathrm{ord}(\det x) = m$. The integral over the shell $m$ is $q^{-ms}$ times a constant. -/
theorem supercuspidalZetaLaurent_holds : SupercuspidalZetaLaurent K := by
  intro π hsc Φ v l hΦ
  let := matrixBorel K 2
  have : BorelSpace (Matrix (Fin 2) (Fin 2) K) := ⟨rfl⟩
  obtain ⟨hlc, hcs⟩ := hΦ
  obtain ⟨c, hc⟩ := sczl_center π (unif K)
  obtain ⟨B, D, b, -, hstr⟩ := sczl_struct π hsc v l hc
  obtain ⟨s₁, hint⟩ := sczl_integrable π hsc v l
  obtain ⟨s₂, hvan⟩ := sczl_vanish π hsc v l
  obtain ⟨N₁, hN₁⟩ := sczl_exists_box_superset hcs
  obtain ⟨N₀, hN₀⟩ := sczl_exists_box_subset ((hlc.isOpen_fiber (Φ 0)).mem_nhds rfl)
  obtain ⟨CΦ, hCΦ⟩ := hlc.continuous.bounded_above_of_compact_support hcs
  set a : ℤ := 2 * N₁ with ha
  set M' : ℤ := max (2 * (N₀ - b) + D) a with hM'
  have hM'a : a ≤ M' := le_max_right _ _
  have hM₀ : 2 * (N₀ - b) + D ≤ M' := le_max_left _ _
  set n : ℕ := (M' - a).toNat with hn
  have han : a + (n : ℤ) = M' := by rw [hn, Int.toNat_of_nonneg (by omega)]; ring
  set k : ℕ := (-a).toNat with hk
  have hka : -a ≤ (k : ℤ) := Int.self_le_toNat (-a)
  set q : ℂ := (residueCard K : ℂ) with hq
  have hq0 : q ≠ 0 := by rw [hq]; exact_mod_cast (residueCard_pos' (K := K)).ne'
  set Q : ℂ := q ^ ((3 : ℂ) / 2) with hQ
  set G := sczlG π.1 (l : Module.Dual ℂ π.1.V) v with hG
  set A : ℕ → ℂ := fun i => ∫ x, Φ x * ((sczlLev K (a + i)).indicator G x -
    (sczlLev K (a + i + 1)).indicator G x) ∂(matrixHaar K 2) with hA
  refine ⟨∑ i ∈ Finset.range n, Polynomial.C (Q ^ (a + i) * A i) *
    Polynomial.X ^ (a + i + k).toNat, k, max s₁ s₂, fun s hs => ?_⟩
  rw [max_lt_iff] at hs
  set X : ℂ := q ^ (-s) with hXdef
  have hX : X ≠ 0 := by
    rw [hXdef, Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hq0 h.1
  have hκ : q ^ (-(s + (((2 : ℕ) : ℂ) - 1) / 2 - ((2 : ℕ) : ℂ))) = X * Q := by
    rw [show -(s + (((2 : ℕ) : ℂ) - 1) / 2 - ((2 : ℕ) : ℂ)) = -s + (3 : ℂ) / 2 by push_cast; ring,
      Complex.cpow_add _ _ hq0]
  set I : ℤ → Matrix (Fin 2) (Fin 2) K → ℂ := fun m =>
    (sczlLev K m).indicator (sczlF π.1 (l : Module.Dual ℂ π.1.V) v s) with hI
  have hInt : ∀ m, Integrable (I m) (matrixHaar K 2) := fun m => hint s hs.1 m
  have hvan' : ∀ m, ∫ x, I m x ∂(matrixHaar K 2) = 0 := fun m => hvan s hs.2 m
  have hΦ0 : ∀ x, Φ 0 * I M' x = Φ x * I M' x := by
    intro x
    by_cases hx : x ∈ sczlLev K M'
    · simp only [hI, Set.indicator_of_mem hx]
      by_cases hF : sczlF π.1 (l : Module.Dual ℂ π.1.V) v s x = 0
      · rw [hF, mul_zero, mul_zero]
      · rw [sczlF_eq] at hF
        obtain ⟨j, d, hx0, hd, hord, hbox, -⟩ := hstr x (left_ne_zero_of_mul hF)
        have hM : M' ≤ ord K x.det := (mem_ordBall_of_ne_zero hx0).1 hx
        have hdD := abs_le.1 hd
        have h := hN₀ (sczlBox_anti (by omega) hbox)
        change Φ x = Φ 0 at h
        rw [h]
    · simp only [hI, Set.indicator_of_notMem hx, mul_zero]
  have hdec : ∀ x, Φ x * sczlF π.1 (l : Module.Dual ℂ π.1.V) v s x = Φ 0 * I M' x +
      ∑ i ∈ Finset.range n, Φ x * (I (a + i) x - I (a + i + 1) x) := by
    intro x
    have htel := Finset.sum_range_sub' (fun i : ℕ => I (a + i) x) n
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc, han] at htel
    rw [← Finset.mul_sum, htel, hΦ0 x]
    by_cases hxa : x ∈ sczlLev K a
    · simp only [hI, Set.indicator_of_mem hxa]
      ring
    · have hΦx : Φ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hxa (sczlBox_subset_lev N₁ (hN₁ h)))
      rw [hΦx]
      ring
  have hΦm : AEStronglyMeasurable Φ (matrixHaar K 2) := hlc.continuous.aestronglyMeasurable
  have hshellInt : ∀ i ∈ Finset.range n, Integrable
      (fun x => Φ x * (I (a + i) x - I (a + i + 1) x)) (matrixHaar K 2) :=
    fun i _ => ((hInt _).sub (hInt _)).bdd_mul hΦm (ae_of_all _ hCΦ)
  have hshell : ∀ i : ℕ, ∫ x, Φ x * (I (a + i) x - I (a + i + 1) x) ∂(matrixHaar K 2) =
      (X * Q) ^ (a + i) * A i := by
    intro i
    rw [hA, ← integral_const_mul]
    congr 1
    funext x
    simp only [hI, hG]
    rw [sczl_shell, hκ]
    ring
  rw [gjZeta_eq_sczlF π.1 (l : Module.Dual ℂ π.1.V) Φ v s]
  simp only [hdec]
  rw [integral_add ((hInt M').const_mul (Φ 0)) (integrable_finsetSum _ hshellInt),
    integral_const_mul, hvan' M', mul_zero, zero_add, integral_finsetSum _ hshellInt,
    Finset.sum_congr rfl fun i _ => hshell i, Polynomial.eval_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hk' : ((a + i + k).toNat : ℤ) = a + i + k := Int.toNat_of_nonneg (by omega)
  have e : X ^ (a + i + k).toNat = X ^ (a + (i : ℤ)) * X ^ k := by
    rw [← zpow_natCast, hk', zpow_add₀ hX, zpow_natCast]
  rw [e, mul_zpow, mul_div_assoc, mul_div_cancel_right₀ _ (pow_ne_zero k hX)]
  ring

variable (K) in
/-- **The L-factor of a supercuspidal representation is $1$.** -/
theorem supercuspidalLFactor_holds : SupercuspidalLFactor K :=
  supercuspidalLFactor_of_zetaLaurent (supercuspidalZetaLaurent_holds K)

variable (K) in
/-- **Four inputs remain.** The L-factor of a supercuspidal representation and the correspondence off the supercuspidal representations are proved, so `Langlands.LocalGL2.GL2OddInputs` follows from the other four inputs. -/
theorem gl2OddInputs_of_four (art : Kˣ ≃ₜ* WeilGroup.Ab K) (hart : IsLocalArtinMap K art)
    (hartin : ArtinCompat K) (htame : TameParametrizationGL2 K)
    (hgal : GaloisTameParametrization K) (hrect : Rectifier K) : GL2OddInputs K art :=
  ⟨hartin, htame, hgal, hrect, supercuspidalLFactor_holds K, nonSupercuspidalLLC_holds art hart⟩

end Main

end LocalGL2

/-- **The local Langlands correspondence for $GL_2$, $p$ odd, from four published theorems.** If for each nonarchimedean local field $K$ with $p \ne 2$ the inputs `Langlands.LocalGL2.ArtinCompat`, `Langlands.LocalGL2.TameParametrizationGL2`, `Langlands.LocalGL2.GaloisTameParametrization` and `Langlands.LocalGL2.Rectifier` hold, then `Langlands.LocalLanglandsGL2Odd` holds. -/
theorem localLanglandsGL2_odd_of_four
    (h : ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K], (2 : 𝓀[K]) ≠ 0 →
        LocalGL2.ArtinCompat K ∧ LocalGL2.TameParametrizationGL2 K ∧
          LocalGL2.GaloisTameParametrization K ∧ LocalGL2.Rectifier K) :
    LocalLanglandsGL2Odd.{u} :=
  localLanglandsGL2_odd_of_inputs fun K _ _ _ _ art hart hp =>
    let ⟨h1, h2, h3, h4⟩ := h K hp
    LocalGL2.gl2OddInputs_of_four K art hart h1 h2 h3 h4

end Langlands
