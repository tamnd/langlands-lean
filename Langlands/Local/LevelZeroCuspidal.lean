/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.LevelZeroFixed
import Langlands.Local.CompactCoeffProof
import Langlands.Smooth.JacquetPrincipal

/-!
# The level zero part of a cuspidal representation is cuspidal

Let $\pi$ be a smooth representation of $GL_2(K)$ with zero Jacquet module. We prove that the representation of $GL_2(k_K)$ on $V^{K_1}$ is cuspidal: it has no nonzero vector fixed by the upper unipotent matrices. Equivalently, $\pi$ has no nonzero vector fixed by the pro-$p$ Iwahori subgroup $I_1 = K_1 N(\mathcal{O}_K)$.

## Main definitions

* `Langlands.LocalGL2.iwahoriFixed`: the space of vectors fixed by $K_1$ and by $N(\mathcal{O}_K)$.
* `Langlands.LocalGL2.iwahoriPi`: the matrix $\Pi = \begin{pmatrix} 0 & 1 \\ \varpi & 0 \end{pmatrix}$.

## Main results

* `Langlands.GL2.eq_zero_of_sum_unip_weyl`: in a representation of $GL_2(k)$ for a finite field $k$, an $N(k)$-fixed vector $u$ with $\sum_c \rho(n(c)) \rho(w) u = 0$ is $0$.
* `Langlands.LocalGL2.iwahoriFixed_eq_bot`: a Jacquet cuspidal $\pi$ has no nonzero vector fixed by $K_1$ and $N(\mathcal{O}_K)$.
* `Langlands.LocalGL2.levelZeroFixedRep_cuspidal`: the representation of $GL_2(k_K)$ on $V^{K_1}$ is cuspidal.

## Proof notes

Write $N_k$ for the subgroup of the $n(x)$ with $v(x) \le v(\varpi)^{-k}$, and $P_k$ for the average over $N_k$. Let $u$ be fixed by $I_1$. The element $\Pi$ normalizes $I_1$, so $\pi(\Pi^{-1}) u$ is fixed by $I_1$. Put $a^{-1} = w \Pi^{-1} = \mathrm{diag}(1, \varpi^{-1})$, so that $a^{-1} N_{k + 1} a = N_k$. The vector $T u = P_0 \pi(a^{-1}) u$ is fixed by $I_1$, and $P_k T u = \pi(a^{-1}) P_{k + 1} u$.

On $V^{K_1}$ the average $P_0$ is the average over $N(k_K)$. If $T u = 0$, then the finite lemma shows $\pi(\Pi^{-1}) u = 0$. The finite lemma applies $\rho(w)$ and the average over $N(k)$ to the sum, and uses $w n(c) w = n(c^{-1}) \, \mathrm{diag}(-c^{-1}, c) \, w \, n(c^{-1})$ for $c \ne 0$.

By induction on $k$, an $I_1$-fixed vector $u$ with $P_k u = 0$ is $0$. Since $\pi$ has zero Jacquet module, each $u$ has $P_k u = 0$ for large $k$.

## Still open

* The exhaustion of the level zero supercuspidal representations.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Grundlehren 335, Springer, 2006, §14.
-/

universe u

open Representation Matrix ValuativeRel

namespace Langlands

namespace GL2

section Finite

variable {k : Type*} [Field k]

/-- The diagonal matrix $\mathrm{diag}(a, d)$ of $GL_2(k)$ for units $a, d$. -/
def diagGL (a d : kˣ) : GL (Fin 2) k :=
  ⟨!![(a : k), 0; 0, (d : k)], !![((a⁻¹ : kˣ) : k), 0; 0, ((d⁻¹ : kˣ) : k)],
    by ext i j; fin_cases i <;> fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- Moving $n(b)$ across $\mathrm{diag}(a, d)$: $n(b) \, \mathrm{diag}(a, d) = \mathrm{diag}(a, d) \, n(b d / a)$. -/
theorem unip_mul_diagGL (a d : kˣ) (b : k) :
    unip b * diagGL a d = diagGL a d * unip (b * d / a) := by
  refine Units.ext ?_
  change !![1, b; 0, 1] * !![(a : k), 0; 0, (d : k)] = !![(a : k), 0; 0, (d : k)] * !![1, b * d / a; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

/-- For $c \ne 0$: $w \, n(c) \, w = n(c^{-1}) \, \mathrm{diag}(-c^{-1}, c) \, w \, n(c^{-1})$. -/
theorem weyl_mul_unip_mul_weyl_eq {c : k} (hc : c ≠ 0) :
    weyl * unip c * weyl =
      unip c⁻¹ * diagGL (Units.mk0 (-c⁻¹) (by simpa using hc)) (Units.mk0 c hc) * weyl * unip c⁻¹ := by
  refine Units.ext ?_
  change !![0, 1; 1, 0] * !![1, c; 0, 1] * !![0, 1; 1, 0] =
    !![1, c⁻¹; 0, 1] * !![-c⁻¹, 0; 0, c] * !![0, 1; 1, 0] * !![1, c⁻¹; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc]

variable [Fintype k] {W : Type*} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (GL (Fin 2) k) W)

/-- The sum $\sum_c \rho(n(c)) y$ is fixed by each $n(d)$. -/
theorem ρ_unip_sum_unip (d : k) (y : W) :
    ρ (unip d) (∑ c, ρ (unip c) y) = ∑ c, ρ (unip c) y := by
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.addLeft d) _ _ fun c => by
    rw [← mul_apply_eq_comp, ← map_mul, ← unip_add]
    rfl

/-- The sum $\sum_c \rho(n(c)) y$ does not change when $y$ is replaced by $\rho(n(d)) y$. -/
theorem sum_unip_ρ_unip (d : k) (y : W) :
    ∑ c, ρ (unip c) (ρ (unip d) y) = ∑ c, ρ (unip c) y :=
  Fintype.sum_equiv (Equiv.addRight d) _ _ fun c => by
    rw [← mul_apply_eq_comp, ← map_mul, ← unip_add]
    rfl

/-- The sum $\sum_c \rho(n(c))$ commutes with $\rho(\mathrm{diag}(a, d))$. -/
theorem sum_unip_ρ_diagGL (a d : kˣ) (y : W) :
    ∑ c, ρ (unip c) (ρ (diagGL a d) y) = ρ (diagGL a d) (∑ c, ρ (unip c) y) := by
  rw [map_sum]
  have hda : ((d : k) / a) ≠ 0 := div_ne_zero d.ne_zero a.ne_zero
  exact Fintype.sum_equiv (Equiv.mulRight₀ _ hda) _ _ fun c => by
    rw [← mul_apply_eq_comp, ← map_mul, unip_mul_diagGL, map_mul, mul_apply_eq_comp,
      mul_div_assoc]
    rfl

/-- **The finite lemma.** Let $k$ be a finite field and $\rho$ a representation of $GL_2(k)$. If $u$ is fixed by the $n(c)$ and $\sum_c \rho(n(c)) \rho(w) u = 0$, then $u = 0$. Apply $\rho(w)$ and the sum over $N(k)$: the term $c = 0$ gives $|k| u$, and the term $c \ne 0$ gives $\rho(\mathrm{diag}(-c^{-1}, c))$ of the given sum. -/
theorem eq_zero_of_sum_unip_weyl {u : W} (hu : ∀ c, ρ (unip c) u = u)
    (h : ∑ c, ρ (unip c) (ρ weyl u) = 0) : u = 0 := by
  classical
  have key : ∑ b, ∑ c, ρ (unip b) (ρ (weyl * unip c * weyl) u) = 0 := by
    have : ∀ b : k, ∑ c, ρ (unip b) (ρ (weyl * unip c * weyl) u) =
        ρ (unip b) (ρ weyl (∑ c, ρ (unip c) (ρ weyl u))) := fun b => by
      simp only [map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    simp only [this, h, map_zero, Finset.sum_const_zero]
  have hterm : ∀ c : k, c ≠ 0 → ∑ b, ρ (unip b) (ρ (weyl * unip c * weyl) u) = 0 := by
    intro c hc
    rw [weyl_mul_unip_mul_weyl_eq hc]
    rw [map_mul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, hu,
      sum_unip_ρ_unip, sum_unip_ρ_diagGL, h, map_zero]
  rw [Finset.sum_comm, Finset.sum_eq_single (0 : k) (fun c _ hc => hterm c hc)
    (fun h0 => absurd (Finset.mem_univ _) h0)] at key
  simp only [unip_zero, mul_one, weyl_mul_weyl, map_one, one_apply_eq_self, hu,
    Finset.sum_const, Finset.card_univ] at key
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero] at key
  exact key.resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

end Finite

end GL2

namespace SmoothRep

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The average over a compact subgroup $U$ of a vector fixed by $U$ is the vector itself. -/
theorem nAverage_eq_self (π : SmoothRep G) {U : Subgroup G} (hU : IsCompact (U : Set G))
    {v : π.V} (hv : ∀ g ∈ U, π.ρ g v = v) : π.nAverage U v = v :=
  π.map_nAverage hU LinearMap.id hv

/-- For compact subgroups $U_0 \le U_1$, the average over $U_1$ of the average over $U_0$ is the average over $U_1$. -/
theorem nAverage_nAverage_of_le (π : SmoothRep G) {U₀ U₁ : Subgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (hU₁ : IsCompact (U₁ : Set G)) (hle : U₀ ≤ U₁) (v : π.V) :
    π.nAverage U₁ (π.nAverage U₀ v) = π.nAverage U₁ v :=
  π.map_nAverage hU₀ (π.avgProj hU₁) fun _ hg => π.avgProj_ρ hU₁ (hle hg) v

/-- Let $g$ conjugate the compact subgroup $U$ onto the compact subgroup $U'$. Then $\pi(g)$ takes the average over $U$ to the average over $U'$. -/
theorem ρ_nAverage_of_conj (π : SmoothRep G) {U U' : Subgroup G} (hU : IsCompact (U : Set G))
    (hU' : IsCompact (U' : Set G)) {g : G} (h1 : ∀ n ∈ U, g * n * g⁻¹ ∈ U')
    (h2 : ∀ m ∈ U', g⁻¹ * m * g ∈ U) (v : π.V) :
    π.ρ g (π.nAverage U v) = π.nAverage U' (π.ρ g v) := by
  have hfix : ∀ m ∈ U', π.ρ m (π.ρ g (π.nAverage U v)) = π.ρ g (π.nAverage U v) := by
    intro m hm
    have e : m * g = g * (g⁻¹ * m * g) := by group
    rw [← mul_apply_eq_comp, ← map_mul, e, map_mul, mul_apply_eq_comp,
      π.nAverage_mem_fixedVectors hU v _ (h2 m hm)]
  rw [← π.nAverage_eq_self hU' hfix]
  refine π.map_nAverage hU ((π.avgProj hU').comp (π.ρ g)) fun n hn => ?_
  have e : g * n = (g * n * g⁻¹) * g := by group
  show π.avgProj hU' (π.ρ g (π.ρ n v)) = π.avgProj hU' (π.ρ g v)
  have e' : π.ρ g (π.ρ n v) = π.ρ (g * n * g⁻¹) (π.ρ g v) := by
    rw [← mul_apply_eq_comp (π.ρ g), ← map_mul, ← mul_apply_eq_comp (π.ρ (g * n * g⁻¹)),
      ← map_mul, ← e]
  rw [e', π.avgProj_ρ hU' (h1 n hn)]

/-- Let $W$ be a submodule stable under $\pi(n)$ for each $n$ in the compact subgroup $U$. Then the average over $U$ of a vector of $W$ is in $W$. -/
theorem nAverage_mem (π : SmoothRep G) {U : Subgroup G} (hU : IsCompact (U : Set G))
    {W : Submodule ℂ π.V} (hW : ∀ n ∈ U, ∀ w ∈ W, π.ρ n w ∈ W) {v : π.V} (hv : v ∈ W) :
    π.nAverage U v ∈ W := by
  have := π.finiteIndex_stabIn hU v
  have := Fintype.ofFinite (U ⧸ π.stabIn U v)
  rw [nAverage, cosetSum_eq_sum]
  exact W.smul_mem _ (W.sum_mem fun q _ => hW _ (Quotient.out q).2 v hv)

end SmoothRep

namespace LocalGL2

open GL2 SmoothRep

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

section Matrices

variable (ϖ : K) (hϖ : ϖ ≠ 0)

/-- The matrix $\Pi = \begin{pmatrix} 0 & 1 \\ \varpi & 0 \end{pmatrix}$ of $GL_2(K)$. It normalizes the pro-$p$ Iwahori subgroup. -/
def iwahoriPi : GL (Fin 2) K :=
  ⟨!![0, 1; ϖ, 0], !![0, ϖ⁻¹; 1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [hϖ],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [hϖ]⟩

variable {ϖ hϖ}

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Conjugation by $\Pi$: $\Pi \, n(x) \, \Pi^{-1} = \bar n(\varpi x)$. -/
theorem iwahoriPi_mul_unip_mul_inv (x : K) :
    iwahoriPi ϖ hϖ * unip x * (iwahoriPi ϖ hϖ)⁻¹ = lowerUnip (ϖ * x) := by
  refine Units.ext ?_
  change !![0, 1; ϖ, 0] * !![1, x; 0, 1] * !![0, ϖ⁻¹; 1, 0] = !![1, 0; ϖ * x, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hϖ]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Conjugation by $\Pi$: $\Pi \, \bar n(y) \, \Pi^{-1} = n(y / \varpi)$. -/
theorem iwahoriPi_mul_lowerUnip_mul_inv (y : K) :
    iwahoriPi ϖ hϖ * lowerUnip y * (iwahoriPi ϖ hϖ)⁻¹ = unip (y / ϖ) := by
  refine Units.ext ?_
  change !![0, 1; ϖ, 0] * !![1, 0; y, 1] * !![0, ϖ⁻¹; 1, 0] = !![1, y / ϖ; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hϖ, div_eq_mul_inv]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- On the diagonal torus, conjugation by $\Pi$ is conjugation by $w$. -/
theorem iwahoriPi_mul_torus_mul_inv {t : GL (Fin 2) K} (ht : t ∈ torus K) :
    iwahoriPi ϖ hϖ * t * (iwahoriPi ϖ hϖ)⁻¹ = weyl * t * weyl⁻¹ := by
  rw [mem_torus] at ht
  refine Units.ext ?_
  rw [weyl_inv]
  change !![0, 1; ϖ, 0] * t.1 * !![0, ϖ⁻¹; 1, 0] = !![0, 1; 1, 0] * t.1 * !![0, 1; 1, 0]
  rw [Matrix.eta_fin_two t.1, ht.1, ht.2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Conjugation by $a^{-1} = w \Pi^{-1} = \mathrm{diag}(1, \varpi^{-1})$: $a^{-1} n(y) a = n(\varpi y)$. -/
theorem weyl_mul_iwahoriPi_inv_conj_unip (y : K) :
    weyl * (iwahoriPi ϖ hϖ)⁻¹ * unip y * (weyl * (iwahoriPi ϖ hϖ)⁻¹)⁻¹ = unip (ϖ * y) := by
  refine Units.ext ?_
  rw [_root_.mul_inv_rev, inv_inv, weyl_inv]
  change !![0, 1; 1, 0] * !![0, ϖ⁻¹; 1, 0] * !![1, y; 0, 1] * (!![0, 1; ϖ, 0] * !![0, 1; 1, 0]) =
    !![1, ϖ * y; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hϖ, mul_comm]

end Matrices

section Iwahori

variable (π : SmoothRep (GL (Fin 2) K))

/-- The space of vectors fixed by $K_1$ and by $N(\mathcal{O}_K)$: the vectors fixed by the pro-$p$ Iwahori subgroup $I_1 = K_1 N(\mathcal{O}_K)$. -/
def iwahoriFixed : Submodule ℂ π.V :=
  levelZeroFixed π ⊓ fixedVectors π.ρ (unipBall K 1)

variable {π}

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- An element of $GL_2(\mathcal{O}_K)$ in $N$ has an integral upper right entry. -/
theorem valuation_le_one_of_unip_mem {x : K} (h : unip x ∈ maxCompact K) : valuation K x ≤ 1 := by
  simpa [unip_val] using h.1 0 1

/-- Each element of $k_K$ is the reduction of an integral element $x$, and the reduction of $n(x)$ is $n(\bar x)$. -/
theorem exists_redGL_unip (c : 𝓀[K]) :
    ∃ (x : K) (hx : valuation K x ≤ 1), redGL K ⟨unip x, unip_mem_maxCompact hx⟩ = unip c := by
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[K]) c
  exact ⟨b, b.2, redGL_unip b.2⟩

/-- The reduction of $w$ is $w$. -/
theorem redGL_weyl : redGL K ⟨weyl, weyl_mem_maxCompact⟩ = weyl := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [redGL_apply]
  fin_cases i <;> fin_cases j
  · change IsLocalRing.residue 𝒪[K] (0 : 𝒪[K]) = 0
    exact map_zero _
  · change IsLocalRing.residue 𝒪[K] (1 : 𝒪[K]) = 1
    exact map_one _
  · change IsLocalRing.residue 𝒪[K] (1 : 𝒪[K]) = 1
    exact map_one _
  · change IsLocalRing.residue 𝒪[K] (0 : 𝒪[K]) = 0
    exact map_zero _

/-- The action of $n(c)$ on $V^{K_1}$ is the action of $n(x)$ for an integral lift $x$ of $c$. -/
theorem exists_levelZeroFixedRep_unip (c : 𝓀[K]) :
    ∃ x : K, valuation K x ≤ 1 ∧ ∀ y : levelZeroFixed π,
      ((levelZeroFixedRep π (unip c) y : levelZeroFixed π) : π.V) = π.ρ (unip x) y := by
  obtain ⟨x, hx, e⟩ := exists_redGL_unip c
  exact ⟨x, hx, fun y => by rw [← e, levelZeroFixedRep_redGL]⟩

/-- On $V^{K_1}$, the average over $N(\mathcal{O}_K)$ is the average over $N(k_K)$. -/
theorem nAverage_unipBall_one_eq [Fintype 𝓀[K]] (y : levelZeroFixed π) :
    π.nAverage (unipBall K 1) y =
      (((Fintype.card 𝓀[K] : ℂ)⁻¹ • ∑ c, levelZeroFixedRep π (unip c) y : levelZeroFixed π) : π.V) := by
  set z : levelZeroFixed π := (Fintype.card 𝓀[K] : ℂ)⁻¹ • ∑ c, levelZeroFixedRep π (unip c) y
  have hU := isCompact_unipBall (K := K) 1
  have hz : ∀ g ∈ unipBall K 1, π.ρ g z = z := by
    rintro g ⟨hg, hg1⟩
    rw [eq_unip hg]
    have hx : valuation K (g.1 0 1) ≤ 1 := hg1
    rw [← levelZeroFixedRep_redGL π ⟨_, unip_mem_maxCompact hx⟩, redGL_unip hx]
    congr 1
    simp only [z, map_smul, ρ_unip_sum_unip]
  rw [← π.nAverage_eq_self hU hz]
  symm
  change π.avgProj hU (z : π.V) = π.avgProj hU (y : π.V)
  simp only [z, Submodule.coe_smul, Submodule.coe_sum, map_smul, map_sum]
  have : ∀ c : 𝓀[K], π.avgProj hU ((levelZeroFixedRep π (unip c) y : levelZeroFixed π) : π.V) =
      π.avgProj hU (y : π.V) := by
    intro c
    obtain ⟨x, hx, e⟩ := exists_levelZeroFixedRep_unip (π := π) c
    rw [e, π.avgProj_ρ hU ⟨unip_mem x, by simpa [unip_val] using hx⟩]
  simp only [this, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

/-- An $I_1$-fixed vector is fixed by $N(k_K)$ in the representation on $V^{K_1}$. -/
theorem levelZeroFixedRep_unip_of_mem {u : π.V} (hu : u ∈ iwahoriFixed π) (c : 𝓀[K]) :
    levelZeroFixedRep π (unip c) ⟨u, hu.1⟩ = ⟨u, hu.1⟩ := by
  obtain ⟨x, hx, e⟩ := exists_levelZeroFixedRep_unip (π := π) c
  exact Subtype.ext ((e _).trans (hu.2 _ ⟨unip_mem x, by simpa [unip_val] using hx⟩))

/-- A vector of $V^{K_1}$ fixed by $N(k_K)$ is fixed by $I_1$. -/
theorem mem_iwahoriFixed_of_forall (y : levelZeroFixed π)
    (hy : ∀ c, levelZeroFixedRep π (unip c) y = y) : (y : π.V) ∈ iwahoriFixed π := by
  refine ⟨y.2, ?_⟩
  rintro g ⟨hg, hg1⟩
  rw [eq_unip hg]
  have hx : valuation K (g.1 0 1) ≤ 1 := hg1
  rw [← levelZeroFixedRep_redGL π ⟨_, unip_mem_maxCompact hx⟩, redGL_unip hx, hy]

/-- **Injectivity of $T$.** Let $w$ be fixed by $I_1$ with average $0$ of $\pi(w) w$ over $N(\mathcal{O}_K)$. Then $w = 0$. -/
theorem eq_zero_of_nAverage_weyl_eq_zero {w : π.V} (hw : w ∈ iwahoriFixed π)
    (h : π.nAverage (unipBall K 1) (π.ρ weyl w) = 0) : w = 0 := by
  classical
  have : Fintype 𝓀[K] := Fintype.ofFinite _
  set w' : levelZeroFixed π := ⟨w, hw.1⟩
  have e : π.ρ weyl w = ((levelZeroFixedRep π weyl w' : levelZeroFixed π) : π.V) := by
    rw [← redGL_weyl, levelZeroFixedRep_redGL]
  rw [e, nAverage_unipBall_one_eq, Submodule.coe_eq_zero, smul_eq_zero, inv_eq_zero,
    Nat.cast_eq_zero] at h
  have h' := h.resolve_left Fintype.card_ne_zero
  have := eq_zero_of_sum_unip_weyl (levelZeroFixedRep π) (levelZeroFixedRep_unip_of_mem hw) h'
  exact congrArg Subtype.val this

variable (ϖ : K) (hϖ : ϖ ≠ 0) (hϖv : valuation K ϖ = uniformizer K)

include hϖv in
/-- **$\Pi$ normalizes $I_1$.** If $u$ is fixed by $I_1$, then so is $\pi(\Pi^{-1}) u$. -/
theorem ρ_iwahoriPi_inv_mem {u : π.V} (hu : u ∈ iwahoriFixed π) :
    π.ρ (iwahoriPi ϖ hϖ)⁻¹ u ∈ iwahoriFixed π := by
  have hK1 := hu.1
  have hN := hu.2
  have key : ∀ g, π.ρ (iwahoriPi ϖ hϖ * g * (iwahoriPi ϖ hϖ)⁻¹) u = u →
      π.ρ g (π.ρ (iwahoriPi ϖ hϖ)⁻¹ u) = π.ρ (iwahoriPi ϖ hϖ)⁻¹ u := by
    intro g hg
    conv_rhs => rw [← hg]
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
    congr 2
    group
  have hunip : ∀ x : K, valuation K x ≤ 1 → π.ρ (iwahoriPi ϖ hϖ * unip x * (iwahoriPi ϖ hϖ)⁻¹) u = u := by
    intro x hx
    rw [iwahoriPi_mul_unip_mul_inv]
    refine hK1 _ (lowerUnip_mem_congruence _ _ ?_)
    rw [map_mul, hϖv]
    calc uniformizer K * valuation K x ≤ uniformizer K * 1 := by gcongr
      _ < 1 := by rw [mul_one]; exact uniformizer_lt_one
  refine ⟨fun g hg => key g ?_, fun g hg => key g ?_⟩
  · obtain ⟨x, y, hy, ht⟩ := exists_unip_mul_torus_mul_lowerUnip one_ne_zero le_rfl hg
    set t := (unip x)⁻¹ * g * (lowerUnip y)⁻¹ with ht_def
    have hg' : g = unip x * t * lowerUnip y := by
      rw [ht_def]
      group
    have htK := (Subgroup.mem_inf.1 ht).2
    have hxK : unip x ∈ congruence K 1 one_ne_zero le_rfl := by
      have : unip x = g * (lowerUnip y)⁻¹ * t⁻¹ := by
        rw [hg']
        group
      rw [this]
      refine (congruence K 1 _ _).mul_mem ((congruence K 1 _ _).mul_mem hg
        ((congruence K 1 _ _).inv_mem (lowerUnip_mem_congruence _ _ hy)))
        ((congruence K 1 _ _).inv_mem htK)
    have hx := valuation_le_one_of_unip_mem (congruence_le_maxCompact one_ne_zero le_rfl hxK)
    have e : iwahoriPi ϖ hϖ * g * (iwahoriPi ϖ hϖ)⁻¹ =
        (iwahoriPi ϖ hϖ * unip x * (iwahoriPi ϖ hϖ)⁻¹) * (iwahoriPi ϖ hϖ * t * (iwahoriPi ϖ hϖ)⁻¹) *
          (iwahoriPi ϖ hϖ * lowerUnip y * (iwahoriPi ϖ hϖ)⁻¹) := by
      rw [hg']
      group
    rw [e, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      iwahoriPi_mul_lowerUnip_mul_inv, iwahoriPi_mul_torus_mul_inv (Subgroup.mem_inf.1 ht).1]
    have hy' : valuation K (y / ϖ) ≤ 1 := by
      rw [map_div₀, hϖv, div_le_one₀ uniformizer_pos]
      exact le_uniformizer_iff.2 hy
    rw [hN _ ⟨unip_mem _, by simpa [unip_val] using hy'⟩,
      hK1 _ (conj_mem_congruence weyl_mem_maxCompact htK), hunip x hx]
  · obtain ⟨hg, hg1⟩ := hg
    rw [eq_unip hg]
    exact hunip _ hg1

variable (K) in
/-- The subgroup $N_k$ of the $n(x)$ with $v(x) \le v(\varpi)^{-k}$. -/
noncomputable abbrev unipBallNat (k : ℕ) : Subgroup (GL (Fin 2) K) :=
  unipBall K (uniformizer K ^ (-(k : ℤ)))

/-- The subgroup $N(\mathcal{O}_K)$ is in $N_k$. -/
theorem unipBall_one_le_unipBallNat (k : ℕ) : unipBall K 1 ≤ unipBallNat K k := by
  rintro g ⟨hg, hg1⟩
  refine ⟨hg, hg1.trans ?_⟩
  have := (uniformizer_zpow_le_iff (K := K) (m := 0) (n := -(k : ℤ))).2 (by omega)
  simpa using this

include hϖv in
/-- Conjugation by $a^{-1} = w \Pi^{-1}$ takes $N_{k + 1}$ into $N_k$. -/
theorem conj_mem_unipBallNat {k : ℕ} {n : GL (Fin 2) K} (hn : n ∈ unipBallNat K (k + 1)) :
    weyl * (iwahoriPi ϖ hϖ)⁻¹ * n * (weyl * (iwahoriPi ϖ hϖ)⁻¹)⁻¹ ∈ unipBallNat K k := by
  obtain ⟨hn, hn1⟩ := hn
  rw [eq_unip hn, weyl_mul_iwahoriPi_inv_conj_unip]
  refine ⟨unip_mem _, ?_⟩
  have hu : uniformizer K ≠ 0 := uniformizer_ne_zero
  simp only [unip_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, map_mul, hϖv]
  calc uniformizer K * valuation K (n.1 0 1)
      ≤ uniformizer K * uniformizer K ^ (-((k + 1 : ℕ) : ℤ)) := by gcongr
    _ = uniformizer K ^ (-(k : ℤ)) := by
      rw [← zpow_one_add₀ hu]
      congr 1
      push_cast
      ring

include hϖv in
/-- Conjugation by $a = \Pi w$ takes $N_k$ into $N_{k + 1}$. -/
theorem conj_inv_mem_unipBallNat {k : ℕ} {m : GL (Fin 2) K} (hm : m ∈ unipBallNat K k) :
    (weyl * (iwahoriPi ϖ hϖ)⁻¹)⁻¹ * m * (weyl * (iwahoriPi ϖ hϖ)⁻¹) ∈ unipBallNat K (k + 1) := by
  obtain ⟨hm, hm1⟩ := hm
  have e : unip (m.1 0 1) = weyl * (iwahoriPi ϖ hϖ)⁻¹ * unip (m.1 0 1 / ϖ) * (weyl * (iwahoriPi ϖ hϖ)⁻¹)⁻¹ := by
    rw [weyl_mul_iwahoriPi_inv_conj_unip, mul_div_cancel₀ _ hϖ]
  rw [eq_unip hm, e, show ∀ b X : GL (Fin 2) K, b⁻¹ * (b * X * b⁻¹) * b = X from fun b X => by group]
  refine ⟨unip_mem _, ?_⟩
  have hu : uniformizer K ≠ 0 := uniformizer_ne_zero
  simp only [unip_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, map_div₀, hϖv]
  rw [div_le_iff₀ uniformizer_pos]
  calc valuation K (m.1 0 1) ≤ uniformizer K ^ (-(k : ℤ)) := hm1
    _ = uniformizer K ^ (-((k + 1 : ℕ) : ℤ)) * uniformizer K := by
      rw [← zpow_add_one₀ hu]
      congr 1
      push_cast
      ring

include hϖ hϖv in
/-- **The induction.** An $I_1$-fixed vector whose average over $N_k$ is $0$ is $0$. -/
theorem eq_zero_of_nAverage_unipBallNat_eq_zero (k : ℕ) {u : π.V} (hu : u ∈ iwahoriFixed π)
    (h : π.nAverage (unipBallNat K k) u = 0) : u = 0 := by
  induction k generalizing u with
  | zero =>
    have e : unipBallNat K 0 = unipBall K 1 := by simp [unipBallNat]
    rw [e, π.nAverage_eq_self (isCompact_unipBall 1) hu.2] at h
    exact h
  | succ k ih =>
    set b : GL (Fin 2) K := weyl * (iwahoriPi ϖ hϖ)⁻¹
    have hw := ρ_iwahoriPi_inv_mem ϖ hϖ hϖv hu
    have hx : π.ρ b u = π.ρ weyl (π.ρ (iwahoriPi ϖ hϖ)⁻¹ u) := by
      rw [map_mul, mul_apply_eq_comp]
    set Tu := π.nAverage (unipBall K 1) (π.ρ b u)
    have hTu : Tu ∈ iwahoriFixed π := by
      refine ⟨?_, π.nAverage_mem_fixedVectors (isCompact_unipBall 1) _⟩
      refine π.nAverage_mem (isCompact_unipBall 1) (fun n hn w hw' => ?_) ?_
      · exact levelZeroFixed_stable π ⟨n, by rw [eq_unip hn.1]; exact unip_mem_maxCompact hn.2⟩ hw'
      · rw [hx]
        exact levelZeroFixed_stable π ⟨weyl, weyl_mem_maxCompact⟩ hw.1
    have hT0 : π.nAverage (unipBallNat K k) Tu = 0 := by
      rw [π.nAverage_nAverage_of_le (isCompact_unipBall 1) (isCompact_unipBall _)
        (unipBall_one_le_unipBallNat k),
        ← π.ρ_nAverage_of_conj (isCompact_unipBall _) (isCompact_unipBall _)
          (fun n hn => conj_mem_unipBallNat ϖ hϖ hϖv hn)
          (fun m hm => conj_inv_mem_unipBallNat ϖ hϖ hϖv hm), h, map_zero]
    have hT : π.nAverage (unipBall K 1) (π.ρ weyl (π.ρ (iwahoriPi ϖ hϖ)⁻¹ u)) = 0 := by
      rw [← hx]
      exact ih hTu hT0
    have h0 := eq_zero_of_nAverage_weyl_eq_zero hw hT
    have : u = π.ρ (iwahoriPi ϖ hϖ) (π.ρ (iwahoriPi ϖ hϖ)⁻¹ u) := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [this, h0, map_zero]

end Iwahori

section Cuspidal

variable {π : SmoothRep (GL (Fin 2) K)}

/-- Each nonzero element of the value group is at most $v(\varpi)^{-k}$ for some $k \in \mathbb{N}$. -/
theorem exists_le_uniformizer_zpow {γ : ValueGroupWithZero K} (hγ : γ ≠ 0) :
    ∃ k : ℕ, γ ≤ uniformizer K ^ (-(k : ℤ)) := by
  obtain ⟨x, rfl⟩ := ValuativeRel.valuation_surjective γ
  have hx : x ≠ 0 := fun h => hγ (by rw [h, map_zero])
  obtain ⟨n, hn⟩ := exists_valuation_eq_zpow hx
  refine ⟨n.natAbs, ?_⟩
  rw [hn, uniformizer_zpow_le_iff]
  omega

/-- **The pro-$p$ Iwahori fixed vectors.** A smooth representation of $GL_2(K)$ with zero Jacquet module has no nonzero vector fixed by $K_1$ and by $N(\mathcal{O}_K)$. -/
theorem iwahoriFixed_eq_bot (hc : π.IsJacquetCuspidal) : iwahoriFixed π = ⊥ := by
  obtain ⟨ϖ, hϖv⟩ := ValuativeRel.valuation_surjective (uniformizer K)
  have hϖ : ϖ ≠ 0 := fun h => uniformizer_ne_zero (by rw [← hϖv, h, map_zero])
  refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
  obtain ⟨γ, hγ, h0⟩ := π.exists_nAverage_unipBall_eq_zero hc u
  obtain ⟨k, hk⟩ := exists_le_uniformizer_zpow hγ
  have hle : unipBall K γ ≤ unipBallNat K k := fun g hg => ⟨hg.1, hg.2.trans hk⟩
  refine eq_zero_of_nAverage_unipBallNat_eq_zero ϖ hϖ hϖv k hu ?_
  rw [← π.nAverage_nAverage_of_le (isCompact_unipBall _) (isCompact_unipBall _) hle, h0]
  have := π.finiteIndex_stabIn (isCompact_unipBall (K := K) (uniformizer K ^ (-(k : ℤ)))) 0
  simp [nAverage, cosetSum]

/-- **The level zero part is cuspidal.** For a smooth representation $\pi$ of $GL_2(K)$ with zero Jacquet module, the representation of $GL_2(k_K)$ on $V^{K_1}$ has no nonzero vector fixed by the upper unipotent matrices. -/
theorem levelZeroFixedRep_cuspidal (hc : π.IsJacquetCuspidal) (y : levelZeroFixed π)
    (hy : ∀ c, levelZeroFixedRep π (unip c) y = y) : y = 0 := by
  have h := mem_iwahoriFixed_of_forall y hy
  rw [iwahoriFixed_eq_bot hc, Submodule.mem_bot] at h
  exact Subtype.ext h

end Cuspidal

end LocalGL2

end Langlands
