/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.StrataReduce
import Langlands.Local.TypeIntertwining
import Langlands.Smooth.CuspidalCoefficients
import Langlands.Local.PSInputPropsProof

/-!
# Split strata and cuspidality

A stratum $(\mathfrak{J}, 2n, \alpha)$ is split when the diagonal entries of $\alpha$ are distinct modulo $\mathfrak{p}^{1-n}_F$. This file shows that an admissible representation of $GL_2(F)$ that contains a split stratum is not cuspidal: its Jacquet module is not zero.

## Main definitions

* `Langlands.LocalGL2.eigenSub`: the vectors on which a subgroup $U$ acts through a function $f$.
* `Langlands.LocalGL2.vecLineStab`: the subgroup of elements that preserve the line through a nonzero vector.
* `Langlands.LocalGL2.eig`: the eigenvalue of an element on a vector.
* `Langlands.LocalGL2.twistProj`: the sum of $\mathrm{eig}(l)^{-1} \pi(l)$ over coset representatives $l$ of $L / (L \cap M)$.

## Main results

* `Langlands.LocalGL2.twistProj_apply_self`: the operator maps $w$ to a positive multiple of $w$.
* `Langlands.LocalGL2.twistProj_apply_ρ`: the operator turns $\pi(h)$ into the scalar $\mathrm{eig}(h)$ on vectors fixed by $M$.
* `Langlands.LocalGL2.not_isJacquetCuspidal_of_split`: an admissible representation that contains a split stratum is not cuspidal.
* `Langlands.LocalGL2.exists_reduced_stratum_of_supercuspidal`: a twist of an irreducible supercuspidal representation is of level zero or contains a stratum that is not split.

## Proof notes

Write $U = U^{2n}_{\mathfrak{J}}$. The vectors on which $U$ acts through $\psi_\alpha$ form a nonzero space of vectors fixed by $U^{2n+1}_{\mathfrak{J}}$, so it is finite dimensional. The lower unipotent elements $\begin{pmatrix} 1 & 0 \\ c & 1 \end{pmatrix}$ with $c \in \mathfrak{p}_F$ commute, normalize $U$ and fix $\psi_\alpha$ on $U$. So they have a common eigenvector $w$ in that space.

If $\pi$ is cuspidal, then the average of $\pi(n) w$ over some compact group of upper unipotent elements $n$ vanishes. Let $L$ be the group of elements of $U^1_{\mathfrak{J}}$ that preserve the line through $w$. We apply to this vanishing sum the operator that sums $\mathrm{eig}(l)^{-1} \pi(l)$ over $L / (L \cap U^K_{\mathfrak{M}})$ for large $K$. The terms with $\pi(n) w = w$ give a positive multiple of $w$. For the other terms $n = \begin{pmatrix} 1 & u \\ 0 & 1 \end{pmatrix}$ with $v(u) < n$. Here an element $h \in L$ and its conjugate $n^{-1} h n \in L$ have different eigenvalues on $w$, because the diagonal entries of $\alpha$ are distinct modulo $\mathfrak{p}^{1-n}_F$. So the operator kills $\pi(n) w$. This gives $w = 0$, which is absurd.

## Still open

* The cuspidal type of a simple stratum (BH §15).

## References

* [C. J. Bushnell, G. Henniart, *The Local Langlands Conjecture for GL(2)*][bushnell-henniart], §13.
-/

universe u

namespace Langlands.LocalGL2

open ValuativeRel SmoothRep ChainOrder LocalGL1 GL2

section Eigen

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The vectors $v$ with $\pi(g) v = f(g) v$ for each $g \in U$. -/
def eigenSub (π : SmoothRep G) (U : Subgroup G) (f : G → ℂ) : Submodule ℂ π.V where
  carrier := {v | ∀ g ∈ U, π.ρ g v = f g • v}
  add_mem' ha hb g hg := by rw [map_add, ha g hg, hb g hg, smul_add]
  zero_mem' g _ := by rw [map_zero, smul_zero]
  smul_mem' c v hv g hg := by rw [map_smul, hv g hg, smul_comm]

/-- If $\pi(g) w = \kappa w$ with $w \ne 0$, then $\kappa \ne 0$. -/
theorem smul_ne_zero_of_ρ_eq (π : SmoothRep G) {w : π.V} (hw : w ≠ 0) {g : G} {κ : ℂ}
    (h : π.ρ g w = κ • w) : κ ≠ 0 := by
  rintro rfl
  apply hw
  calc w = π.ρ g⁻¹ (π.ρ g w) := by
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    _ = 0 := by rw [h, zero_smul, map_zero]

/-- The subgroup of elements $g$ with $\pi(g) w \in \mathbb{C} w$, for a nonzero vector $w$. -/
def vecLineStab (π : SmoothRep G) {w : π.V} (hw : w ≠ 0) : Subgroup G where
  carrier := {g | ∃ κ : ℂ, π.ρ g w = κ • w}
  one_mem' := ⟨1, by rw [map_one, one_apply_eq_self, one_smul]⟩
  mul_mem' := by
    rintro a b ⟨κ, hκ⟩ ⟨κ', hκ'⟩
    exact ⟨κ' * κ, by rw [map_mul, mul_apply_eq_comp, hκ', map_smul, hκ, smul_smul]⟩
  inv_mem' := by
    rintro a ⟨κ, hκ⟩
    have hκ0 := smul_ne_zero_of_ρ_eq π hw hκ
    refine ⟨κ⁻¹, ?_⟩
    have e : w = κ • π.ρ a⁻¹ w := by
      rw [← map_smul, ← hκ, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
        one_apply_eq_self]
    calc π.ρ a⁻¹ w = κ⁻¹ • κ • π.ρ a⁻¹ w := by rw [smul_smul, inv_mul_cancel₀ hκ0, one_smul]
      _ = κ⁻¹ • w := by rw [← e]

open Classical in
/-- The eigenvalue of $g$ on $w$, or $0$ if $w$ is not an eigenvector of $g$. -/
noncomputable def eig (π : SmoothRep G) (w : π.V) (g : G) : ℂ :=
  if h : ∃ κ : ℂ, π.ρ g w = κ • w then h.choose else 0

/-- For $g$ in the line stabilizer, $\pi(g) w = \mathrm{eig}(g) w$. -/
theorem eig_spec (π : SmoothRep G) {w : π.V} (hw : w ≠ 0) {g : G} (hg : g ∈ vecLineStab π hw) :
    π.ρ g w = eig π w g • w := by
  rw [eig, dite_eq_left (show ∃ κ : ℂ, π.ρ g w = κ • w from hg)]
  exact hg.choose_spec

/-- The eigenvalue is determined by the equation $\pi(g) w = \kappa w$. -/
theorem eig_eq (π : SmoothRep G) {w : π.V} (hw : w ≠ 0) {g : G} {κ : ℂ}
    (h : π.ρ g w = κ • w) : eig π w g = κ := by
  have h1 := eig_spec π hw (g := g) ⟨κ, h⟩
  rw [h] at h1
  exact (smul_left_injective ℂ hw h1).symm

/-- The eigenvalue is multiplicative on the line stabilizer. -/
theorem eig_mul (π : SmoothRep G) {w : π.V} (hw : w ≠ 0) {a b : G} (ha : a ∈ vecLineStab π hw)
    (hb : b ∈ vecLineStab π hw) : eig π w (a * b) = eig π w a * eig π w b :=
  eig_eq π hw (by
    rw [map_mul, mul_apply_eq_comp, eig_spec π hw hb, map_smul, eig_spec π hw ha, smul_smul,
      mul_comm])

/-- The eigenvalue does not vanish on the line stabilizer. -/
theorem eig_ne_zero (π : SmoothRep G) {w : π.V} (hw : w ≠ 0) {g : G} (hg : g ∈ vecLineStab π hw) :
    eig π w g ≠ 0 :=
  smul_ne_zero_of_ρ_eq π hw (eig_spec π hw hg)

variable (π : SmoothRep G) {w : π.V} (hw : w ≠ 0) (L M : Subgroup G)

/-- The operator $\sum_l \mathrm{eig}(l)^{-1} \pi(l)$, where $l$ runs over representatives of $L / (L \cap M)$. -/
noncomputable def twistProj [Fintype (L ⧸ M.subgroupOf L)] : Module.End ℂ π.V :=
  ∑ q : L ⧸ M.subgroupOf L, (eig π w ((Quotient.out q : L) : G))⁻¹ • π.ρ ((Quotient.out q : L) : G)

/-- The operator sends $w$ to the number of cosets times $w$. -/
theorem twistProj_apply_self [Fintype (L ⧸ M.subgroupOf L)] (hL : L ≤ vecLineStab π hw) :
    twistProj π (w := w) L M w = (Fintype.card (L ⧸ M.subgroupOf L) : ℂ) • w := by
  rw [twistProj, LinearMap.sum_apply]
  have h : ∀ q : L ⧸ M.subgroupOf L,
      ((eig π w ((Quotient.out q : L) : G))⁻¹ • π.ρ ((Quotient.out q : L) : G)) w = w := by
    intro q
    rw [LinearMap.smul_apply, eig_spec π hw (hL (Quotient.out q).2), smul_smul,
      inv_mul_cancel₀ (eig_ne_zero π hw (hL (Quotient.out q).2)), one_smul]
  rw [Finset.sum_congr rfl fun q _ => h q, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ]

/-- For $x$ fixed by $M$ and $h \in L$, the operator sends $\pi(h) x$ to $\mathrm{eig}(h)$ times the image of $x$. Here the eigenvalue is trivial on $L \cap M$ and $L \cap M$ is normal in $L$. -/
theorem twistProj_apply_ρ [(M.subgroupOf L).Normal] [Fintype (L ⧸ M.subgroupOf L)]
    (hL : L ≤ vecLineStab π hw) (hM : ∀ m ∈ L, m ∈ M → eig π w m = 1) {x : π.V}
    (hx : ∀ m ∈ M, π.ρ m x = x) (h : L) :
    twistProj π (w := w) L M (π.ρ h x) = eig π w h • twistProj π (w := w) L M x := by
  have key : ∀ l m : L, m ∈ M.subgroupOf L → (eig π w ((l * m : L) : G))⁻¹ • π.ρ ((l * m : L) : G) x =
      (eig π w (l : G))⁻¹ • π.ρ (l : G) x := by
    intro l m hm
    have hm' : (m : G) ∈ M := Subgroup.mem_subgroupOf.1 hm
    rw [Subgroup.coe_mul, eig_mul π hw (hL l.2) (hL m.2), hM _ m.2 hm', mul_one, map_mul,
      mul_apply_eq_comp, hx _ hm']
  have key2 : ∀ q : L ⧸ M.subgroupOf L,
      (eig π w ((Quotient.out (q * (h : L ⧸ M.subgroupOf L)) : L) : G))⁻¹ •
          π.ρ ((Quotient.out (q * (h : L ⧸ M.subgroupOf L)) : L) : G) x =
        (eig π w ((Quotient.out q * h : L) : G))⁻¹ • π.ρ ((Quotient.out q * h : L) : G) x := by
    intro q
    obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul (M.subgroupOf L) (Quotient.out q * h)
    have e : (QuotientGroup.mk (Quotient.out q * h) : L ⧸ M.subgroupOf L) = q * (h : L ⧸ M.subgroupOf L) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
    rw [← e, hm, key _ _ m.2]
  have hh := eig_ne_zero π hw (hL h.2)
  rw [twistProj, LinearMap.sum_apply, LinearMap.sum_apply, Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight (h : L ⧸ M.subgroupOf L))
  intro q
  rw [Equiv.coe_mulRight, LinearMap.smul_apply, LinearMap.smul_apply, key2,
    ← mul_apply_eq_comp, ← map_mul, Subgroup.coe_mul, eig_mul π hw (hL (Quotient.out q).2) (hL h.2),
    smul_smul]
  congr 1
  rw [mul_inv]
  field_simp

end Eigen

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- A criterion for membership in $\mathfrak{P}^k_{\mathfrak{J}}$ through lower bounds for the orders of the entries. -/
theorem mem_radPow_iwahori_of {k a b c : ℤ} {X : Matrix (Fin 2) (Fin 2) F} (hd : -(-k / 2) ≤ a)
    (ho : -((1 - k) / 2) ≤ b) (hl : -((-1 - k) / 2) ≤ c) (h00 : X 0 0 ∈ ordBall F a)
    (h01 : X 0 1 ∈ ordBall F b) (h10 : X 1 0 ∈ ordBall F c) (h11 : X 1 1 ∈ ordBall F a) :
    X ∈ radPow F iwahori k :=
  mem_radPow_iwahori_iff.2
    ⟨ordBall_anti hd h00, ordBall_anti ho h01, ordBall_anti hl h10, ordBall_anti hd h11⟩

/-- The group $U^k_{\mathfrak{J}}$ lies in $U^0_{\mathfrak{M}} = GL_2(\mathcal{O}_F)$. -/
theorem unitsFilt_iwahori_le_maximal_zero (k : ℕ) :
    unitsFilt F iwahori k ≤ unitsFilt F maximal 0 := by
  intro g hg
  have h0 := unitsFilt_anti (Nat.zero_le k) hg
  have hle := radPow_iwahori_two_mul_le (F := F) 0
  rw [mul_zero] at hle
  exact ⟨hle h0.1, hle h0.2.1, hle h0.2.2⟩

/-- For $c \in \mathfrak{p}_F$, the lower unipotent element with entry $c$ lies in $U^1_{\mathfrak{J}}$. -/
theorem lowerGL_mem_iwahori_one {c : F} (hc : c ∈ ordBall F 1) :
    lowerGL F c ∈ unitsFilt F iwahori 1 := by
  rw [mem_unitsFilt_iff le_rfl, val_lowerGL]
  refine mem_radPow_iwahori_of (a := 1) (b := 0) (c := 1) (by omega) (by omega) (by omega)
    ?_ ?_ ?_ ?_ <;> simp [zero_mem_ordBall, hc]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Lower unipotent elements commute. -/
theorem lowerGL_mul_comm (a b : F) : lowerGL F a * lowerGL F b = lowerGL F b * lowerGL F a := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, val_lowerGL, val_lowerGL, Matrix.mul_fin_two,
    Matrix.mul_fin_two]
  simp [add_comm]

/-- For $u \in \mathfrak{p}^n_F$, the upper unipotent element with entry $u$ lies in $U^{2n+1}_{\mathfrak{J}}$. -/
theorem unip_mem_iwahori {n : ℕ} {u : F} (hu : u ∈ ordBall F n) :
    unip u ∈ unitsFilt F iwahori (2 * n + 1) := by
  rw [mem_unitsFilt_iff (by omega), unip_val]
  refine mem_radPow_iwahori_of (a := n + 1) (b := n) (c := n + 1) (by push_cast; omega)
    (by push_cast; omega) (by push_cast; omega) ?_ ?_ ?_ ?_ <;> simp [zero_mem_ordBall, hu]

/-- If $a - 1$ and $b - 1$ lie in $\mathfrak{p}^n_F$ with $n \ge 1$, then $\mathrm{diag}(a, b) \in U^{2n}_{\mathfrak{J}}$. -/
theorem diagGL_mem_iwahori {n : ℕ} (hn : 1 ≤ n) {a b : Fˣ} (ha : (a : F) - 1 ∈ ordBall F n)
    (hb : (b : F) - 1 ∈ ordBall F n) : diagGL F a b ∈ unitsFilt F iwahori (2 * n) := by
  rw [mem_unitsFilt_iff (by omega), val_diagGL]
  refine mem_radPow_iwahori_of (a := n) (b := n) (c := n + 1) (by push_cast; omega)
    (by push_cast; omega) (by push_cast; omega) ?_ ?_ ?_ ?_ <;> simp [zero_mem_ordBall, ha, hb]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The value of $\psi_\alpha$ at a diagonal element. -/
theorem psiAlphaFun_diagGL (ψ : AddChar F ℂ) (α : Matrix (Fin 2) (Fin 2) F) (a b : Fˣ) :
    psiAlphaFun F ψ α (diagGL F a b) = ψ (α 0 0 * ((a : F) - 1) + α 1 1 * ((b : F) - 1)) := by
  rw [psiAlphaFun, val_diagGL, Matrix.trace_fin_two]
  congr 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- If $\alpha - \beta \in \mathfrak{P}^{1-k}_{\mathfrak{A}}$, then $\psi_\alpha$ and $\psi_\beta$ agree on $U^k_{\mathfrak{A}}$. -/
theorem psiAlphaFun_eq_of_sub_mem {ψ : AddChar F ℂ} (hψ : IsConductor ψ (-1)) {A : ChainOrder}
    {α β : Matrix (Fin 2) (Fin 2) F} {k : ℕ} (hk : 1 ≤ k) (h : α - β ∈ radPow F A (1 - k))
    {g : GL (Fin 2) F} (hg : g ∈ unitsFilt F A k) : psiAlphaFun F ψ α g = psiAlphaFun F ψ β g := by
  have hX := (mem_unitsFilt_iff hk).1 hg
  have e : (α * ((g : Matrix (Fin 2) (Fin 2) F) - 1)).trace =
      ((α - β) * ((g : Matrix (Fin 2) (Fin 2) F) - 1)).trace +
        (β * ((g : Matrix (Fin 2) (Fin 2) F) - 1)).trace := by
    rw [sub_mul, Matrix.trace_sub]
    ring
  rw [psiAlphaFun, psiAlphaFun, e, AddChar.map_add_eq_mul,
    hψ.trivial _ (by rw [neg_neg]; exact trace_mul_mem_ordBall_one (by omega) h hX), one_mul]

/-- For $k \in U^1_{\mathfrak{A}}$ and $\alpha \in \mathfrak{P}^m_{\mathfrak{A}}$, we have $k \alpha k^{-1} - \alpha \in \mathfrak{P}^{m+1}_{\mathfrak{A}}$. -/
theorem conj_sub_mem_radPow {A : ChainOrder} {k : GL (Fin 2) F} (hk : k ∈ unitsFilt F A 1) {m : ℤ}
    {α : Matrix (Fin 2) (Fin 2) F} (hα : α ∈ radPow F A m) :
    (k : Matrix (Fin 2) (Fin 2) F) * α * ((k⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) - α ∈
      radPow F A (m + 1) := by
  have hK := (mem_unitsFilt_iff le_rfl).1 hk
  rw [Nat.cast_one] at hK
  have hKK : (k : Matrix (Fin 2) (Fin 2) F) * ((k⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e : (k : Matrix (Fin 2) (Fin 2) F) * α * ((k⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) -
      α = (((k : Matrix (Fin 2) (Fin 2) F) - 1) * α - α * ((k : Matrix (Fin 2) (Fin 2) F) - 1)) *
        ((k⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
    calc _ = (k : Matrix (Fin 2) (Fin 2) F) * α * ((k⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) -
          α * ((k : Matrix (Fin 2) (Fin 2) F) *
            ((k⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) := by rw [hKK, mul_one]
      _ = _ := by noncomm_ring
  rw [e]
  have hinv := (unitsFilt_anti (Nat.zero_le 1) ((unitsFilt F A 1).inv_mem hk)).1
  have h1 := mul_mem_radPow hK hα
  have h2 := mul_mem_radPow hα hK
  rw [add_comm] at h2
  have := mul_mem_radPow (sub_mem h1 h2) hinv
  exact radPow_anti (by omega) this

/-- Conjugation by $k \in U^1_{\mathfrak{A}}$ preserves $\psi_\alpha$ on $U^j_{\mathfrak{A}}$ for $\alpha \in \mathfrak{P}^{-j}_{\mathfrak{A}}$. -/
theorem psiAlphaFun_conj_of_mem {ψ : AddChar F ℂ} (hψ : IsConductor ψ (-1)) {A : ChainOrder}
    {j : ℕ} (hj : 1 ≤ j) {α : Matrix (Fin 2) (Fin 2) F} (hα : α ∈ radPow F A (-(j : ℤ)))
    {k g : GL (Fin 2) F} (hk : k ∈ unitsFilt F A 1) (hg : g ∈ unitsFilt F A j) :
    psiAlphaFun F ψ α (k * g * k⁻¹) = psiAlphaFun F ψ α g := by
  rw [psiAlphaFun_conj_eq_conj]
  have h := conj_sub_mem_radPow ((unitsFilt F A 1).inv_mem hk) hα
  rw [inv_inv] at h
  exact psiAlphaFun_eq_of_sub_mem hψ hj (radPow_anti (by omega) h) hg

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Membership in `eigenSub`. -/
theorem mem_eigenSub {G : Type*} [Group G] [TopologicalSpace G] {π : SmoothRep G} {U : Subgroup G}
    {f : G → ℂ} {v : π.V} : v ∈ eigenSub π U f ↔ ∀ g ∈ U, π.ρ g v = f g • v :=
  Iff.rfl

/-- **A common eigenvector.** If an admissible $\pi$ contains the stratum $(\mathfrak{J}, 2n, \alpha)$, then some nonzero $w$ with $\pi(g) w = \psi_\alpha(g) w$ on $U^{2n}_{\mathfrak{J}}$ is an eigenvector of each lower unipotent element with entry in $\mathfrak{p}_F$. -/
theorem exists_split_eigenvector {ψ : AddChar F ℂ} (hψ : IsConductor ψ (-1))
    {π : SmoothRep (GL (Fin 2) F)} (hadm : π.IsAdmissible) {n : ℕ} (hn : 1 ≤ n)
    {α : Matrix (Fin 2) (Fin 2) F} (hα : α ∈ radPow F iwahori (-((2 * n : ℕ) : ℤ)))
    (h : ContainsOn π (unitsFilt F iwahori (2 * n)) (psiAlphaFun F ψ α)) :
    ∃ w : π.V, w ≠ 0 ∧ (∀ g ∈ unitsFilt F iwahori (2 * n), π.ρ g w = psiAlphaFun F ψ α g • w) ∧
      ∀ c ∈ ordBall F 1, ∃ κ : ℂ, π.ρ (lowerGL F c) w = κ • w := by
  set S := eigenSub π (unitsFilt F iwahori (2 * n)) (psiAlphaFun F ψ α)
  have hle : S ≤ fixedVectors π.ρ (unitsFilt F iwahori (2 * n + 1)) := by
    intro v hv g hg
    rw [mem_eigenSub.1 hv g (unitsFilt_anti (by omega) hg), psiAlphaFun_eq_one_of_mem hψ hα hg,
      one_smul]
  have := hadm _ (isOpen_unitsFilt iwahori (2 * n + 1))
  have hfin : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le hle
  obtain ⟨v, hv0, hv⟩ := h
  have hS : S ≠ ⊥ := fun hb => hv0 ((Submodule.mem_bot ℂ).1 (hb ▸ mem_eigenSub.2 hv))
  have hst : ∀ c : ordBall F 1, ∀ v ∈ S, π.ρ (lowerGL F (c : F)) v ∈ S := by
    intro c v hv
    rw [mem_eigenSub] at hv ⊢
    intro g hg
    have hl := lowerGL_mem_iwahori_one c.2
    have hl0 := unitsFilt_anti (Nat.zero_le 1) ((unitsFilt F iwahori 1).inv_mem hl)
    have hg' := conj_mem_unitsFilt hl0 hg
    rw [inv_inv] at hg'
    have hc' := psiAlphaFun_conj_of_mem hψ (by omega) hα ((unitsFilt F iwahori 1).inv_mem hl) hg
    rw [inv_inv] at hc'
    have e : g * lowerGL F c = lowerGL F c * ((lowerGL F c)⁻¹ * g * lowerGL F c) := by group
    rw [← mul_apply_eq_comp, ← map_mul, e, map_mul, mul_apply_eq_comp, hv _ hg', map_smul, hc']
  have hcomm : ∀ c d : ordBall F 1, ∀ v ∈ S, π.ρ (lowerGL F (c : F)) (π.ρ (lowerGL F (d : F)) v) =
      π.ρ (lowerGL F (d : F)) (π.ρ (lowerGL F (c : F)) v) := by
    intro c d v _
    rw [← mul_apply_eq_comp, ← map_mul, lowerGL_mul_comm, map_mul, mul_apply_eq_comp]
  obtain ⟨w, hwS, hw0, hw⟩ := exists_common_eigenvector
    (fun c : ordBall F 1 => π.ρ (lowerGL F (c : F))) S hfin hS hst hcomm
  exact ⟨w, hw0, mem_eigenSub.1 hwS, fun c hc => hw ⟨c, hc⟩⟩

/-- **The witness.** Let the diagonal entries of $\alpha$ be distinct modulo $\mathfrak{p}^{1-n}_F$ and let $v(u) < n$. Then there are $s \in \mathfrak{p}^n_F$ and $Y \in \mathfrak{p}_F$ with $uY = s$ and $\psi(\alpha_{00} s) \ne \psi(\alpha_{11} s)$. -/
theorem exists_split_witness {ψ : AddChar F ℂ} (hψ : IsConductor ψ (-1)) {n : ℕ}
    {α : Matrix (Fin 2) (Fin 2) F} (hd : α 0 0 - α 1 1 ∉ ordBall F (1 - n)) {u : F}
    (hu : u ∉ ordBall F n) :
    ∃ s Y : F, s ∈ ordBall F n ∧ Y ∈ ordBall F 1 ∧ u * Y = s ∧ ψ (α 0 0 * s) ≠ ψ (α 1 1 * s) := by
  obtain ⟨x0, hx0, hψx⟩ := hψ.nontrivial
  have hx0' : x0 ≠ 0 := by
    rintro rfl
    exact hψx (AddChar.map_zero_eq_one ψ)
  have hx0o := (mem_ordBall_of_ne_zero hx0').1 hx0
  have hδ : α 0 0 - α 1 1 ≠ 0 := fun h0 => hd (h0 ▸ zero_mem_ordBall _)
  have hδo : ord F (α 0 0 - α 1 1) < 1 - n := by
    rw [mem_ordBall_of_ne_zero hδ] at hd
    omega
  have hu0 : u ≠ 0 := fun h0 => hu (h0 ▸ zero_mem_ordBall _)
  have huo : ord F u < n := by
    rw [mem_ordBall_of_ne_zero hu0] at hu
    omega
  obtain ⟨s, hs⟩ : ∃ s, s = x0 * (α 0 0 - α 1 1)⁻¹ := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := hs ▸ mul_ne_zero hx0' (inv_ne_zero hδ)
  have hso : ord F s = ord F x0 - ord F (α 0 0 - α 1 1) := by
    rw [hs, ord_mul hx0' (inv_ne_zero hδ), ord_inv hδ]
    ring
  have hY0 : s * u⁻¹ ≠ 0 := mul_ne_zero hs0 (inv_ne_zero hu0)
  refine ⟨s, s * u⁻¹, mem_ordBall_of_le hs0 (by omega),
    mem_ordBall_of_le hY0 (by rw [ord_mul hs0 (inv_ne_zero hu0), ord_inv hu0]; omega),
    by field_simp, ?_⟩
  intro heq
  have hx : (α 0 0 - α 1 1) * s = x0 := by
    rw [hs]
    field_simp
  have e : α 0 0 * s = x0 + α 1 1 * s := by linear_combination hx
  rw [e, AddChar.map_add_eq_mul] at heq
  have hne : ψ (α 1 1 * s) ≠ 0 := by
    intro h0
    have := AddChar.map_add_eq_mul ψ (α 1 1 * s) (-(α 1 1 * s))
    rw [add_neg_cancel, AddChar.map_zero_eq_one, h0, zero_mul] at this
    exact one_ne_zero this
  exact hψx (mul_right_cancel₀ hne (heq.trans (one_mul _).symm))

/-- **Split strata are not cuspidal** (BH §13). Let $\pi$ be admissible and contain a split stratum $(\mathfrak{J}, 2n, \alpha)$ with $n \ge 1$: the diagonal entries of $\alpha$ are distinct modulo $\mathfrak{p}^{1-n}_F$. Then the Jacquet module of $\pi$ is not zero. -/
theorem not_isJacquetCuspidal_of_split {ψ : AddChar F ℂ} (hψ : IsConductor ψ (-1))
    {π : SmoothRep (GL (Fin 2) F)} (hadm : π.IsAdmissible) {n : ℕ} (hn : 1 ≤ n)
    {α : Matrix (Fin 2) (Fin 2) F} (hα : α ∈ radPow F iwahori (-((2 * n : ℕ) : ℤ)))
    (hd : α 0 0 - α 1 1 ∉ ordBall F (1 - n))
    (h : ContainsOn π (unitsFilt F iwahori (2 * n)) (psiAlphaFun F ψ α)) :
    ¬ π.IsJacquetCuspidal := by
  classical
  intro hc
  obtain ⟨w, hw, hwU, hwl⟩ := exists_split_eigenvector hψ hadm hn hα h
  have hUs : ∀ g ∈ unitsFilt F iwahori (2 * n), g ∈ vecLineStab π hw := fun g hg => ⟨_, hwU g hg⟩
  have heigU : ∀ g ∈ unitsFilt F iwahori (2 * n), eig π w g = psiAlphaFun F ψ α g :=
    fun g hg => eig_eq π hw (hwU g hg)
  obtain ⟨γ, -, hγ⟩ := π.exists_nAverage_unipBall_eq_zero hc w
  rw [π.nAverage_eq_zero_iff (isCompact_unipBall γ)] at hγ
  have := π.finiteIndex_stabIn (isCompact_unipBall (K := F) γ) w
  let : Fintype (unipBall F γ ⧸ π.stabIn (unipBall F γ) w) := Fintype.ofFinite _
  rw [cosetSum_eq_sum] at hγ
  -- A level `K` at which every vector in the coset sum is fixed.
  have hsm : ∀ q : unipBall F γ ⧸ π.stabIn (unipBall F γ) w, ∃ N : ℕ, 1 ≤ N ∧
      unitsFilt F maximal N ≤
        vecStabilizer π.ρ (π.ρ ((Quotient.out q : unipBall F γ) : GL (Fin 2) F) w) :=
    fun q => exists_unitsFilt_maximal_le (π.smooth _)
  choose Nq _ hNq using hsm
  obtain ⟨K, hK⟩ : ∃ K, K = Finset.univ.sup Nq + (n + 1) := ⟨_, rfl⟩
  have hKq : ∀ q : unipBall F γ ⧸ π.stabIn (unipBall F γ) w, ∀ m ∈ unitsFilt F maximal K,
      π.ρ m (π.ρ ((Quotient.out q : unipBall F γ) : GL (Fin 2) F) w) =
        π.ρ ((Quotient.out q : unipBall F γ) : GL (Fin 2) F) w := fun q m hm =>
    hNq q (unitsFilt_anti (by have := Finset.le_sup (f := Nq) (Finset.mem_univ q); omega) hm)
  have hKI : unitsFilt F maximal K ≤ unitsFilt F iwahori (2 * n + 1) :=
    (unitsFilt_anti (by omega)).trans (unitsFilt_maximal_le_iwahori n)
  -- The group `L` and the operator `E`.
  set L := vecLineStab π hw ⊓ unitsFilt F iwahori 1 with hL
  set M := unitsFilt F maximal K with hM
  have hLM0 : L ≤ unitsFilt F maximal 0 := inf_le_right.trans (unitsFilt_iwahori_le_maximal_zero 1)
  have : (M.subgroupOf L).Normal := ⟨fun m hm l => by
    rw [Subgroup.mem_subgroupOf] at hm ⊢
    simpa using conj_mem_unitsFilt (hLM0 l.2) hm⟩
  have : (M.subgroupOf L).FiniteIndex := by
    have : CompactSpace (unitsFilt F maximal 0) :=
      isCompact_iff_compactSpace.mp (isCompact_unitsFilt maximal 0)
    have := Subgroup.quotient_finite_of_isOpen (M.subgroupOf (unitsFilt F maximal 0))
      ((isOpen_unitsFilt maximal K).preimage continuous_subtype_val)
    have h1 : (M.subgroupOf (unitsFilt F maximal 0)).FiniteIndex :=
      Subgroup.finiteIndex_of_finite_quotient
    exact ⟨mt (Subgroup.relIndex_eq_zero_of_le_right hLM0) h1.index_ne_zero⟩
  let : Fintype (L ⧸ M.subgroupOf L) := Fintype.ofFinite _
  have hLs : L ≤ vecLineStab π hw := inf_le_left
  have hM1 : ∀ m ∈ L, m ∈ M → eig π w m = 1 := fun m _ hm => by
    rw [heigU m (unitsFilt_anti (by omega) (hKI hm)), psiAlphaFun_eq_one_of_mem hψ hα (hKI hm)]
  have hterm : ∀ q : unipBall F γ ⧸ π.stabIn (unipBall F γ) w,
      twistProj π (w := w) L M (π.ρ ((Quotient.out q : unipBall F γ) : GL (Fin 2) F) w) =
        if π.ρ ((Quotient.out q : unipBall F γ) : GL (Fin 2) F) w = w then
          (Fintype.card (L ⧸ M.subgroupOf L) : ℂ) • w else 0 := by
    intro q
    split_ifs with hq
    · rw [hq]
      exact twistProj_apply_self π hw L M hLs
    obtain ⟨u, hgu⟩ : ∃ u : F, ((Quotient.out q : unipBall F γ) : GL (Fin 2) F) = unip u :=
      ⟨_, eq_unip ((mem_unipBall _).1 (Quotient.out q).2).1⟩
    have hu : u ∉ ordBall F n := fun hu => hq (by
      rw [hgu, hwU _ (unitsFilt_anti (by omega) (unip_mem_iwahori hu)),
        psiAlphaFun_eq_one_of_mem hψ hα (unip_mem_iwahori hu), one_smul])
    obtain ⟨s, Y, hs, hY, huY, hψs⟩ := exists_split_witness hψ hd hu
    have hs1 : (1 : F) + s ≠ 0 := by
      intro h0
      have hs' : s = -1 := by linear_combination h0
      rw [hs'] at hs
      have := (mem_ordBall_of_ne_zero (neg_ne_zero.2 one_ne_zero)).1 hs
      rw [ord_neg, ord_one] at this
      omega
    set t : Fˣ := Units.mk0 (1 + s) hs1 with ht
    have ht1 : (t : F) - 1 ∈ ordBall F n := by simpa [t] using hs
    have h11 : ((1 : Fˣ) : F) - 1 ∈ ordBall F n := by simp [zero_mem_ordBall]
    have hd1 := diagGL_mem_iwahori hn ht1 h11
    have hd2 := diagGL_mem_iwahori hn h11 ht1
    have ha2 := lowerGL_mem_iwahori_one hY
    have ha2s : lowerGL F Y ∈ vecLineStab π hw := hwl Y hY
    have hhL : diagGL F t 1 * lowerGL F Y ∈ L :=
      ⟨(vecLineStab π hw).mul_mem (hUs _ hd1) ha2s,
        (unitsFilt F iwahori 1).mul_mem (unitsFilt_anti (by omega) hd1) ha2⟩
    have hh's : lowerGL F Y * diagGL F 1 t ∈ vecLineStab π hw := (vecLineStab π hw).mul_mem ha2s (hUs _ hd2)
    have hcomm : diagGL F t 1 * lowerGL F Y * unip u = unip u * (lowerGL F Y * diagGL F 1 t) := by
      refine Units.ext ?_
      rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, val_diagGL, val_diagGL,
        val_lowerGL, unip_val, ht, Units.val_mk0, Units.val_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination huY | linear_combination -huY
    have hP : twistProj π (w := w) L M (π.ρ (diagGL F t 1 * lowerGL F Y)
        (π.ρ ((Quotient.out q : unipBall F γ) : GL (Fin 2) F) w)) =
        eig π w (diagGL F t 1 * lowerGL F Y) • twistProj π (w := w) L M
          (π.ρ ((Quotient.out q : unipBall F γ) : GL (Fin 2) F) w) :=
      twistProj_apply_ρ π hw L M hLs hM1 (hKq q) ⟨_, hhL⟩
    have hx : π.ρ (diagGL F t 1 * lowerGL F Y)
        (π.ρ ((Quotient.out q : unipBall F γ) : GL (Fin 2) F) w) =
        eig π w (lowerGL F Y * diagGL F 1 t) •
          π.ρ ((Quotient.out q : unipBall F γ) : GL (Fin 2) F) w := by
      rw [← mul_apply_eq_comp, ← map_mul, hgu, hcomm, map_mul, mul_apply_eq_comp,
        eig_spec π hw hh's, map_smul]
    rw [hx, map_smul] at hP
    have e1 : eig π w (diagGL F t 1) = ψ (α 0 0 * s) := by
      rw [heigU _ hd1, psiAlphaFun_diagGL]
      congr 1
      simp [t]
    have e2 : eig π w (diagGL F 1 t) = ψ (α 1 1 * s) := by
      rw [heigU _ hd2, psiAlphaFun_diagGL]
      congr 1
      simp [t]
    have hne : eig π w (lowerGL F Y * diagGL F 1 t) ≠ eig π w (diagGL F t 1 * lowerGL F Y) := by
      rw [eig_mul π hw ha2s (hUs _ hd2), eig_mul π hw (hUs _ hd1) ha2s, e1, e2,
        mul_comm (eig π w (lowerGL F Y))]
      intro heq
      exact hψs (mul_right_cancel₀ (eig_ne_zero π hw ha2s) heq).symm
    have := sub_eq_zero.2 hP
    rw [← sub_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have hE := congrArg (twistProj π (w := w) L M) hγ
  rw [map_sum, map_zero, Finset.sum_congr rfl fun q _ => hterm q, ← Finset.sum_filter,
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul] at hE
  obtain ⟨s0, hs0⟩ := QuotientGroup.mk_out_eq_mul (π.stabIn (unipBall F γ) w) 1
  have h1 : π.ρ ((Quotient.out (QuotientGroup.mk 1 : unipBall F γ ⧸ π.stabIn (unipBall F γ) w) :
      unipBall F γ) : GL (Fin 2) F) w = w := by
    rw [hs0, one_mul]
    exact (π.mem_stabIn (s0 : unipBall F γ)).1 s0.2
  have hpos : ((Finset.univ.filter fun q : unipBall F γ ⧸ π.stabIn (unipBall F γ) w =>
      π.ρ ((Quotient.out q : unipBall F γ) : GL (Fin 2) F) w = w).card : ℂ) *
        (Fintype.card (L ⧸ M.subgroupOf L) : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩))) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  exact hw ((smul_eq_zero.1 hE).resolve_left hpos)

/-- **Reduced strata of a supercuspidal representation.** Let $\pi$ be an irreducible supercuspidal representation of $GL_2(F)$. Then some twist $\pi' = \pi \otimes \chi \circ \det$ satisfies one of the following.
1. $\pi'$ has a nonzero vector fixed by $U^1_{\mathfrak{M}}$.
2. $\pi'$ contains a stratum $(\mathfrak{M}, n, \alpha)$ whose characteristic polynomial has no root in $\mathfrak{p}^{-n}_F$ modulo $\mathfrak{p}^{1-2n}_F$.
3. $\pi'$ contains a stratum $(\mathfrak{J}, 2m+1, \alpha)$ with $v(\alpha_{01}) = -m - 1$ and $v(\alpha_{10}) = -m$.

The split case of `Langlands.LocalGL2.exists_reduced_stratum` does not occur, by `Langlands.LocalGL2.not_isJacquetCuspidal_of_split`. -/
theorem exists_reduced_stratum_of_supercuspidal {ψ : AddChar F ℂ}
    (hψ : IsConductor ψ (-1)) (π : IrrRep (GL (Fin 2) F))
    (hsc : π.1.IsSupercuspidal (scalarGL F 2)) :
    ∃ (χ : Fˣ →* ℂˣ) (hχ : IsSmoothChar F χ),
      fixedVectors (π.1.twist (detChar F 2 χ) (isOpen_ker_detChar F 2 χ hχ)).ρ
          (unitsFilt F maximal 1) ≠ ⊥ ∨
      (∃ n : ℕ, 1 ≤ n ∧ ∃ α ∈ radPow F maximal (-(n : ℤ)),
        (∀ r ∈ ordBall F (-(n : ℤ)), r ^ 2 - (α 0 0 + α 1 1) * r +
          (α 0 0 * α 1 1 - α 0 1 * α 1 0) ∉ ordBall F (1 - 2 * n)) ∧
        ContainsOn (π.1.twist (detChar F 2 χ) (isOpen_ker_detChar F 2 χ hχ))
          (unitsFilt F maximal n) (psiAlphaFun F ψ α)) ∨
      (∃ m : ℕ, ∃ α ∈ radPow F iwahori (-((2 * m + 1 : ℕ) : ℤ)),
        α 0 1 ∉ ordBall F (-(m : ℤ)) ∧ α 1 0 ∉ ordBall F (1 - m) ∧
        ContainsOn (π.1.twist (detChar F 2 χ) (isOpen_ker_detChar F 2 χ hχ))
          (unitsFilt F iwahori (2 * m + 1)) (psiAlphaFun F ψ α)) := by
  obtain ⟨χ, hχ, h⟩ := exists_reduced_stratum hψ π.2.1.1 π.2.2
  refine ⟨χ, hχ, ?_⟩
  rcases h with h | ⟨n, hn, α, hα, hd, hc⟩ | h | h
  · exact Or.inl h
  · exfalso
    have hθ := isOpen_ker_detChar F 2 χ hχ
    exact not_isJacquetCuspidal_of_split hψ (π.2.2.twist _ hθ) hn hα hd hc
      (psSupercuspidalJacquet_holds F ⟨_, π.2.1.twist _ hθ, π.2.2.twist _ hθ⟩ (hsc.twist _ hθ))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end Langlands.LocalGL2
