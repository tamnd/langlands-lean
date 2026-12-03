/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.TypeNormalizerIso

/-!
# Intertwining types in the normalizer: the field and the character

Let $K$ be a nonarchimedean local field, and let the quadratic extensions be tamely ramified. This file proves the two statements that `Langlands.Local.TypeNormalizerIso` leaves open, `Langlands.LocalGL2.TypeNormalizerRamifiedField K` and `Langlands.LocalGL2.TypeNormalizerSameBasisIso K`. With the reduction in that file, it proves `Langlands.LocalGL2.TypeIntertwiningNormalizerIso K`, `Langlands.LocalGL2.TypeIntertwiningIso K` and `Langlands.LocalGL2.TypeRepInjective K`.

## Main results

* `Langlands.LocalGL2.exists_eq_psi_mul`: two additive characters $\psi$ and $\psi'$ of level one satisfy $\psi' = \psi(u \, \cdot)$ for a unit $u$ of $K$.
* `Langlands.LocalGL2.sub_smul_one_mem_radPow_of_forall_psiAlphaFun`: trace duality for the matrices of trace $0$. If $Y \in \mathfrak{P}^{1-2k}_{\mathfrak{A}}$ and $\psi(\mathrm{tr}(Y(x - 1))) = 1$ for each $x \in U^k_{\mathfrak{A}}$ of determinant $1$, then $Y - Y_{11} \in \mathfrak{P}^{1-k}_{\mathfrak{A}}$.
* `Langlands.LocalGL2.disc_add_sub_disc_mem`: the discriminant $\mathrm{tr}^2 - 4 \det$ is continuous for the filtration $\mathfrak{P}^k_{\mathfrak{A}}$.
* `Langlands.LocalGL2.sub_mem_or_sub_galConj_mem`: if $g^{-1} \beta g - \alpha \in \mathfrak{P}^{1-m}_{\mathfrak{A}}$ for a minimal $\alpha$, then $\beta$ is near $\alpha$ or near $\sigma(\alpha)$.
* `Langlands.LocalGL2.TameDatum.exists_smul_conj_sub_mem`: an intertwining element $g \in \mathfrak{K}_{\mathfrak{A}}$ gives $u g^{-1} \alpha' g - \alpha \in K + \mathfrak{P}^{1-m}_{\mathfrak{A}}$ for a unit $u$.
* `Langlands.LocalGL2.TameDatum.eq_comp_of_intertwinesWith_of_mul_mem_J`: a change of basis $b$ that conjugates $\iota$ to $\iota \circ \sigma$, with $b g \in J_\alpha$, gives $\xi = \xi' \circ \sigma$.
* `Langlands.LocalGL2.eq_of_mem_of_mem_of_not_mem_range`: two quadratic fields in $\bar K$ with a common element outside $K$ are equal.
* `Langlands.LocalGL2.typeNormalizerSameBasisIso_holds`: `Langlands.LocalGL2.TypeNormalizerSameBasisIso K` holds.
* `Langlands.LocalGL2.typeNormalizerRamifiedField_holds`: `Langlands.LocalGL2.TypeNormalizerRamifiedField K` holds.
* `Langlands.LocalGL2.typeIntertwiningNormalizerIso_holds`, `Langlands.LocalGL2.typeIntertwiningIso_holds`, `Langlands.LocalGL2.typeRepInjective_holds`: the consequences of the two statements.

## Proof

For the comparison of the characters, the character $x \mapsto \psi'(x)$ on $\mathfrak{p}^{-N}_K$ is trivial on $\mathfrak{p}_K$, and the characters $\psi(a \, \cdot)$ with $a \in \mathfrak{o}_K / \mathfrak{p}^{N+1}_K$ give all such characters by a count. The sets of good $a \in \mathfrak{o}_K$ for each $N$ are closed and decrease, so compactness gives one $a$ for all $N$. For trace duality, the elements $\begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix}$, $\begin{pmatrix} 1 & 0 \\ x & 1 \end{pmatrix}$ and $\mathrm{diag}(t, t^{-1})$ of $U^k_{\mathfrak{A}}$ control the entries $Y_{10}$, $Y_{01}$ and $Y_{00} - Y_{11}$. The intertwining relation on the elements of determinant $1$ of $U^m_{\mathfrak{A}}$, with $n = 2m - 1$, then gives the congruence $u g^{-1} \alpha' g - c - \alpha \in \mathfrak{P}^{1-m}_{\mathfrak{A}}$. For one field $L$, the element $\beta = u \alpha' - c$ is near $\alpha$ or near $\sigma(\alpha)$, because $(\alpha - \beta)(\alpha - \sigma(\beta)) \in \mathfrak{p}^{1-m-n}_L$ by the equation of Cayley and Hamilton and $\alpha - \sigma(\alpha)$ has order at most $-n$. In the first case $g \in J_\alpha$. In the second case $b g \in J_\alpha$ for the change of basis $b$ from $v$ to $\sigma^{-1}(v)$. For the Iwahori order, the discriminant $d$ of $u g^{-1} \alpha' g - c$ is $u^2$ times the discriminant of $\alpha'$, and $d$ is the discriminant $\delta$ of $\alpha$ times a unit of $U^1_K$. Since $p \ne 2$, this unit is a square $b^2$. Thus $u (\alpha' - \sigma(\alpha')) = \pm b (\alpha - \sigma(\alpha))$ in $\bar K$, and this element is not in $K$, so $L = L'$.

## Still open

* Nothing in this file. The proofs do not need $\mathfrak{A}$ to be the Iwahori order except in the last step, where $e_{\mathfrak{A}} = 2$ gives $\mathrm{ord}_K(\delta) \le -n$.

## References

* C. J. Bushnell and G. Henniart, The local Langlands conjecture for GL(2), Grundlehren 335, Springer, 2006, §§13, 15 and 20.
-/

namespace Langlands.LocalGL2

universe u v

open Langlands.WeilGroup Langlands.WeilGroup.FiniteExt ValuativeRel Matrix LocalGL1 ChainOrder

section LevelOne

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Each element of $K$ lies in a ball $\mathfrak{p}^{-N}_K$ with $N \ge 0$. -/
theorem exists_nat_mem_ordBall_neg (x : K) : ∃ N : ℕ, x ∈ ordBall K (-(N : ℤ)) := by
  by_cases hx : x = 0
  · exact ⟨0, hx ▸ zero_mem_ordBall _⟩
  · refine ⟨(-ord K x).toNat, mem_ordBall_of_le hx ?_⟩
    omega

/-- **Two characters of level one agree on a ball up to a unit.** Let $\psi$ and $\psi'$ be characters of $K$ of level one and let $N \ge 0$. Then there is $a \in \mathfrak{o}_K$ with $\psi'(x) = \psi(a x)$ for each $x \in \mathfrak{p}^{-N}_K$. The proof shows that $z \mapsto \psi(\varpi^N z \, \cdot)$ is an injective map from the finite group $\mathfrak{p}^{-N}_K / \mathfrak{p}_K$ to its group of characters, which has the same number of elements. -/
theorem exists_eq_psi_mul_on_ordBall {ψ ψ' : AddChar K ℂ} (hψ : IsConductor ψ (-1))
    (hψ' : IsConductor ψ' (-1)) (N : ℕ) :
    ∃ a ∈ ordBall K 0, ∀ x ∈ ordBall K (-(N : ℤ)), ψ' x = ψ (a * x) := by
  let G := ordBallAddSubgroup (K := K) (-(N : ℤ))
  let H : AddSubgroup G := (ordBallAddSubgroup (K := K) 1).addSubgroupOf G
  have hH : ∀ y : G, y ∈ H ↔ (y : K) ∈ ordBall K 1 := fun y => AddSubgroup.mem_addSubgroupOf
  set γ : K := (unif K : K) ^ (N : ℤ) with hγ
  have hγ0 : γ ≠ 0 := zpow_ne_zero _ (unif K).ne_zero
  have hγo : ord K γ = N := by rw [hγ, ord_zpow, ord_unif, mul_one]
  have hγb : γ ∈ ordBall K N := mem_ordBall_of_le hγ0 hγo.ge
  have hpair : ∀ z y : K, z ∈ ordBall K 1 → y ∈ ordBall K (-(N : ℤ)) → ψ (γ * z * y) = 1 := by
    intro z y hz hy
    refine hψ.trivial _ ?_
    rw [neg_neg]
    exact mem_ordBall_congr (by ring) (mul_mem_ordBall_add (mul_mem_ordBall_add hγb hz) hy)
  let χ : K → AddChar G ℂ := fun c => ψ.compAddMonoidHom ((AddMonoidHom.mulLeft c).comp G.subtype)
  have hχ : ∀ (c : K) (y : G), χ c y = ψ (c * y) := fun c y => rfl
  have hwell : ∀ z : G, ∀ h ∈ H, χ (γ * z) h = 1 := by
    intro z h hh
    rw [hχ, show γ * (z : K) * h = γ * h * z by ring]
    exact hpair _ _ ((hH h).1 hh) z.2
  let Ψ : G ⧸ H → AddChar (G ⧸ H) ℂ := fun q => Quotient.liftOn' q
    (fun z => quotChar (χ (γ * z)) (hwell z)) (by
      intro a b hab
      rw [QuotientAddGroup.leftRel_apply] at hab
      refine DFunLike.ext _ _ fun q => ?_
      induction q using QuotientAddGroup.induction_on with | H y => ?_
      show ψ (γ * a * y) = ψ (γ * b * y)
      have hb : γ * (b : K) * y = γ * a * y + γ * ((-a + b : G) : K) * y := by
        push_cast
        ring
      rw [hb, AddChar.map_add_eq_mul, hpair _ _ ((hH _).1 hab) y.2, mul_one])
  have hΨ : ∀ z y : G, Ψ (QuotientAddGroup.mk z) (QuotientAddGroup.mk y) = ψ (γ * z * y) :=
    fun z y => rfl
  have hinj : Function.Injective Ψ := by
    intro q₁ q₂ hq
    induction q₁ using QuotientAddGroup.induction_on with | H a => ?_
    induction q₂ using QuotientAddGroup.induction_on with | H b => ?_
    have hall : ∀ y ∈ ordBall K (-(N : ℤ)), ψ (y * (γ * ((b : K) - a))) = 1 := by
      intro y hy
      have h1 := congrArg (fun f : AddChar (G ⧸ H) ℂ => f (QuotientAddGroup.mk ⟨y, hy⟩)) hq
      simp only [hΨ] at h1
      have hb : γ * (b : K) * y = γ * a * y + y * (γ * ((b : K) - a)) := by ring
      rw [hb, AddChar.map_add_eq_mul] at h1
      exact (mul_eq_left₀ (addChar_ne_zero ψ _)).1 h1.symm
    have h1 := (hψ.forall_mul_iff _ _).1 hall
    rw [mul_mem_ordBall_iff hγ0, hγo] at h1
    rw [QuotientAddGroup.eq, hH]
    have h3 : ((-a + b : G) : K) = (b : K) - a := by
      push_cast
      ring
    rw [h3]
    exact mem_ordBall_congr (by ring) h1
  have : CompactSpace G := isCompact_iff_compactSpace.mp (isCompact_ordBall _)
  have hopen : IsOpen (H : Set G) := by
    rw [AddSubgroup.coe_addSubgroupOf]
    exact (isOpen_ordBall 1).preimage continuous_subtype_val
  have : Finite (G ⧸ H) := AddSubgroup.quotient_finite_of_isOpen H hopen
  classical
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hbij : Function.Bijective Ψ :=
    (Fintype.bijective_iff_injective_and_card Ψ).2 ⟨hinj, AddChar.card_eq.symm⟩
  have hψ'H : ∀ h ∈ H, ψ'.compAddMonoidHom G.subtype h = 1 := fun h hh =>
    hψ'.trivial _ (by rw [neg_neg]; exact (hH h).1 hh)
  obtain ⟨q, hq⟩ := hbij.2 (quotChar _ hψ'H)
  induction q using QuotientAddGroup.induction_on with | H z => ?_
  refine ⟨γ * z, ?_, fun y hy => ?_⟩
  · exact mem_ordBall_congr (by ring) (mul_mem_ordBall_add hγb z.2)
  · have h1 := congrArg (fun f : AddChar (G ⧸ H) ℂ => f (QuotientAddGroup.mk ⟨y, hy⟩)) hq
    simp only [hΨ, quotChar_mk] at h1
    exact h1.symm

/-- **Two characters of level one differ by a unit** (Bushnell and Henniart, 1.7). Let $\psi$ and $\psi'$ be characters of $K$ of level one. Then there is a unit $u \in \mathfrak{o}^\times_K$ with $\psi'(x) = \psi(u x)$ for each $x \in K$. The sets of $a \in \mathfrak{o}_K$ with $\psi' = \psi(a \, \cdot)$ on $\mathfrak{p}^{-N}_K$ are closed, not empty and decreasing, so the compact set $\mathfrak{o}_K$ contains a point of all of them. Since $\psi'$ is not trivial on $\mathfrak{o}_K$, the point is a unit. -/
theorem exists_eq_psi_mul {ψ ψ' : AddChar K ℂ} (hψ : IsConductor ψ (-1))
    (hψ' : IsConductor ψ' (-1)) : ∃ u : K, u ≠ 0 ∧ ord K u = 0 ∧ ∀ x, ψ' x = ψ (u * x) := by
  let S : ℕ → Set K := fun N =>
    ordBall K 0 ∩ {a | ∀ x ∈ ordBall K (-(N : ℤ)), ψ' x = ψ (a * x)}
  have hS : ∀ N, (S N).Nonempty := fun N => by
    obtain ⟨a, ha, h⟩ := exists_eq_psi_mul_on_ordBall hψ hψ' N
    exact ⟨a, ha, h⟩
  have hanti : Antitone S := by
    intro M N hMN a ha
    exact ⟨ha.1, fun x hx => ha.2 x (ordBall_anti (by omega) hx)⟩
  have hc := hψ.continuous
  have hclosed : ∀ N, IsClosed (S N) := by
    intro N
    refine (isClosed_ordBall 0).inter ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq continuous_const (hc.comp (continuous_id.mul continuous_const))
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    hanti.directed_ge hS
    (fun N => (isCompact_ordBall 0).of_isClosed_subset (hclosed N) Set.inter_subset_left)
    hclosed
  have hu' := Set.mem_iInter.1 hu
  have hall : ∀ x, ψ' x = ψ (u * x) := fun x => by
    obtain ⟨N, hN⟩ := exists_nat_mem_ordBall_neg x
    exact (hu' N).2 x hN
  obtain ⟨x₀, hx₀, hne⟩ := hψ'.nontrivial
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hne (by rw [hall, zero_mul, AddChar.map_zero_eq_one])
  refine ⟨u, hu0, le_antisymm ?_ ((mem_ordBall_of_ne_zero hu0).1 (hu' 0).1), hall⟩
  by_contra hlt
  apply hne
  rw [hall]
  refine hψ.trivial _ ?_
  rw [neg_neg]
  have h1 : u ∈ ordBall K 1 := mem_ordBall_of_le hu0 (by omega)
  exact mem_ordBall_congr (by ring) (mul_mem_ordBall_add h1 hx₀)

end LevelOne

section Duality

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- The bound of the term of degree two in the diagonal test: $b(1 - 2k, 1, 1) + 2 b(k, 0, 0) \ge 1$. -/
theorem ChainOrder.one_le_bd_add_two_mul (A : ChainOrder) (k : ℤ) :
    1 ≤ A.bd (1 - 2 * k) 1 1 + 2 * A.bd k 0 0 := by
  cases A <;> simp [bd, e, wt]
  omega

/-- **Trace duality on the matrices of trace zero** (Bushnell and Henniart, 12.8 and 13.2). Let $\psi$ have level one, let $k \ge 1$ and let $Y \in \mathfrak{P}^{1-2k}_{\mathfrak{A}}$. If $\psi_Y(x) = \psi(\mathrm{tr}(Y (x - 1))) = 1$ for each $x \in U^k_{\mathfrak{A}}$ of determinant $1$, then $Y - Y_{11} \in \mathfrak{P}^{1-k}_{\mathfrak{A}}$. The test elements are the two unipotent elements and $\mathrm{diag}(t, t^{-1})$ with $t = 1 + s$. For the diagonal element, $\mathrm{tr}(Y (x - 1)) = (Y_{00} - Y_{11}) s + Y_{11} s^2 t^{-1}$, and $\psi$ is trivial on the second term. -/
theorem sub_smul_one_mem_radPow_of_forall_psiAlphaFun {ψ : AddChar K ℂ}
    (hψ : IsConductor ψ (-1)) {A : ChainOrder} {k : ℕ} (hk : 1 ≤ k)
    {Y : Matrix (Fin 2) (Fin 2) K} (hY : Y ∈ radPow K A (1 - 2 * k))
    (h : ∀ x ∈ unitsFilt K A k, Matrix.GeneralLinearGroup.det x = 1 → psiAlphaFun K ψ Y x = 1) :
    Y - Y 1 1 • (1 : Matrix (Fin 2) (Fin 2) K) ∈ radPow K A (1 - k) := by
  have h10 : Y 1 0 ∈ ordBall K (1 - A.bd k 0 1) := by
    have := (hψ.forall_mul_iff (A.bd k 0 1) (Y 1 0)).1 fun c hc => by
      rw [← psiAlphaFun_upperGL]
      exact h _ (upperGL_mem_unitsFilt_of_one_le hk hc) (det_upperGL c)
    exact mem_ordBall_congr (by ring) this
  have h01 : Y 0 1 ∈ ordBall K (1 - A.bd k 1 0) := by
    have := (hψ.forall_mul_iff (A.bd k 1 0) (Y 0 1)).1 fun c hc => by
      rw [← psiAlphaFun_lowerGL]
      exact h _ (lowerGL_mem_unitsFilt_of_one_le hk hc) (det_lowerGL c)
    exact mem_ordBall_congr (by ring) this
  have h00 : Y 0 0 - Y 1 1 ∈ ordBall K (1 - A.bd k 0 0) := by
    have := (hψ.forall_mul_iff (A.bd k 0 0) (Y 0 0 - Y 1 1)).1 fun s hs => by
      have hs1 : s ∈ ordBall K 1 := ordBall_anti (A.one_le_bd_self (by exact_mod_cast hk) 0) hs
      have ht := sub_one_mem_ordBall_one (x := 1 + s) (by rwa [add_sub_cancel_left])
      set t : Kˣ := Units.mk0 (1 + s) ht.1 with htdef
      have hti : ((t⁻¹ : Kˣ) : K) = (1 + s)⁻¹ := by rw [Units.val_inv_eq_inv_val, Units.val_mk0]
      have hti0 : (1 + s)⁻¹ ∈ ordBall K 0 :=
        mem_ordBall_of_le (inv_ne_zero ht.1) (by rw [ord_inv ht.1, ht.2, neg_zero])
      have he : (1 + s)⁻¹ - 1 = -s * (1 + s)⁻¹ := by
        field_simp [ht.1]
        ring
      have hx : diagGL K t t⁻¹ ∈ unitsFilt K A k := by
        rw [mem_unitsFilt_iff hk, val_diagGL, hti, Units.val_mk0]
        intro i j
        fin_cases i <;> fin_cases j
        · simpa [Matrix.one_fin_two] using hs
        · simpa [Matrix.one_fin_two] using zero_mem_ordBall _
        · simpa [Matrix.one_fin_two] using zero_mem_ordBall _
        · simp only [Matrix.one_fin_two, Matrix.sub_apply, Fin.mk_one, Fin.isValue,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Matrix.empty_val']
          rw [he, A.bd_self k 1 0]
          exact mem_ordBall_congr (by ring) (mul_mem_ordBall_add (neg_mem_ordBall hs) hti0)
      have hdet : Matrix.GeneralLinearGroup.det (diagGL K t t⁻¹) = 1 := by
        ext
        simp [Matrix.GeneralLinearGroup.val_det_apply, val_diagGL, Matrix.det_fin_two_of]
      have e := h _ hx hdet
      unfold psiAlphaFun at e
      have htr : (Y * (((diagGL K t t⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) - 1)).trace =
          s * (Y 0 0 - Y 1 1) + Y 1 1 * s * s * (1 + s)⁻¹ := by
        rw [val_diagGL, hti, Units.val_mk0, Matrix.trace_fin_two]
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_fin_two]
        field_simp [ht.1]
        ring
      rw [htr, AddChar.map_add_eq_mul] at e
      have h2 : ψ (Y 1 1 * s * s * (1 + s)⁻¹) = 1 := by
        refine hψ.trivial _ ?_
        rw [neg_neg]
        have hs' : s ∈ ordBall K (A.bd k 0 0) := hs
        have := mul_mem_ordBall_add (mul_mem_ordBall_add (mul_mem_ordBall_add (hY 1 1) hs')
          hs') hti0
        exact ordBall_anti (by have := A.one_le_bd_add_two_mul k; omega) this
      rwa [h2, mul_one] at e
    exact mem_ordBall_congr (by ring) this
  intro i j
  fin_cases i <;> fin_cases j
  · have e : (Y - Y 1 1 • (1 : Matrix (Fin 2) (Fin 2) K)) 0 0 = Y 0 0 - Y 1 1 := by simp
    simp only [Fin.zero_eta, Fin.isValue]
    rw [e]
    exact ordBall_anti (A.bd_one_sub_le k 0 0) h00
  · have e : (Y - Y 1 1 • (1 : Matrix (Fin 2) (Fin 2) K)) 0 1 = Y 0 1 := by simp
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    rw [e]
    exact ordBall_anti (A.bd_one_sub_le k 0 1) h01
  · have e : (Y - Y 1 1 • (1 : Matrix (Fin 2) (Fin 2) K)) 1 0 = Y 1 0 := by simp
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    rw [e]
    exact ordBall_anti (A.bd_one_sub_le k 1 0) h10
  · have e : (Y - Y 1 1 • (1 : Matrix (Fin 2) (Fin 2) K)) 1 1 = 0 := by simp
    simp only [Fin.mk_one, Fin.isValue]
    rw [e]
    exact zero_mem_ordBall _

end Duality

section Discriminant

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- **Cayley and Hamilton for $2 \times 2$ matrices.** The equation $B^2 - \mathrm{tr}(B) B + \det(B) = 0$. -/
theorem mul_self_sub_trace_smul_add_det_smul (B : Matrix (Fin 2) (Fin 2) F) :
    B * B - B.trace • B + B.det • (1 : Matrix (Fin 2) (Fin 2) F) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- For a $2 \times 2$ matrix, $\mathrm{tr}(B) = B + \mathrm{adj}(B)$. -/
theorem trace_smul_one_eq_add_adjugate (B : Matrix (Fin 2) (Fin 2) F) :
    B.trace • (1 : Matrix (Fin 2) (Fin 2) F) = B + B.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  ring

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- For $2 \times 2$ matrices the adjugate is additive. -/
theorem adjugate_add_fin_two (X Z : Matrix (Fin 2) (Fin 2) F) :
    (X + Z).adjugate = X.adjugate + Z.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> ring

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The discriminant $\mathrm{tr}(Y)^2 - 4 \det(Y)$ is the square of $Y - \mathrm{adj}(Y) = 2 Y - \mathrm{tr}(Y)$. -/
theorem sub_adjugate_mul_self (Y : Matrix (Fin 2) (Fin 2) F) :
    (Y - Y.adjugate) * (Y - Y.adjugate) =
      (Y.trace ^ 2 - 4 * Y.det) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.det_fin_two] <;> ring

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The discriminant does not change under conjugation. -/
theorem disc_conj (g : GL (Fin 2) F) (Y : Matrix (Fin 2) (Fin 2) F) :
    (((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * Y *
        (g : Matrix (Fin 2) (Fin 2) F)).trace ^ 2 -
        4 * (((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * Y *
          (g : Matrix (Fin 2) (Fin 2) F)).det = Y.trace ^ 2 - 4 * Y.det := by
  have ht : (((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * Y *
      (g : Matrix (Fin 2) (Fin 2) F)).trace = Y.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  have hd : (((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * Y *
      (g : Matrix (Fin 2) (Fin 2) F)).det = Y.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det _) Y.det, mul_assoc,
      ← Matrix.det_mul, Units.inv_mul, Matrix.det_one, mul_one]
  rw [ht, hd]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The discriminant of $u Y - c$ is $u^2$ times the discriminant of $Y$. -/
theorem disc_smul_sub_smul_one (u c : F) (Y : Matrix (Fin 2) (Fin 2) F) :
    (u • Y - c • (1 : Matrix (Fin 2) (Fin 2) F)).trace ^ 2 -
        4 * (u • Y - c • (1 : Matrix (Fin 2) (Fin 2) F)).det =
      u ^ 2 * (Y.trace ^ 2 - 4 * Y.det) := by
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

/-- **The discriminant is continuous.** Let $a \le b$, $X \in \mathfrak{P}^a_{\mathfrak{A}}$ and $Z \in \mathfrak{P}^b_{\mathfrak{A}}$. Then the discriminants of $X + Z$ and $X$ differ by an element of $\mathfrak{p}^{b(a + b, 0, 0)}_K$. The proof writes the discriminant as the square of $Y - \mathrm{adj}(Y)$. -/
theorem disc_add_sub_disc_mem {A : ChainOrder} {a b : ℤ} (hab : a ≤ b)
    {X Z : Matrix (Fin 2) (Fin 2) F} (hX : X ∈ radPow F A a) (hZ : Z ∈ radPow F A b) :
    ((X + Z).trace ^ 2 - 4 * (X + Z).det) - (X.trace ^ 2 - 4 * X.det) ∈
      ordBall F (A.bd (a + b) 0 0) := by
  set W := X - X.adjugate with hW
  set V := Z - Z.adjugate with hV
  have hWm : W ∈ radPow F A a := sub_mem hX (adjugate_mem_radPow hX)
  have hVm : V ∈ radPow F A b := sub_mem hZ (adjugate_mem_radPow hZ)
  have e1 : (X + Z) - (X + Z).adjugate = W + V := by
    rw [adjugate_add_fin_two, hW, hV]
    abel
  have e2 : (((X + Z).trace ^ 2 - 4 * (X + Z).det) - (X.trace ^ 2 - 4 * X.det)) •
      (1 : Matrix (Fin 2) (Fin 2) F) = W * V + V * W + V * V := by
    rw [sub_smul, ← sub_adjugate_mul_self, ← sub_adjugate_mul_self, e1, ← hW]
    noncomm_ring
  have hmem : W * V + V * W + V * V ∈ radPow F A (a + b) := by
    refine add_mem (add_mem (mul_mem_radPow hWm hVm) ?_) ?_
    · have := mul_mem_radPow hVm hWm
      rwa [add_comm b a] at this
    · exact radPow_anti (by omega) (mul_mem_radPow hVm hVm)
  rw [← e2] at hmem
  simpa using hmem 0 0

end Discriminant

section Conjugate

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Valuation.HasExtension (valuation F) (valuation E)] in
/-- The matrix of $u x - c$ is $u M(x) - c$. -/
theorem leftMulMatrix_smul_sub (v : Module.Basis (Fin 2) F E) (u c : F) (x : E) :
    Algebra.leftMulMatrix v (algebraMap F E u * x - algebraMap F E c) =
      u • Algebra.leftMulMatrix v x - c • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [map_sub, map_mul, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]

/-- If $x y \in \mathfrak{p}^N$ and $x \notin \mathfrak{p}^M$, then $y \in \mathfrak{p}^{N - M + 1}$. -/
theorem mem_ordBall_of_mul_mem_of_not_mem {x y : E} {M N : ℤ} (hxy : x * y ∈ ordBall E N)
    (hx : x ∉ ordBall E M) : y ∈ ordBall E (N - M + 1) := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ zero_mem_ordBall _)
  have hxo : ord E x < M := by
    by_contra h
    exact hx (mem_ordBall_of_le hx0 (not_lt.1 h))
  by_cases hy0 : y = 0
  · rw [hy0]
    exact zero_mem_ordBall _
  rw [mem_ordBall_of_ne_zero (mul_ne_zero hx0 hy0), ord_mul hx0 hy0] at hxy
  exact mem_ordBall_of_le hy0 (by omega)

/-- For $a \in \mathfrak{o}_F$, the image of $a$ lies in $\mathfrak{o}_E$. -/
theorem algebraMap_mem_ordBall_zero {a : F} (ha : a ≠ 0) (h : ord F a = 0) :
    algebraMap F E a ∈ ordBall E 0 :=
  mem_ordBall_of_le ((map_ne_zero _).2 ha) (by rw [ord_algebraMap_eq, h, mul_zero])

variable [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

/-- **A minimal element is far from its conjugate.** Let $E/F$ be tamely ramified and let $\alpha \in E$ be minimal of level $n$. Then $\alpha - \sigma(\alpha) \notin \mathfrak{p}^{1-n}_E$. Take $\beta \in \mathcal{O}_E$ whose trace $t$ is a unit (`exists_ord_trace_eq_zero`). Then $\alpha - \mathrm{tr}(\alpha \beta)/t = (\alpha - \sigma(\alpha)) \, \sigma(\beta)/t$, and $\sigma(\beta)/t$ is an integer. If $2 \ne 0$ in $k_F$, then $\beta = 1$ works, and this is the formula $\alpha - \mathrm{tr}(\alpha)/2 = (\alpha - \sigma(\alpha))/2$. -/
theorem IsMinimalElt.sub_galConj_not_mem (ht : IsTameQuadratic F E) {n : ℕ} {α : E}
    (hα : IsMinimalElt F n α) : α - galConj F E α ∉ ordBall E (1 - n) := by
  intro h
  obtain ⟨β, hβ, ht0, hto⟩ := exists_ord_trace_eq_zero ht
  set t := Algebra.trace F E β with htdef
  set s : E := algebraMap F E t⁻¹ with hs
  have hts : (β + galConj F E β) * s = 1 := by
    rw [hs, ← algebraMap_trace_eq_add, ← map_mul, mul_inv_cancel₀ ht0, map_one]
  have hsm : s ∈ ordBall E 0 := algebraMap_mem_ordBall_zero (inv_ne_zero ht0)
    (by rw [ord_inv ht0, hto, neg_zero])
  have hσβ : galConj F E β ∈ ordBall E 0 := (map_mem_ordBall_iff _ β 0).2 hβ
  have e : α - algebraMap F E (Algebra.trace F E (α * β) * t⁻¹) =
      (α - galConj F E α) * (galConj F E β * s) := by
    rw [map_mul, algebraMap_trace_eq_add, map_mul (galConj F E), ← hs]
    linear_combination (-α) * hts
  apply hα.2 (Algebra.trace F E (α * β) * t⁻¹)
  rw [e]
  exact mem_ordBall_congr (by ring) (mul_mem_ordBall_add h (mul_mem_ordBall_add hσβ hsm))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Valuation.HasExtension (valuation F) (valuation E)] in
/-- **The discriminant of an element.** For $x \in E$ and a basis $v$, the discriminant $\mathrm{tr}(M(x))^2 - 4 \det(M(x))$ is $(x - \sigma(x))^2$. -/
theorem algebraMap_disc_leftMulMatrix (v : Module.Basis (Fin 2) F E) (x : E) :
    algebraMap F E ((Algebra.leftMulMatrix v x).trace ^ 2 - 4 * (Algebra.leftMulMatrix v x).det) =
      (x - galConj F E x) ^ 2 := by
  rw [← Algebra.trace_eq_matrix_trace, ← Algebra.norm_eq_matrix_det, map_sub, map_mul, map_pow,
    algebraMap_trace_eq_add, algebraMap_norm_eq_mul, map_ofNat]
  ring

/-- **The discriminant of a minimal element has a large order.** Let $E/F$ be tamely ramified, let $v$ be adapted to $\mathfrak{A}$ and let $\alpha$ be minimal of level $n$. Then the discriminant $d$ of $M(\alpha)$ is not $0$, and $e_{\mathfrak{A}} \, \mathrm{ord}_F(d) \le -2n$. -/
theorem disc_ne_zero_and_ord_le (ht : IsTameQuadratic F E) {A : ChainOrder}
    {v : Module.Basis (Fin 2) F E} (hv : IsAdapted A v) {n : ℕ} {α : E} (hα : IsMinimalElt F n α) :
    (Algebra.leftMulMatrix v α).trace ^ 2 - 4 * (Algebra.leftMulMatrix v α).det ≠ 0 ∧
      A.e * ord F ((Algebra.leftMulMatrix v α).trace ^ 2 - 4 * (Algebra.leftMulMatrix v α).det) ≤
        -(2 * n) := by
  have hn := hα.sub_galConj_not_mem ht
  have h0 : α - galConj F E α ≠ 0 := fun h => hn (h ▸ zero_mem_ordBall _)
  have ho : ord E (α - galConj F E α) ≤ -n := by
    by_contra hc
    exact hn (mem_ordBall_of_le h0 (by omega))
  have e := algebraMap_disc_leftMulMatrix v α
  have hd0 : (Algebra.leftMulMatrix v α).trace ^ 2 - 4 * (Algebra.leftMulMatrix v α).det ≠ 0 := by
    intro hd
    rw [hd, map_zero] at e
    exact h0 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 e.symm)
  refine ⟨hd0, ?_⟩
  have := congrArg (ord E) e
  rw [ord_algebraMap_eq, hv.ramIdx_eq, pow_two (α - galConj F E α), ord_mul h0 h0] at this
  omega

/-- **The intertwining element conjugates $\beta$ near $\alpha$ or near $\sigma(\alpha)$.** Let $E/F$ be tamely ramified, let $v$ be adapted to $\mathfrak{A}$, let $\alpha$ be minimal of level $n$ and let $m \le n + 1$. Let $g \in GL_2(F)$ and $\beta \in E$ with $g^{-1} \beta g - \alpha \in \mathfrak{P}^{1-m}_{\mathfrak{A}}$. Then $\beta - \alpha$ or $\beta - \sigma(\alpha)$ lies in $\mathfrak{p}^{1-m}_E$. The proof applies the equation of Cayley and Hamilton for $B = g^{-1} \beta g$ to $\alpha = B - Z$. This gives $(\alpha - \beta)(\alpha - \sigma(\beta)) \in \mathfrak{p}^{1-m-n}_E$. Since $\alpha - \sigma(\alpha) \notin \mathfrak{p}^{1-n}_E$, one factor lies in $\mathfrak{p}^{1-m}_E$. -/
theorem sub_mem_or_sub_galConj_mem (ht : IsTameQuadratic F E) {A : ChainOrder}
    {v : Module.Basis (Fin 2) F E} (hv : IsAdapted A v) {n m : ℕ} {α β : E}
    (hα : IsMinimalElt F n α) (hmn : m ≤ n + 1) {g : GL (Fin 2) F}
    (hZ : ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * Algebra.leftMulMatrix v β *
      (g : Matrix (Fin 2) (Fin 2) F) - Algebra.leftMulMatrix v α ∈ radPow F A (1 - m)) :
    β - α ∈ ordBall E (1 - m) ∨ β - galConj F E α ∈ ordBall E (1 - m) := by
  set B := ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * Algebra.leftMulMatrix v β *
    (g : Matrix (Fin 2) (Fin 2) F) with hBdef
  set X := Algebra.leftMulMatrix v α with hXdef
  set Z := B - X with hZdef
  have hX : X ∈ radPow F A (-(n : ℤ)) := (hv.leftMulMatrix_mem_radPow_iff _ _).2 hα.1
  have hZ' : Z ∈ radPow F A (-(n : ℤ)) := radPow_anti (by omega) hZ
  have hB : B ∈ radPow F A (-(n : ℤ)) := by
    have := add_mem hZ' hX
    rwa [hZdef, sub_add_cancel] at this
  have htr : B.trace = Algebra.trace F E β := by
    rw [Algebra.trace_eq_matrix_trace v, hBdef, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Units.mul_inv, Matrix.one_mul]
  have hdet : B.det = Algebra.norm F β := by
    rw [Algebra.norm_eq_matrix_det v, hBdef, Matrix.det_mul, Matrix.det_mul,
      mul_comm (Matrix.det _) (Matrix.det _), mul_assoc, ← Matrix.det_mul, Units.inv_mul,
      Matrix.det_one, mul_one]
  have hP : (α - β) * (α - galConj F E β) = α * α - algebraMap F E (Algebra.trace F E β) * α +
      algebraMap F E (Algebra.norm F β) := by
    rw [algebraMap_trace_eq_add, algebraMap_norm_eq_mul]
    ring
  have hMP : Algebra.leftMulMatrix v ((α - β) * (α - galConj F E β)) =
      Z * Z - B * Z - Z * B + (B + B.adjugate) * Z := by
    have hCH := mul_self_sub_trace_smul_add_det_smul B
    have hadj : B.trace • Z = (B + B.adjugate) * Z := by
      rw [← trace_smul_one_eq_add_adjugate, Matrix.smul_mul, Matrix.one_mul]
    rw [hP, map_add, map_sub, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.one_mul, ← htr, ← hdet, ← hadj, ← hXdef]
    have hXe : X = B - Z := by rw [hZdef, sub_sub_cancel]
    have hBB : B * B = B.trace • B - B.det • (1 : Matrix (Fin 2) (Fin 2) F) := by
      rw [← sub_eq_zero, ← hCH]
      abel
    rw [hXe, smul_sub, sub_mul, mul_sub, mul_sub, hBB]
    simp only [mul_sub]
    abel
  have hPm : (α - β) * (α - galConj F E β) ∈ ordBall E (1 - m - n) := by
    rw [← hv.leftMulMatrix_mem_radPow_iff, hMP]
    have e1 : (1 : ℤ) - m - n = -n + (1 - m) := by ring
    have e2 : (1 : ℤ) - m - n = (1 - m) + -n := by ring
    have h1 : Z * Z ∈ radPow F A (1 - m - n) := radPow_anti (by omega) (mul_mem_radPow hZ hZ)
    have h2 : B * Z ∈ radPow F A (1 - m - n) := by
      rw [e1]
      exact mul_mem_radPow hB hZ
    have h3 : Z * B ∈ radPow F A (1 - m - n) := by
      rw [e2]
      exact mul_mem_radPow hZ hB
    have h4 : (B + B.adjugate) * Z ∈ radPow F A (1 - m - n) := by
      rw [e1]
      exact mul_mem_radPow (add_mem hB (adjugate_mem_radPow hB)) hZ
    exact add_mem (sub_mem (sub_mem h1 h2) h3) h4
  have hσ := hα.sub_galConj_not_mem ht
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨ha, hb⟩ := hcon
  have ha' : α - β ∉ ordBall E (1 - m) := by
    intro h
    apply ha
    have := neg_mem_ordBall h
    rwa [neg_sub] at this
  have hb' : α - galConj F E β ∉ ordBall E (1 - m) := by
    intro h
    apply hb
    have := neg_mem_ordBall ((map_mem_ordBall_iff (galConj F E) _ _).2 h)
    rwa [map_sub, galConj_galConj, neg_sub] at this
  have h1 := mem_ordBall_of_mul_mem_of_not_mem hPm ha'
  have h2 := mem_ordBall_of_mul_mem_of_not_mem (by rwa [mul_comm] at hPm) hb'
  apply hσ
  have e : α - galConj F E α = (α - β) + -galConj F E (α - galConj F E β) := by
    rw [map_sub, galConj_galConj]
    ring
  rw [e]
  refine add_mem_ordBall (mem_ordBall_congr (by ring) h2) (neg_mem_ordBall ?_)
  exact (map_mem_ordBall_iff _ _ _).2 (mem_ordBall_congr (by ring) h1)

end Conjugate

section Datum

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

namespace TameDatum

variable {L L' : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
  [Algebra.IsQuadraticExtension K L'] {ξ : Lˣ →* ℂˣ} {ξ' : L'ˣ →* ℂˣ}

/-- The level of a datum is $n = 2m - 1$ with $m = (n + 1)/2$. -/
theorem level_eq_two_mul_sub_one (D : TameDatum K L ξ) :
    (level D.ξ₀ : ℤ) = 2 * (((level D.ξ₀ + 1) / 2 : ℕ) : ℤ) - 1 := by
  obtain ⟨k, hk⟩ := D.odd
  omega

/-- **The congruence of two intertwining strata** (Bushnell and Henniart, 15.7). Let $D$ and $D'$ be data with the same chain order $\mathfrak{A}$ and the same level $n = 2m - 1$, and let $g \in \mathfrak{K}_{\mathfrak{A}}$ intertwine $\Lambda$ with $\Lambda'$. Then there are a unit $u$ of $K$ and $c \in K$ with $u g^{-1} \alpha' g - \alpha - c \in \mathfrak{P}^{1-m}_{\mathfrak{A}}$. The proof writes $\psi' = \psi(u \, \cdot)$. On the elements $x \in U^m_{\mathfrak{A}}$ of determinant $1$ the intertwining gives $\psi(\mathrm{tr}((u g^{-1} \alpha' g - \alpha)(x - 1))) = 1$, and trace duality on the matrices of trace $0$ gives the congruence. -/
theorem exists_smul_conj_sub_mem (D : TameDatum K L ξ) (D' : TameDatum K L' ξ')
    {g : GL (Fin 2) K} (hA : D'.A = D.A) (hn : level D'.ξ₀ = level D.ξ₀)
    (hgN : g ∈ normalizer K D.A) (hg : IntertwinesWith D.J D'.J D.Λ D'.Λ g) :
    ∃ u : K, u ≠ 0 ∧ ord K u = 0 ∧ ∃ c : K,
      u • (((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * Algebra.leftMulMatrix D'.v D'.α *
        (g : Matrix (Fin 2) (Fin 2) K)) - Algebra.leftMulMatrix D.v D.α -
          c • (1 : Matrix (Fin 2) (Fin 2) K) ∈
        radPow K D.A (1 - (((level D.ξ₀ + 1) / 2 : ℕ) : ℤ)) := by
  obtain ⟨u, hu0, huo, hu⟩ := exists_eq_psi_mul D.hψ D'.hψ
  have hm1 : 1 ≤ (level D.ξ₀ + 1) / 2 := by
    have := D.one_le_level
    omega
  have hnm := D.level_eq_two_mul_sub_one
  set C := ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * Algebra.leftMulMatrix D'.v D'.α *
    (g : Matrix (Fin 2) (Fin 2) K) with hC
  set Y := u • C - Algebra.leftMulMatrix D.v D.α with hYdef
  have hC' : C ∈ radPow K D.A (-(level D.ξ₀ : ℤ)) := by
    have h1 := D'.hα
    rw [hA, hn] at h1
    have := conj_mem_radPow_of_mem_normalizer ((normalizer K D.A).inv_mem hgN) h1
    rwa [inv_inv] at this
  have hY : Y ∈ radPow K D.A (1 - 2 * (((level D.ξ₀ + 1) / 2 : ℕ) : ℤ)) := by
    have h1 := smul_mem_radPow (mem_ordBall_of_le hu0 huo.ge) hC'
    rw [mul_zero, add_zero] at h1
    have h2 := sub_mem h1 D.hα
    rwa [show (1 : ℤ) - 2 * (((level D.ξ₀ + 1) / 2 : ℕ) : ℤ) = -(level D.ξ₀ : ℤ) by omega]
  have key : ∀ x ∈ unitsFilt K D.A ((level D.ξ₀ + 1) / 2),
      Matrix.GeneralLinearGroup.det x = 1 → psiAlphaFun K D.ψ Y x = 1 := by
    intro x hx hdet
    have hJ : x ∈ D.J := unitsFilt_le_jGroup D.hv _ hx
    have hx' : g * x * g⁻¹ ∈ unitsFilt K D'.A ((level D'.ξ₀ + 1) / 2) := by
      rw [hA, hn]
      exact conj_mem_unitsFilt_of_mem_normalizer hgN hm1 hx
    have hJ' : g * x * g⁻¹ ∈ D'.J := unitsFilt_le_jGroup D'.hv _ hx'
    have hdet' : Matrix.GeneralLinearGroup.det (g * x * g⁻¹) = 1 := by
      rw [map_mul, map_mul, hdet, mul_one, map_inv, mul_inv_cancel]
    have e : D'.Λ ⟨g * x * g⁻¹, hJ'⟩ = D.Λ ⟨x, hJ⟩ := hg ⟨x, hJ⟩ hJ'
    have e2 := congrArg (fun z : ℂˣ => (z : ℂ)) e
    rw [D'.Λ_eq_psiAlphaFun hx' hdet' hJ', D.Λ_eq_psiAlphaFun hx hdet hJ,
      psiAlphaFun_conj_eq_conj] at e2
    unfold psiAlphaFun at e2 ⊢
    rw [hu, ← hC] at e2
    have hs : (Y * ((x : Matrix (Fin 2) (Fin 2) K) - 1)).trace =
        u * (C * ((x : Matrix (Fin 2) (Fin 2) K) - 1)).trace -
          (Algebra.leftMulMatrix D.v D.α * ((x : Matrix (Fin 2) (Fin 2) K) - 1)).trace := by
      rw [hYdef, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    rw [hs]
    have h3 : D.ψ (u * (C * ((x : Matrix (Fin 2) (Fin 2) K) - 1)).trace -
          (Algebra.leftMulMatrix D.v D.α * ((x : Matrix (Fin 2) (Fin 2) K) - 1)).trace) *
        D.ψ (Algebra.leftMulMatrix D.v D.α * ((x : Matrix (Fin 2) (Fin 2) K) - 1)).trace =
          D.ψ (u * (C * ((x : Matrix (Fin 2) (Fin 2) K) - 1)).trace) := by
      rw [← AddChar.map_add_eq_mul, sub_add_cancel]
    rw [e2] at h3
    exact (mul_eq_right₀ (addChar_ne_zero _ _)).1 h3
  refine ⟨u, hu0, huo, Y 1 1, ?_⟩
  have := sub_smul_one_mem_radPow_of_forall_psiAlphaFun D.hψ hm1 hY key
  exact this

/-- **Conjugate characters from an intertwining element.** Let $D$ and $D'$ be data for $(L/K, \xi)$ and $(L/K, \zeta)$ with the same basis, let $\sigma$ be a $K$-automorphism of $L$, and let $b \in GL_2(K)$ with $b^{-1} \iota(y) b = \iota(\sigma(y))$ for each $y \in L^\times$. If $g$ intertwines $\Lambda$ with $\Lambda'$ and $b g \in J_\alpha$, then $\xi = \zeta \circ \sigma$. With $h = b g$, the element $h^{-1} \iota(y) h$ lies in $J_\alpha$, and $g h^{-1} \iota(y) h g^{-1} = \iota(\sigma(y))$. -/
theorem eq_comp_of_intertwinesWith_of_mul_mem_J {ζ : Lˣ →* ℂˣ} (D : TameDatum K L ξ)
    (D' : TameDatum K L ζ) (hv : D'.v = D.v) (σ : L ≃ₐ[K] L) {b g : GL (Fin 2) K}
    (hb : ∀ y : Lˣ, b⁻¹ * embGL D.v y * b = embGL D.v (unitsMap σ y))
    (hg : IntertwinesWith D.J D'.J D.Λ D'.Λ g) (hbg : b * g ∈ D.J) :
    ξ = ζ.comp (unitsMap σ) := by
  ext1 y
  have hy := embGL_mem_jGroup D.hv ((level D.ξ₀ + 1) / 2) y
  have hx : (b * g)⁻¹ * embGL D.v y * (b * g) ∈ D.J :=
    D.J.mul_mem (D.J.mul_mem (D.J.inv_mem hbg) hy) hbg
  have hc : g * ((b * g)⁻¹ * embGL D.v y * (b * g)) * g⁻¹ = embGL D'.v (unitsMap σ y) := by
    rw [hv, ← hb]
    group
  have hx' : g * ((⟨_, hx⟩ : D.J) : GL (Fin 2) K) * g⁻¹ ∈ D'.J := by
    change g * ((b * g)⁻¹ * embGL D.v y * (b * g)) * g⁻¹ ∈ D'.J
    rw [hc]
    exact embGL_mem_jGroup D'.hv _ _
  have e := hg ⟨_, hx⟩ hx'
  have e1 : (⟨_, hx⟩ : D.J) = (⟨b * g, hbg⟩ : D.J)⁻¹ * ⟨_, hy⟩ * ⟨b * g, hbg⟩ := rfl
  have e2 : D.Λ ⟨_, hx⟩ = D.Λ ⟨_, hy⟩ := by
    rw [e1, map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]
  rw [e2, D.Λ_embGL] at e
  rw [MonoidHom.comp_apply, ← e, ← D'.Λ_embGL]
  exact congrArg D'.Λ (Subtype.ext hc)

end TameDatum

end Datum

section Statements

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- For $g$ in the normalizer and $X \in \mathfrak{P}^k_{\mathfrak{A}}$, also $g^{-1} X g \in \mathfrak{P}^k_{\mathfrak{A}}$. -/
theorem inv_conj_mem_radPow_of_mem_normalizer {A : ChainOrder} {g : GL (Fin 2) K}
    (hg : g ∈ normalizer K A) {k : ℤ} {X : Matrix (Fin 2) (Fin 2) K} (hX : X ∈ radPow K A k) :
    ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * X * (g : Matrix (Fin 2) (Fin 2) K) ∈
      radPow K A k := by
  have := conj_mem_radPow_of_mem_normalizer ((normalizer K A).inv_mem hg) hX
  rwa [inv_inv] at this

/-- **`Langlands.LocalGL2.TypeNormalizerSameBasisIso` holds** (Bushnell and Henniart, 15.7 and 20.2). The congruence gives $\beta = u \alpha' - c \in L$ with $g^{-1} \beta g - \alpha \in \mathfrak{P}^{1-m}_{\mathfrak{A}}$. If $\beta - \alpha \in \mathfrak{p}^{1-m}_L$, then $g \in J_\alpha$ and $\xi = \xi'$. If $\beta - \sigma(\alpha) \in \mathfrak{p}^{1-m}_L$, then with the change of basis $b$ from $v$ to $\sigma^{-1}(v)$ the element $b g$ lies in $J_\alpha$, and $\xi = \xi' \circ \sigma$. -/
theorem typeNormalizerSameBasisIso_holds : TypeNormalizerSameBasisIso K := by
  intro L _ _ ht ξ ξ' D D' g hA hv hn hgN hg
  obtain ⟨u, hu0, huo, c, hmem⟩ := D.exists_smul_conj_sub_mem D' hA hn hgN hg
  have hm1 : 1 ≤ (level D.ξ₀ + 1) / 2 := by
    have := D.one_le_level
    omega
  have hnm := D.level_eq_two_mul_sub_one
  set m := (level D.ξ₀ + 1) / 2 with hm
  set β : L := algebraMap K L u * D'.α - algebraMap K L c with hβ
  have hgi : ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * (g : Matrix (Fin 2) (Fin 2) K) =
      1 := Units.inv_mul g
  have hZ : ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * Algebra.leftMulMatrix D.v β *
      (g : Matrix (Fin 2) (Fin 2) K) - Algebra.leftMulMatrix D.v D.α ∈ radPow K D.A (1 - m) := by
    rw [hv] at hmem
    rw [hβ, leftMulMatrix_smul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hgi, sub_right_comm]
    exact hmem
  have hmn : m ≤ level D.ξ₀ + 1 := by omega
  have hjr : ((m : ℕ) : ℤ) - (level D.ξ₀ : ℤ) = 1 - m := by omega
  rcases sub_mem_or_sub_galConj_mem ht D.hv D.minElt hmn hZ with h | h
  · refine ⟨AlgEquiv.refl, ?_⟩
    have hgJ : g ∈ D.J := by
      refine (D.hv.mem_jGroup_iff_conj_sub_mem D.minElt hm1 g).2 ⟨hgN, ?_⟩
      rw [hjr]
      have h1 : Algebra.leftMulMatrix D.v (D.α - β) ∈ radPow K D.A (1 - m) := by
        rw [D.hv.leftMulMatrix_mem_radPow_iff]
        have := neg_mem_ordBall h
        rwa [neg_sub] at this
      have h3 := add_mem (inv_conj_mem_radPow_of_mem_normalizer hgN h1) hZ
      rw [map_sub, Matrix.mul_sub, Matrix.sub_mul] at h3
      convert h3 using 1
      abel
    rw [D.eq_of_intertwinesWith_of_mem_J D' hv hg hgJ]
    ext y
    rfl
  · set σ := galConj K L with hσ
    set w := D.v.map σ.symm.toLinearEquiv with hw
    have hwA : IsAdapted D.A w := D.hv.basis_map σ
    set b := basisChangeGL D.v w with hbdef
    have hb : b ∈ normalizer K D.A := basisChangeGL_mem_normalizer D.hv hwA
    have hbe : ∀ y : Lˣ, b⁻¹ * embGL D.v y * b = embGL D.v (unitsMap σ y) := fun y => by
      rw [← embGL_basisChange, hw, embGL_basis_map]
    have hbM : ∀ x : L, ((b⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
        Algebra.leftMulMatrix D.v x * (b : Matrix (Fin 2) (Fin 2) K) =
          Algebra.leftMulMatrix D.v (σ x) := fun x => by
      rw [hbdef, val_basisChangeGL_inv, val_basisChangeGL, ← leftMulMatrix_basisChange, hw,
        leftMulMatrix_basis_map]
    refine ⟨σ, D.eq_comp_of_intertwinesWith_of_mul_mem_J D' hv σ hbe hg ?_⟩
    refine (D.hv.mem_jGroup_iff_conj_sub_mem D.minElt hm1 _).2
      ⟨(normalizer K D.A).mul_mem hb hgN, ?_⟩
    rw [hjr]
    have h1 : Algebra.leftMulMatrix D.v (σ D.α - β) ∈ radPow K D.A (1 - m) := by
      rw [D.hv.leftMulMatrix_mem_radPow_iff]
      have := neg_mem_ordBall h
      rwa [neg_sub] at this
    have h3 := add_mem (inv_conj_mem_radPow_of_mem_normalizer hgN h1) hZ
    rw [map_sub, Matrix.mul_sub, Matrix.sub_mul, ← hbM] at h3
    convert h3 using 1
    rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [Matrix.mul_assoc]
    abel

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- **A non-rational common element makes two quadratic fields equal.** Let $L$ and $L'$ be quadratic extensions of $K$ inside $\bar K$. If an element $x \notin K$ lies in $L$ and in $L'$, then $L = L'$, because $K(x)$ has degree $2$ and lies in both. -/
theorem eq_of_mem_of_mem_of_not_mem_range {L L' : IntermediateField K (AlgebraicClosure K)}
    [Algebra.IsQuadraticExtension K L] [Algebra.IsQuadraticExtension K L']
    {x : AlgebraicClosure K} (hx : x ∈ L) (hx' : x ∈ L')
    (hK : x ∉ Set.range (algebraMap K (AlgebraicClosure K))) : L = L' := by
  have hi : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have h1 : 2 ≤ Module.finrank K (IntermediateField.adjoin K {x}) := by
    rw [IntermediateField.adjoin.finrank hi]
    have h0 := minpoly.natDegree_pos hi
    have h1 : (minpoly K x).natDegree ≠ 1 := fun h => hK (minpoly.natDegree_eq_one_iff.1 h)
    omega
  have hle : ∀ (M : IntermediateField K (AlgebraicClosure K)) [Algebra.IsQuadraticExtension K M],
      x ∈ M → IntermediateField.adjoin K {x} = M := by
    intro M _ hM
    apply IntermediateField.eq_of_le_of_finrank_le
    · exact IntermediateField.adjoin_simple_le_iff.2 hM
    · rw [Algebra.IsQuadraticExtension.finrank_eq_two]
      exact h1
  exact (hle L hx).symm.trans (hle L' hx')

/-- **`Langlands.LocalGL2.TypeNormalizerRamifiedField` holds** (Bushnell and Henniart, 15.7 and 20.2). The congruence gives a unit $u$ and $c \in K$ with $u g^{-1} \alpha' g - c = \alpha + Z$ and $Z \in \mathfrak{P}^{1-m}_{\mathfrak{J}}$. The discriminant $d$ of $\alpha + Z$ is $u^2$ times the discriminant of $\alpha'$, and $d / \delta \in U^1_K$ for the discriminant $\delta$ of $\alpha$, because $\mathrm{ord}_K(\delta) \le -n$. The Iwahori order makes $L/K$ totally ramified, so $p \ne 2$ because $L/K$ is tamely ramified. Thus the unit $d / \delta$ is a square $b^2$. Thus $u (\alpha' - \sigma(\alpha')) = \pm b (\alpha - \sigma(\alpha))$ in $\bar K$, and the element $\alpha' - \sigma(\alpha') \notin K$ lies in $L$ and in $L'$. -/
theorem typeNormalizerRamifiedField_holds : TypeNormalizerRamifiedField K := by
  intro P Q ht ht' D D' g hI hA hn hgN hg
  have h2 : (2 : 𝓀[K]) ≠ 0 := by
    have hv := D.hv
    rw [hI] at hv
    exact ht.two_ne_zero_of_isTotallyRamifiedExt hv.isTotallyRamifiedExt_of_iwahori
  obtain ⟨u, hu0, -, c, hmem⟩ := D.exists_smul_conj_sub_mem D' hA hn hgN hg
  have hnm := D.level_eq_two_mul_sub_one
  have hl1 := D.one_le_level
  set m := (level D.ξ₀ + 1) / 2 with hm
  set n := level D.ξ₀ with hndef
  set C := ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * Algebra.leftMulMatrix D'.v D'.α *
    (g : Matrix (Fin 2) (Fin 2) K) with hC
  set X := Algebra.leftMulMatrix D.v D.α with hX
  set Z := u • C - c • (1 : Matrix (Fin 2) (Fin 2) K) - X with hZ
  have hXZ : X + Z = u • C - c • (1 : Matrix (Fin 2) (Fin 2) K) := by
    rw [hZ]
    abel
  have hZm : Z ∈ radPow K D.A (1 - m) := by
    rw [hZ, sub_right_comm]
    exact hmem
  obtain ⟨hd0, hdo⟩ := disc_ne_zero_and_ord_le ht D.hv D.minElt
  rw [hI] at hdo
  have hdo' : ord K (X.trace ^ 2 - 4 * X.det) ≤ -(n : ℤ) := by
    have he : ChainOrder.iwahori.e = 2 := rfl
    rw [he] at hdo
    rw [hX]
    omega
  have hdiff := disc_add_sub_disc_mem (show (-(n : ℤ)) ≤ 1 - m by omega) D.hα hZm
  have hbd : (1 : ℤ) - n ≤ D.A.bd (-(n : ℤ) + (1 - m)) 0 0 := by
    rw [hI]
    simp only [ChainOrder.bd, ChainOrder.e, ChainOrder.wt, Matrix.cons_val_zero]
    omega
  have hdiff' := ordBall_anti hbd hdiff
  set δ := X.trace ^ 2 - 4 * X.det with hδ
  set d := (X + Z).trace ^ 2 - 4 * (X + Z).det with hd
  have hw : d / δ - 1 ∈ ordBall K 1 := by
    have e : d / δ - 1 = δ⁻¹ * (d - δ) := by
      field_simp
    rw [e]
    have hi : δ⁻¹ ∈ ordBall K n := mem_ordBall_of_le (inv_ne_zero hd0) (by rw [ord_inv hd0]; omega)
    exact mem_ordBall_congr (by ring) (mul_mem_ordBall_add hi hdiff')
  obtain ⟨ht0, -⟩ := sub_one_mem_ordBall_one hw
  have hw1 : d / δ - 1 ∈ ordBall K ((1 : ℕ) : ℤ) := by exact_mod_cast hw
  obtain ⟨b, -, hb⟩ := exists_sq_eq_of_mem_unitFilt h2 le_rfl
    (mem_unitFilt_of_eq_one_add le_rfl hw1 (u := Units.mk0 _ ht0) (by rw [Units.val_mk0]; ring))
  have hb' : (b : K) ^ 2 = d / δ := by
    rw [← Units.val_pow_eq_pow_val, hb, Units.val_mk0]
  have hdb : d = δ * (b : K) ^ 2 := by
    rw [hb']
    field_simp
  have hdu : d = u ^ 2 * ((Algebra.leftMulMatrix D'.v D'.α).trace ^ 2 -
      4 * (Algebra.leftMulMatrix D'.v D'.α).det) := by
    rw [hd, hXZ, disc_smul_sub_smul_one, hC, disc_conj]
  set xP : AlgebraicClosure K := ((D.α - galConj K P.L D.α : P.L) : AlgebraicClosure K) with hxP
  set xQ : AlgebraicClosure K := ((D'.α - galConj K Q.L D'.α : Q.L) : AlgebraicClosure K)
    with hxQ
  have hP : algebraMap K (AlgebraicClosure K) δ = xP ^ 2 := by
    rw [hδ, hX, IsScalarTower.algebraMap_apply K P.L (AlgebraicClosure K),
      algebraMap_disc_leftMulMatrix, map_pow]
    rfl
  have hQ : algebraMap K (AlgebraicClosure K) ((Algebra.leftMulMatrix D'.v D'.α).trace ^ 2 -
      4 * (Algebra.leftMulMatrix D'.v D'.α).det) = xQ ^ 2 := by
    rw [IsScalarTower.algebraMap_apply K Q.L (AlgebraicClosure K),
      algebraMap_disc_leftMulMatrix, map_pow]
    rfl
  have hsq : (algebraMap K (AlgebraicClosure K) u * xQ) ^ 2 =
      (algebraMap K (AlgebraicClosure K) (b : K) * xP) ^ 2 := by
    have e := congrArg (algebraMap K (AlgebraicClosure K)) (hdu.symm.trans hdb)
    simp only [map_mul, map_pow] at e
    rw [hP, hQ] at e
    linear_combination e
  have hu' : algebraMap K (AlgebraicClosure K) u ≠ 0 := (map_ne_zero _).2 hu0
  have hxPm : xP ∈ P.L := (D.α - galConj K P.L D.α).2
  have hι : ∀ k : K, algebraMap K (AlgebraicClosure K) k ∈ P.L := fun k => P.L.algebraMap_mem k
  have hmemP : xQ ∈ P.L := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · have e : xQ = algebraMap K (AlgebraicClosure K) u⁻¹ *
          (algebraMap K (AlgebraicClosure K) (b : K) * xP) := by
        rw [← h, map_inv₀, inv_mul_cancel_left₀ hu']
      rw [e]
      exact P.L.mul_mem (hι _) (P.L.mul_mem (hι _) hxPm)
    · have e : xQ = algebraMap K (AlgebraicClosure K) u⁻¹ *
          -(algebraMap K (AlgebraicClosure K) (b : K) * xP) := by
        rw [← h, map_inv₀, inv_mul_cancel_left₀ hu']
      rw [e]
      exact P.L.mul_mem (hι _) (P.L.neg_mem (P.L.mul_mem (hι _) hxPm))
  have hK : xQ ∉ Set.range (algebraMap K (AlgebraicClosure K)) := by
    rintro ⟨k, hk⟩
    set δQ : Q.L := D'.α - galConj K Q.L D'.α with hδQ
    have h1 : δQ = algebraMap K Q.L k :=
      Subtype.ext (hk.symm.trans (IsScalarTower.algebraMap_apply K Q.L (AlgebraicClosure K) k))
    have h2' : galConj K Q.L δQ = -δQ := by
      rw [hδQ, map_sub, galConj_galConj]
      ring
    rw [h1, AlgEquiv.commutes] at h2'
    have h20 : (2 : Q.L) ≠ 0 := by
      have := (map_ne_zero (algebraMap K Q.L)).2 (two_ne_zero_of_residue h2)
      rwa [map_ofNat] at this
    have h3 : algebraMap K Q.L k = 0 := by
      have e : (2 : Q.L) * algebraMap K Q.L k = 0 := by
        linear_combination h2'
      exact (mul_eq_zero.1 e).resolve_left h20
    rw [← h1] at h3
    apply D'.minElt.sub_galConj_not_mem ht'
    rw [← hδQ, h3]
    exact zero_mem_ordBall _
  have hxQm : xQ ∈ Q.L := (D'.α - galConj K Q.L D'.α).2
  exact ⟨IntermediateField.equivOfEq (eq_of_mem_of_mem_of_not_mem_range hmemP hxQm hK)⟩

/-- **`Langlands.LocalGL2.TypeIntertwiningNormalizerIso` holds** (Bushnell and Henniart, 15.7 and 20.2). This follows from `Langlands.LocalGL2.typeNormalizerRamifiedField_holds` and `Langlands.LocalGL2.typeNormalizerSameBasisIso_holds` by the reduction in `Langlands.Local.TypeNormalizerIso`. -/
theorem typeIntertwiningNormalizerIso_holds : TypeIntertwiningNormalizerIso K :=
  typeIntertwiningNormalizerIso_of_ramifiedField_of_sameBasisIso
    typeNormalizerRamifiedField_holds typeNormalizerSameBasisIso_holds

/-- **`Langlands.LocalGL2.TypeIntertwiningIso` holds** (Bushnell and Henniart, 15.7 and 20.2). It is equivalent to `Langlands.LocalGL2.TypeIntertwiningNormalizerIso`. -/
theorem typeIntertwiningIso_holds : TypeIntertwiningIso K :=
  (typeIntertwiningIso_iff_typeIntertwiningNormalizerIso K).2 typeIntertwiningNormalizerIso_holds

/-- **`Langlands.LocalGL2.TypeRepInjective` holds** (Bushnell and Henniart, 15.6, 15.7 and 20.2). Isomorphic type representations come from $K$-isomorphic pairs. -/
theorem typeRepInjective_holds : TypeRepInjective K :=
  typeRepInjective_of_ramifiedField_of_sameBasisIso typeNormalizerRamifiedField_holds
    typeNormalizerSameBasisIso_holds

end Statements

end Langlands.LocalGL2
