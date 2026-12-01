/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.ProjectiveLift
import Langlands.Local.StoneVonNeumann

/-!
# The Weil representation over a finite field

This file proves `Langlands.HeisenbergWeilFinite`, step 2 of Target T (spec 04.12). Parts 1 and 3, the theorem of Stone and von Neumann, are in `Langlands.Local.StoneVonNeumann`. Part 2 is the Weil representation: the action of `Sp B` on `Heis B` lifts to a representation $\omega$ of `Sp B` on the Schrödinger model $\rho$ with $\omega(g) \rho(h) = \rho(g h) \omega(g)$.

## Main definitions

* `Langlands.HeisenbergWeil.spAut`: the action of `Sp B` on `Heis B` by group automorphisms.
* `Langlands.HeisenbergWeil.parabolic`: the stabilizer of a subspace $L$ in `Sp B`, the Siegel parabolic subgroup when $L$ is Lagrangian.
* `Langlands.HeisenbergWeil.parRep`: the representation $f \mapsto f \circ g^{-1}$ of `parabolic L` on the Schrödinger model induced from $L \times F$.
* `Langlands.HeisenbergWeil.transvection`: the transvection $x \mapsto x + B(x, l) l$.
* `Langlands.HeisenbergWeil.unipotent`: the elements of `Sp B` that fix $L$ pointwise and act trivially on $W / L$.

## Main results

* `Langlands.HeisenbergWeil.exists_intw`: for each $g$ in `Sp B` there is an invertible $T$ with $T \rho(h) = \rho(g h) T$.
* `Langlands.HeisenbergWeil.index_parabolic_modEq`: the index of `parabolic L` is $1$ modulo the characteristic $p$ of $F$.
* `Langlands.HeisenbergWeil.coprime_index`: the index of `parabolic L` is prime to the dimension of $\rho$.
* `Langlands.heisenbergWeilFinite`: the statement `Langlands.HeisenbergWeilFinite` holds.

## Proof notes

* The intertwiner for $g$ comes from the uniqueness argument of Stone and von Neumann: $\rho \circ g$ has a nonzero map to $\rho$, and it is onto because $\rho$ is irreducible.
* The intertwiners form a projective representation. The parabolic subgroup $P$ of a Lagrangian $L$ acts linearly on the model induced from $L \times F$, by $f \mapsto f \circ g^{-1}$. So the projective representation lifts on $P$. By `Langlands.ProjectiveLift.exists_rep` it lifts on `Sp B` once $[\mathrm{Sp} : P]$ is prime to $\dim \rho$.
* The dimension $d$ of $\rho$ satisfies $d^2 = |W|$, a power of $p$. The unipotent radical $U$ of $P$ is a $p$-group, since $u^n x = x + n (u x - x)$. Its fixed points on $\mathrm{Sp} / P$ are the base point only: if $g^{-1} t g \in P$ for each transvection $t$ along $L$, then $g^{-1}$ maps $L$ into $L$, so $g \in P$. Hence $[\mathrm{Sp} : P] \equiv 1 \pmod p$. This avoids the Gauss sums of the usual construction.

## Still open

* The uniqueness of $\omega$ up to a character of `Sp B` is not proved.
* The explicit formulas of the Schrödinger model for $\omega$ and its character are not in the file.
* Over a $p$-adic field the Weil representation lives on a double cover. That case, and the Fourier model of Fintzen and Kaletha, are not in the library.

## References

* P. Gérardin, Weil representations associated to finite fields, J. Algebra 46 (1977).
* R. Howe, On the character of Weil's representation, Trans. Amer. Math. Soc. 177 (1973).
* J. Fintzen, T. Kaletha, Supercuspidal representations and types via double covers and the Fourier-Weil representation, arXiv:2611.31396 (2026).
-/

namespace Langlands.HeisenbergWeil

open Heisenberg ProjectiveLift

universe u v

variable {F : Type u} {W : Type v} [Field F] [AddCommGroup W] [Module F W]
  {B : LinearMap.BilinForm F W}

/-- The formula for `spAct`. -/
@[simp] theorem spAct_w (g : Sp B) (x : Heis B) : (spAct g x).w = (g : W ≃ₗ[F] W) x.w := rfl

/-- The formula for `spAct`. -/
@[simp] theorem spAct_z (g : Sp B) (x : Heis B) : (spAct g x).z = x.z := rfl

/-- `spAct` is multiplicative in the group element. -/
theorem spAct_mul (g g' : Sp B) (x : Heis B) : spAct (g * g') x = spAct g (spAct g' x) := rfl

/-- `spAct` of the inverse undoes `spAct`. -/
theorem spAct_inv_apply (g : Sp B) (x : Heis B) : spAct g⁻¹ (spAct g x) = x := by
  ext <;> simp

/-- `spAct` undoes `spAct` of the inverse. -/
theorem spAct_apply_inv (g : Sp B) (x : Heis B) : spAct g (spAct g⁻¹ x) = x := by
  simpa using spAct_inv_apply g⁻¹ x

variable (B) in
/-- The action of `Sp B` on `Heis B` by group automorphisms. -/
def spAut : Sp B →* MulAut (Heis B) where
  toFun g :=
    { toFun := spAct g
      invFun := spAct g⁻¹
      left_inv := spAct_inv_apply g
      right_inv := spAct_apply_inv g
      map_mul' := map_mul (spAct g) }
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The formula for `spAut`. -/
@[simp] theorem spAut_apply (g : Sp B) (x : Heis B) : spAut B g x = spAct g x := rfl

section Parabolic

variable {L : Submodule F W}

variable (L) in
/-- The stabilizer of $L$ in `Sp B`: the Siegel parabolic subgroup when $L$ is Lagrangian. -/
def parabolic : Subgroup (Sp B) where
  carrier := {g | ∀ x, (g : W ≃ₗ[F] W) x ∈ L ↔ x ∈ L}
  one_mem' _ := Iff.rfl
  mul_mem' {g h} hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by
    rw [← hg]
    change (g : W ≃ₗ[F] W) ((g : W ≃ₗ[F] W).symm x) ∈ L ↔ _
    rw [LinearEquiv.apply_symm_apply]

/-- Membership in `parabolic`. -/
theorem mem_parabolic {g : Sp B} : g ∈ parabolic L ↔ ∀ x, (g : W ≃ₗ[F] W) x ∈ L ↔ x ∈ L :=
  Iff.rfl

variable (hL : IsLagrangian B L) (ψ : AddChar F ℂ)

/-- An element $g$ of `parabolic L` acts on the Schrödinger model by $f \mapsto f \circ g^{-1}$. -/
def parMap (g : parabolic (B := B) L) :
    Heisenberg.indSpace (lagChar hL ψ) →ₗ[ℂ] Heisenberg.indSpace (lagChar hL ψ) where
  toFun f := ⟨fun x => (f : Heis B → ℂ) (spAct (g : Sp B)⁻¹ x), fun c x => by
    change (f : Heis B → ℂ) (spAct (g : Sp B)⁻¹ (c * x)) = _
    rw [map_mul]
    exact f.2 ⟨spAct (g : Sp B)⁻¹ c, ((inv_mem g.2) _).2 c.2⟩ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The formula for `parMap`. -/
@[simp] theorem parMap_apply (g : parabolic (B := B) L) (f : Heisenberg.indSpace (lagChar hL ψ)) (x : Heis B) :
    ((parMap hL ψ g f : Heisenberg.indSpace (lagChar hL ψ)) : Heis B → ℂ) x =
      (f : Heis B → ℂ) (spAct (g : Sp B)⁻¹ x) := rfl

/-- The representation of `parabolic L` on the Schrödinger model by $f \mapsto f \circ g^{-1}$. -/
def parRep : parabolic (B := B) L →* Module.End ℂ (Heisenberg.indSpace (lagChar hL ψ)) where
  toFun := parMap hL ψ
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun x => by
    change (f : Heis B → ℂ) (spAct (1 : Sp B)⁻¹ x) = (f : Heis B → ℂ) x
    rw [inv_one]
    rfl)
  map_mul' g g' := LinearMap.ext fun f => Subtype.ext (funext fun x => by
    change (f : Heis B → ℂ) (spAct ((g : Sp B) * (g' : Sp B))⁻¹ x) =
      (f : Heis B → ℂ) (spAct (g' : Sp B)⁻¹ (spAct (g : Sp B)⁻¹ x))
    rw [mul_inv_rev]
    rfl)

/-- The operators of `parRep` intertwine the Schrödinger model with its conjugate. -/
theorem parRep_comm (g : parabolic (B := B) L) (h : Heis B) :
    parRep hL ψ g * svnRep hL ψ h = svnRep hL ψ (spAut B g h) * parRep hL ψ g :=
  LinearMap.ext fun f => Subtype.ext (funext fun x => by
    change (f : Heis B → ℂ) (spAct (g : Sp B)⁻¹ x * h) =
      (f : Heis B → ℂ) (spAct (g : Sp B)⁻¹ (x * spAct (g : Sp B) h))
    rw [map_mul, spAct_inv_apply])

end Parabolic

section Intertwiner

variable [Finite F] [Finite W] {L : Submodule F W} {hL : IsLagrangian B L} {ψ : AddChar F ℂ}
variable (h2 : (2 : F) ≠ 0) (hB : B.IsAlt) (hnd : B.Nondegenerate) (hψ : ψ ≠ 1)
include h2 hB hnd hψ

/-- **Conjugate models.** For each $g$ in `Sp B` there is an invertible operator $T$ on the Schrödinger model with $T \rho(h) = \rho(g h) T$. -/
theorem exists_intw (g : Sp B) :
    ∃ T : (Module.End ℂ (Heisenberg.indSpace (lagChar hL ψ)))ˣ, Intw (svnRep hL ψ) (spAut B) g T := by
  have hd := isHeisenbergDatum h2 hB hnd hL hψ
  have hρ := isHeisenbergRep_svnRep h2 hB hnd hψ (hL := hL)
  have := hd.isIrreducible_indRep
  have := nontrivial_of_isIrreducible hρ.1
  have := hd.finiteDimensional_indSpace
  obtain ⟨S, hS⟩ := hd.exists_intertwiningMap_ne_zero ((svnRep hL ψ).comp (spAct g)) fun b hb => by
    have hb' : spAct g b = center b.z := by
      ext
      · change (g : W ≃ₗ[F] W) b.w = 0
        rw [show b.w = 0 from hb, map_zero]
      · rfl
    change svnRep hL ψ (spAct g b) = _
    rw [hb', hρ.2 b.z]
    rfl
  have hsurj : Function.Surjective S :=
    (Representation.IsIrreducible.surjective_or_eq_zero S).resolve_right fun h0 => hS (by
      rw [h0]
      rfl)
  have hinj : Function.Injective S.toLinearMap :=
    LinearMap.injective_iff_surjective.2 hsurj
  let e := LinearEquiv.ofBijective S.toLinearMap ⟨hinj, hsurj⟩
  refine ⟨⟨e.symm.toLinearMap, e.toLinearMap, LinearMap.ext fun v => e.symm_apply_apply v,
    LinearMap.ext fun v => e.apply_symm_apply v⟩, fun h => LinearMap.ext fun v => ?_⟩
  apply e.injective
  change e (e.symm (svnRep hL ψ h v)) = e (svnRep hL ψ (spAct g h) (e.symm v))
  rw [e.apply_symm_apply]
  change _ = S ((svnRep hL ψ).comp (spAct g) h (e.symm v))
  rw [S.isIntertwining]
  change _ = svnRep hL ψ h (e (e.symm v))
  rw [e.apply_symm_apply]

end Intertwiner

section Index

variable {L : Submodule F W}

variable (B) in
/-- The transvection $x \mapsto x + B(x, l) l$ of an alternating form $B$. -/
def transvection (hB : B.IsAlt) (l : W) : W ≃ₗ[F] W where
  toFun x := x + B x l • l
  invFun x := x - B x l • l
  map_add' x y := by
    simp only [map_add, LinearMap.add_apply, add_smul]
    abel
  map_smul' c x := by simp [smul_add, mul_smul]
  left_inv x := by simp [hB l]
  right_inv x := by simp [hB l]

/-- The formula for `transvection`. -/
theorem transvection_apply (hB : B.IsAlt) (l x : W) : transvection B hB l x = x + B x l • l := rfl

/-- A transvection preserves $B$. -/
theorem transvection_mem_sp (hB : B.IsAlt) (l : W) : transvection B hB l ∈ Sp B := fun x y => by
  simp only [transvection_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hB l]
  rw [← LinearMap.IsAlt.neg hB y l]
  ring

variable (L) in
/-- The unipotent radical of `parabolic L`: the elements of `Sp B` that fix $L$ pointwise and act trivially on $W / L$. -/
def unipotent : Subgroup (Sp B) where
  carrier := {g | (∀ x, (g : W ≃ₗ[F] W) x - x ∈ L) ∧ ∀ l ∈ L, (g : W ≃ₗ[F] W) l = l}
  one_mem' := ⟨fun x => by simp, fun _ _ => rfl⟩
  mul_mem' {g h} hg hh := ⟨fun x => by
      have := L.add_mem (hg.1 ((h : W ≃ₗ[F] W) x)) (hh.1 x)
      rwa [sub_add_sub_cancel] at this,
    fun l hl => by
      change (g : W ≃ₗ[F] W) ((h : W ≃ₗ[F] W) l) = l
      rw [hh.2 l hl, hg.2 l hl]⟩
  inv_mem' {g} hg := ⟨fun x => by
      have := L.neg_mem (hg.1 (((g⁻¹ : Sp B) : W ≃ₗ[F] W) x))
      rwa [show (g : W ≃ₗ[F] W) (((g⁻¹ : Sp B) : W ≃ₗ[F] W) x) = x from
        (g : W ≃ₗ[F] W).apply_symm_apply x, neg_sub] at this,
    fun l hl => by
      conv_lhs => rw [← hg.2 l hl]
      exact (g : W ≃ₗ[F] W).symm_apply_apply l⟩

/-- The unipotent radical lies in the parabolic subgroup. -/
theorem unipotent_le_parabolic : unipotent (B := B) L ≤ parabolic L := fun g hg x => by
  constructor
  · intro h
    have := L.sub_mem h (hg.1 x)
    rwa [sub_sub_cancel] at this
  · intro h
    have := L.add_mem (hg.1 x) h
    rwa [sub_add_cancel] at this

/-- A transvection along a vector of an isotropic $L$ lies in the unipotent radical. -/
theorem transvection_mem_unipotent (hB : B.IsAlt) (hL : IsLagrangian B L) {l : W} (hl : l ∈ L) :
    (⟨transvection B hB l, transvection_mem_sp hB l⟩ : Sp B) ∈ unipotent L :=
  ⟨fun x => by
      change x + B x l • l - x ∈ L
      rw [add_sub_cancel_left]
      exact L.smul_mem _ hl,
    fun l' hl' => by
      change l' + B l' l • l = l'
      rw [hL.apply_eq_zero hl' hl, zero_smul, add_zero]⟩

/-- The powers of an element $u$ of the unipotent radical: $u^n x = x + n (u x - x)$. -/
theorem unipotent_pow_apply {u : Sp B} (hu : u ∈ unipotent L) (n : ℕ) (x : W) :
    ((u ^ n : Sp B) : W ≃ₗ[F] W) x = x + n • ((u : W ≃ₗ[F] W) x - x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change (u : W ≃ₗ[F] W) (((u ^ n : Sp B) : W ≃ₗ[F] W) x) = _
    rw [ih, map_add, map_nsmul, hu.2 _ (hu.1 x), succ_nsmul]
    abel

/-- The unipotent radical is a $p$-group, for $p$ the characteristic of $F$. -/
theorem isPGroup_unipotent : IsPGroup (ringChar F) (unipotent (B := B) L) := fun u =>
  ⟨1, Subtype.ext (Subtype.ext (LinearEquiv.ext fun x => by
    rw [pow_one]
    change (((u : Sp B) ^ ringChar F : Sp B) : W ≃ₗ[F] W) x = x
    rw [unipotent_pow_apply u.2, ← Nat.cast_smul_eq_nsmul F, ringChar.Nat.cast_ringChar,
      zero_smul, add_zero]))⟩

/-- **The fixed point.** If $g^{-1} t g$ lies in `parabolic L` for each transvection $t$ along $L$, then $g$ lies in `parabolic L`. -/
theorem mem_parabolic_of_conj (hB : B.IsAlt) (hL : IsLagrangian B L) (g : Sp B)
    (hg : ∀ l ∈ L, g⁻¹ * ⟨transvection B hB l, transvection_mem_sp hB l⟩ * g ∈
      parabolic L) :
    g ∈ parabolic L := by
  have hinv : ∀ l ∈ L, ((g⁻¹ : Sp B) : W ≃ₗ[F] W) l ∈ L := by
    intro l hl
    by_cases h : ∃ l' ∈ L, B ((g : W ≃ₗ[F] W) l') l ≠ 0
    · obtain ⟨l', hl', hne⟩ := h
      have := (hg l hl l').2 hl'
      change ((g⁻¹ : Sp B) : W ≃ₗ[F] W) ((g : W ≃ₗ[F] W) l' +
        B ((g : W ≃ₗ[F] W) l') l • l) ∈ L at this
      rw [map_add, map_smul, show ((g⁻¹ : Sp B) : W ≃ₗ[F] W) ((g : W ≃ₗ[F] W) l') = l' from
        (g : W ≃ₗ[F] W).symm_apply_apply l'] at this
      have := L.smul_mem (B ((g : W ≃ₗ[F] W) l') l)⁻¹ (L.sub_mem this hl')
      rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hne, one_smul] at this
    · push Not at h
      refine (hL _).2 fun l' hl' => ?_
      rw [← LinearMap.IsAlt.neg hB l', neg_eq_zero, ← g.2 l',
        show (g : W ≃ₗ[F] W) (((g⁻¹ : Sp B) : W ≃ₗ[F] W) l) = l from
          (g : W ≃ₗ[F] W).apply_symm_apply l]
      exact h l' hl'
  intro x
  constructor
  · intro hx
    have := hinv _ hx
    rwa [show ((g⁻¹ : Sp B) : W ≃ₗ[F] W) ((g : W ≃ₗ[F] W) x) = x from
      (g : W ≃ₗ[F] W).symm_apply_apply x] at this
  · intro hx
    refine (hL _).2 fun l hl => ?_
    rw [← show (g : W ≃ₗ[F] W) (((g⁻¹ : Sp B) : W ≃ₗ[F] W) l) = l from
      (g : W ≃ₗ[F] W).apply_symm_apply l, g.2]
    exact hL.apply_eq_zero hx (hinv l hl)

/-- `Sp B` is finite when $W$ is finite. -/
theorem finite_sp [Finite W] : Finite (Sp B) := by
  have : Finite (W ≃ₗ[F] W) := Finite.of_injective (fun e : W ≃ₗ[F] W => (e : W → W))
    fun _ _ h => LinearEquiv.ext (congrFun h)
  infer_instance

/-- The fixed points of the unipotent radical on `Sp B ⧸ parabolic L`: only the base point. -/
theorem fixedPoints_unipotent (hB : B.IsAlt) (hL : IsLagrangian B L) :
    MulAction.fixedPoints (unipotent (B := B) L) (Sp B ⧸ parabolic L) =
      {((1 : Sp B) : Sp B ⧸ parabolic L)} := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H g =>
  simp only [MulAction.mem_fixedPoints, Set.mem_singleton_iff]
  constructor
  · intro hq
    refine QuotientGroup.eq.2 ?_
    rw [mul_one]
    refine inv_mem (mem_parabolic_of_conj hB hL g fun l hl => ?_)
    have := hq ⟨_, transvection_mem_unipotent hB hL hl⟩
    rw [mul_assoc]
    exact QuotientGroup.eq.1 this.symm
  · rintro hq ⟨u, hu⟩
    rw [hq]
    refine QuotientGroup.eq.2 ?_
    change (u * 1)⁻¹ * 1 ∈ parabolic L
    rw [mul_one, mul_one]
    exact inv_mem (unipotent_le_parabolic hu)

/-- The index of `parabolic L` is $1$ modulo the characteristic of $F$. -/
theorem index_parabolic_modEq [Finite F] [Finite W] (hB : B.IsAlt) (hL : IsLagrangian B L) :
    (parabolic (B := B) L).index ≡ 1 [MOD ringChar F] := by
  have := finite_sp (B := B)
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  have key := (isPGroup_unipotent (B := B) (L := L)).card_modEq_card_fixedPoints
    (Sp B ⧸ parabolic L)
  have h1 : Nat.card ({((1 : Sp B) : Sp B ⧸ parabolic L)} : Set (Sp B ⧸ parabolic L)) = 1 :=
    Nat.card_unique
  rw [fixedPoints_unipotent hB hL, h1] at key
  exact key

/-- The index of `parabolic L` is prime to each $N$ with $N^2 = |W|$. -/
theorem coprime_index [Finite F] [Finite W] (hB : B.IsAlt) (hL : IsLagrangian B L) {N : ℕ}
    (hN : N ^ 2 = Nat.card W) : Nat.Coprime (parabolic (B := B) L).index N := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F _
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have hW : IsPGroup (ringChar F) (Multiplicative W) := fun w => ⟨1, by
    apply Multiplicative.toAdd.injective
    rw [pow_one, toAdd_pow, toAdd_one, ← Nat.cast_smul_eq_nsmul F, ringChar.Nat.cast_ringChar,
      zero_smul]⟩
  obtain ⟨m, hm⟩ := hW.exists_card_eq
  have hidx : Nat.Coprime (parabolic (B := B) L).index (ringChar F) := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    have h1 : (parabolic (B := B) L).index % ringChar F = 1 := by
      rw [index_parabolic_modEq hB hL, Nat.mod_eq_of_lt hp.one_lt]
    rw [Nat.mod_eq_zero_of_dvd hd] at h1
    exact zero_ne_one h1
  refine Nat.Coprime.coprime_dvd_right ?_ (hidx.pow_right m)
  rw [← hm]
  change N ∣ Nat.card W
  rw [← hN]
  exact dvd_pow_self N two_ne_zero

end Index

end Langlands.HeisenbergWeil

namespace Langlands

open HeisenbergWeil ProjectiveLift

universe u

/-- **The Heisenberg-Weil representation over a finite field.** The statement `Langlands.HeisenbergWeilFinite` holds. -/
theorem heisenbergWeilFinite : HeisenbergWeilFinite.{u} := by
  intro F _ _ hF W _ _ _ B hB hnd ψ hψ
  have : Finite W := Module.finite_of_finite F
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  obtain ⟨L, hL⟩ := exists_isLagrangian hB
  have hd := isHeisenbergDatum h2 hB hnd hL hψ
  have := hd.finiteDimensional_indSpace
  have := finite_sp (B := B)
  have hρ := isHeisenbergRep_svnRep h2 hB hnd hψ (hL := hL)
  have hdim := finrank_svnRep_sq h2 hB hnd hψ (hL := hL)
  obtain ⟨ω, hω⟩ := exists_rep (P := parabolic L) hρ.1 (parRep_comm hL ψ)
    (exists_intw h2 hB hnd hψ) (coprime_index hB hL hdim)
  exact ⟨Heisenberg.indSpace (lagChar hL ψ), inferInstance, inferInstance, svnRep hL ψ, ω, hρ,
    hdim, hω, fun V' _ _ ρ' hρ' => exists_equiv_svnRep h2 hB hnd hψ hρ'⟩

end Langlands
