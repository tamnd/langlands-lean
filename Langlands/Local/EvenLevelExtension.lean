/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.EvenLevelDegree
import Langlands.Local.EvenLevelCyclic
import Langlands.Local.CyclicExtension
import Langlands.Local.LevelZeroInflation

/-!
# The simple types of even level

Let $\alpha$ be a minimal element of even level $n = 2m \ge 2$, with type character $\theta$ on $E^\times U^{m+1}_{\mathfrak{A}}$. This file constructs a finite-dimensional irreducible representation $\Lambda$ of $J_\alpha = E^\times U^m_{\mathfrak{A}}$ whose restriction to $J^1$ is irreducible, on which $H^1$ acts through $\theta$ and $F^\times$ through $\xi$ (BH §15.6, §19.3).

The construction starts from the Heisenberg representation $\eta$ of $J^1$ (`Langlands.LocalGL2.exists_isHeisenbergDatum_jOne`). It extends $\eta$ to $F^\times J^1$ by the central character $\xi|_{F^\times}$, and then to $J_\alpha$ across the cyclic quotient $J_\alpha / F^\times J^1$ (`Langlands.LocalGL2.exists_cyclic_generator`, `Langlands.CyclicExt.exists_extend`).

## Main definitions

* `Langlands.LocalGL2.conjJOne`: conjugation by $y \in J_\alpha$, as an automorphism of $J^1$.

## Main results

* `Langlands.Heisenberg.IsHeisenbergDatum.exists_isUnit_conj`: if an automorphism $f$ of $A$ preserves $B$ and $\chi|_B$, then $\eta \circ f \cong \eta$, by an invertible operator.
* `Langlands.LocalGL2.exists_evenType`: the representation $\Lambda$ of $J_\alpha$.

## Proof notes

For $y \in J_\alpha$ the representation $a \mapsto \eta(y^{-1} a y)$ of $J^1$ is again $\theta$-isotypic on $H^1$, because $\theta$ is invariant under $J_\alpha$. The Heisenberg construction gives a nonzero $J^1$-map from it to $\eta$. Its image is a nonzero subrepresentation of the irreducible $\eta$, so it is surjective, hence invertible.

## Still open

* The compact induction of $\Lambda$ to $GL_2(F)$ and its irreducibility.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, §15.6 and §19.3.
-/

namespace Langlands.Heisenberg

namespace IsHeisenbergDatum

variable {A : Type*} [Group A] {B C : Subgroup A} [B.Normal] {χ : C →* ℂˣ}
  (h : IsHeisenbergDatum B C χ)
include h

/-- **Conjugate Heisenberg representations are equivalent.** Let $f$ be an automorphism of $A$ with $f^{-1}(B) \subseteq B$ and $\chi(f^{-1}(b)) = \chi(b)$ for $b \in B$. Then there is an invertible operator $Y$ on $\eta = \mathrm{Ind}_C^A \chi$ with $Y \eta(a) = \eta(f(a)) Y$. -/
theorem exists_isUnit_conj [B.FiniteIndex] (f : A ≃* A) (hfB : ∀ b ∈ B, f.symm b ∈ B)
    (hfχ : ∀ (b : A) (hb : b ∈ B),
      χ ⟨f.symm b, h.le (hfB b hb)⟩ = χ ⟨b, h.le hb⟩) :
    ∃ Y : Module.End ℂ (Heisenberg.indSpace χ), IsUnit Y ∧ ∀ a, Y * indRep χ a = indRep χ (f a) * Y := by
  have := h.finiteDimensional_indSpace
  have hirr := h.isIrreducible_indRep
  have hnt : Nontrivial (Heisenberg.indSpace χ) := by
    by_contra hc
    rw [not_nontrivial_iff_subsingleton] at hc
    exact (bot_ne_top : (⊥ : Subrepresentation (indRep χ)) ≠ ⊤)
      (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  let ρ' : Representation ℂ A (Heisenberg.indSpace χ) := (indRep χ).comp f.symm.toMonoidHom
  have hρ : ∀ (b : A) (hb : b ∈ B), ρ' b = (χ ⟨b, h.le hb⟩ : ℂ) • LinearMap.id := fun b hb => by
    change indRep χ (f.symm b) = _
    rw [h.indRep_of_mem _ (hfB b hb), hfχ b hb]
  obtain ⟨T, hT⟩ := h.exists_intertwiningMap_ne_zero ρ' hρ
  have hTa : ∀ a v, T.toLinearMap (ρ' a v) = indRep χ a (T.toLinearMap v) := fun a v =>
    LinearMap.congr_fun (T.isIntertwining' a) v
  refine ⟨T.toLinearMap, ?_, fun a => LinearMap.ext fun v => ?_⟩
  · rw [LinearMap.isUnit_iff_range_eq_top]
    let S : Subrepresentation (indRep χ) := ⟨LinearMap.range T.toLinearMap, fun a v hv => by
      obtain ⟨w, rfl⟩ := hv
      exact ⟨ρ' a w, hTa a w⟩⟩
    rcases IsSimpleOrder.eq_bot_or_eq_top S with hS | hS
    · exfalso
      apply hT
      rw [← LinearMap.range_eq_bot]
      exact congrArg Subrepresentation.toSubmodule hS
    · exact congrArg Subrepresentation.toSubmodule hS
  · have := hTa (f a) v
    simp only [ρ', MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      MulEquiv.symm_apply_apply] at this
    exact this

end IsHeisenbergDatum

end Langlands.Heisenberg

namespace Langlands.LocalGL2

universe u v

open LocalGL1 ValuativeRel Matrix Heisenberg

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]
variable {A : ChainOrder} {v : Module.Basis (Fin 2) F E}

/-- The group $J_\alpha = E^\times U^m_{\mathfrak{A}}$ normalizes $J^1$. -/
theorem conj_mem_jOne (hv : IsAdapted A v) {m : ℕ} {y a : GL (Fin 2) F}
    (hy : y ∈ jGroup v hv m) (ha : a ∈ jOne hv m) : y * a * y⁻¹ ∈ jOne hv m :=
  ⟨(jGroup v hv m).mul_mem ((jGroup v hv m).mul_mem hy ha.1) ((jGroup v hv m).inv_mem hy),
    conj_mem_unitsFilt_of_mem_normalizer (jGroup_le_normalizer hv m hy) le_rfl ha.2⟩

/-- Conjugation by $y \in J_\alpha$, as an automorphism of $J^1$. -/
def conjJOne (hv : IsAdapted A v) (m : ℕ) (y : jGroup v hv m) : jOne hv m ≃* jOne hv m where
  toFun a := ⟨y * a * (y : GL (Fin 2) F)⁻¹, conj_mem_jOne hv y.2 a.2⟩
  invFun a := ⟨(y : GL (Fin 2) F)⁻¹ * a * (y : GL (Fin 2) F)⁻¹⁻¹,
    conj_mem_jOne hv ((jGroup v hv m).inv_mem y.2) a.2⟩
  left_inv a := Subtype.ext (by simp only; group)
  right_inv a := Subtype.ext (by simp only; group)
  map_mul' a b := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

/-- The value of `Langlands.LocalGL2.conjJOne`. -/
@[simp]
theorem coe_conjJOne (hv : IsAdapted A v) (m : ℕ) (y : jGroup v hv m) (a : jOne hv m) :
    ((conjJOne hv m y a : jOne hv m) : GL (Fin 2) F) = y * a * (y : GL (Fin 2) F)⁻¹ :=
  rfl

variable (hv : IsAdapted A v) (ψ : AddChar F ℂ) (hψ : IsConductor ψ (-1)) {n : ℕ} {α : E}
  (hαA : Algebra.leftMulMatrix v α ∈ radPow F A (-n)) (ξ : Eˣ →* ℂˣ) (hξ : IsCompatible ψ n α ξ)
  [Algebra.IsQuadraticExtension F E]

/-- **The simple types of even level** (BH §15.6, §19.3). Let $\alpha$ be minimal of even level $n = 2m \ge 2$ and $\xi$ compatible with $\alpha$. There is a finite-dimensional irreducible representation $\Lambda$ of $J_\alpha = E^\times U^m_{\mathfrak{A}}$ such that:
* the restriction of $\Lambda$ to $J^1$ is irreducible;
* each $g \in H^1 = E^\times U^{m+1}_{\mathfrak{A}} \cap U^1_{\mathfrak{A}}$ acts by the type character $\theta(g)$;
* each scalar $c \in F^\times$ acts by $\xi(c)$;
* the dimension of $\Lambda$ is a power of the residue characteristic $p$. -/
theorem exists_evenType (hα : IsMinimalElt F n α) (hn : 2 * (n / 2) = n) (hm : 1 ≤ n / 2) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module ℂ W)
      (Λ : Representation ℂ (jGroup v hv (n / 2)) W),
      FiniteDimensional ℂ W ∧ Representation.IsIrreducible Λ ∧
      Representation.IsIrreducible
        (Λ.comp ((jOne hv (n / 2)).subgroupOf (jGroup v hv (n / 2))).subtype) ∧
      (∀ (g : jGroup v hv (n / 2)) (hg : (g : GL (Fin 2) F) ∈ jGroup v hv (n / 2 + 1)),
        (g : GL (Fin 2) F) ∈ unitsFilt F A 1 →
          Λ g = (typeChar hv ψ hψ n α hαA ξ hξ ⟨g, hg⟩ : ℂ) • 1) ∧
      (∀ c : Fˣ, Λ ⟨Langlands.scalarGL F 2 c, scalarGL_mem_jGroup hv _ c⟩ =
        (ξ (Units.map (algebraMap F E).toMonoidHom c) : ℂ) • 1) ∧
      ∃ k : ℕ, Module.finrank ℂ W = ringChar 𝓀[F] ^ k := by
  obtain ⟨C, χ, hBC, h, hχ⟩ := exists_isHeisenbergDatum_jOne hv ψ hψ hαA ξ hξ hα hn hm
  have hBn := normal_hOne hv hα (n / 2)
  have hBf := finiteIndex_hOne hv (n / 2)
  have hfd := h.finiteDimensional_indSpace
  have hηirr := h.isIrreducible_indRep
  set J := jGroup v hv (n / 2)
  set H : Subgroup J := (jOne hv (n / 2)).subgroupOf J
  set η := Heisenberg.indRep χ
  let e : H ≃* jOne hv (n / 2) := Subgroup.subgroupOfEquivOfLe inf_le_left
  have he : ∀ k : H, ((e k : jOne hv (n / 2)) : GL (Fin 2) F) = ((k : J) : GL (Fin 2) F) :=
    fun _ => rfl
  let σ : Representation ℂ H (Heisenberg.indSpace χ) := η.comp e.toMonoidHom
  have hσirr : Representation.IsIrreducible σ := by
    have hc : σ.comp e.symm.toMonoidHom = η := by
      ext a : 1
      simp [σ]
    have : Representation.IsIrreducible (σ.comp e.symm.toMonoidHom) := by
      rw [hc]
      exact hηirr
    exact CyclicExt.isIrreducible_of_restrict σ e.symm.toMonoidHom
  -- the scalars
  let ι : Fˣ →* J := (Langlands.scalarGL F 2).codRestrict J (scalarGL_mem_jGroup hv _)
  have hι : ι.range ≤ Subgroup.center J := by
    rintro _ ⟨c, rfl⟩
    refine Subgroup.mem_center_iff.2 fun g => Subtype.ext ?_
    exact Subgroup.mem_center_iff.1 (range_scalarGL_le_center ⟨c, rfl⟩) g
  let ω : Fˣ →* ℂˣ := ξ.comp (Units.map (algebraMap F E).toMonoidHom)
  have hscal : ∀ (c : Fˣ), Langlands.scalarGL F 2 c ∈ unitsFilt F A 1 →
      Langlands.scalarGL F 2 c ∈ hOne hv (n / 2) := fun c hc => by
    refine ⟨?_, hc⟩
    rw [← embGL_algebraMap (E := E) (v := v)]
    exact embGL_mem_jGroup hv _ _
  have hθB : ∀ (b : jOne hv (n / 2)) (hb : b ∈ (hOne hv (n / 2)).subgroupOf (jOne hv (n / 2))),
      η b = (typeChar hv ψ hψ n α hαA ξ hξ ⟨(b : GL (Fin 2) F), hb.1⟩ : ℂ) • 1 := fun b hb => by
    rw [h.indRep_of_mem b hb, hχ b hb]
    rfl
  have hω : ∀ (z : Fˣ) (hz : ι z ∈ H), σ ⟨ι z, hz⟩ = (ω z : ℂ) • 1 := fun z hz => by
    have hb : e ⟨ι z, hz⟩ ∈ (hOne hv (n / 2)).subgroupOf (jOne hv (n / 2)) := hscal z hz.2
    change η (e ⟨ι z, hz⟩) = _
    rw [hθB _ hb]
    congr 2
    have e1 : (⟨((e ⟨ι z, hz⟩ : jOne hv (n / 2)) : GL (Fin 2) F), hb.1⟩ :
        jGroup v hv (n / 2 + 1)) = ⟨embGL v (Units.map (algebraMap F E).toMonoidHom z),
          embGL_mem_jGroup hv _ _⟩ := Subtype.ext (embGL_algebraMap z).symm
    rw [e1, typeChar_apply_embGL]
    rfl
  let τ := centralExt ι σ ω hι hω
  have hτirr : Representation.IsIrreducible τ := isIrreducible_centralExt hι hω
  -- the group `F^× J^1`
  have hN : ι.range ⊔ H = (fJOne hv (n / 2)).subgroupOf J := by
    refine le_antisymm (sup_le ?_ ?_) fun g hg => ?_
    · rintro _ ⟨c, rfl⟩
      exact scalarGL_mem_fJOne hv _ c
    · exact fun g hg => jOne_le_fJOne hv _ hg
    · obtain ⟨-, c, hc⟩ := hg
      have hk : (ι c)⁻¹ * g ∈ H := ⟨(jGroup v hv _).mul_mem
        ((jGroup v hv _).inv_mem (scalarGL_mem_jGroup hv _ c)) g.2, hc⟩
      have : g = ι c * ((ι c)⁻¹ * g) := by group
      rw [this]
      exact Subgroup.mul_mem_sup ⟨c, rfl⟩ hk
  have hNn : (ι.range ⊔ H).Normal := hN ▸ normal_fJOne hv (n / 2)
  obtain ⟨y, d, hd, hyd, hgen, hord, -⟩ := exists_cyclic_generator hv hm
  rw [← hN] at hyd hgen hord
  -- the intertwining operator for `y`
  have hfB : ∀ b ∈ (hOne hv (n / 2)).subgroupOf (jOne hv (n / 2)),
      (conjJOne hv _ y).symm b ∈ (hOne hv (n / 2)).subgroupOf (jOne hv (n / 2)) := fun b hb => by
    have := conj_mem_hOne hv hm ((jGroup v hv _).inv_mem y.2) hb
    exact this
  obtain ⟨Y, hYu, hY⟩ := h.exists_isUnit_conj (conjJOne hv _ y) hfB fun b hb => by
    rw [hχ _ hb, hχ _ (hfB b hb)]
    exact typeChar_conj hv ψ hψ hαA ξ hξ hn hα.1 ((jGroup v hv _).inv_mem y.2) hb.1 hb.2 _
  have hYτ : ∀ x : (ι.range ⊔ H : Subgroup J), Y * τ x = τ (CyclicExt.conjN y x) * Y := by
    intro x
    obtain ⟨z, k, hk, hx⟩ := exists_mul_of_mem_sup_range ι hι x.2
    have hk' : y * k * y⁻¹ ∈ H := conj_mem_jOne hv y.2 hk
    have hx' : ((CyclicExt.conjN y x : (ι.range ⊔ H : Subgroup J)) : J) =
        ι z * (y * k * y⁻¹) := by
      rw [CyclicExt.coe_conjN, hx]
      have hc : y * ι z = ι z * y := Subgroup.mem_center_iff.1 (hι ⟨z, rfl⟩) y
      rw [← mul_assoc, hc]
      group
    rw [centralExt_apply hι hω x hk hx, centralExt_apply hι hω _ hk' hx', mul_smul_comm,
      smul_mul_assoc]
    congr 1
    change Y * η (e ⟨k, hk⟩) = η (e ⟨y * k * y⁻¹, hk'⟩) * Y
    rw [hY]
    rfl
  obtain ⟨Λ, hΛ, -⟩ := CyclicExt.exists_extend τ y d hd hyd hgen hord Y hYu hYτ
  have hΛH : ∀ (k : J) (hk : k ∈ H), Λ k = η (e ⟨k, hk⟩) := fun k hk => by
    have h1 := hΛ ⟨k, Subgroup.mem_sup_right hk⟩
    have h2 := centralExt_of_mem hι hω (σ := σ) ⟨k, hk⟩
    exact h1.trans h2
  refine ⟨Heisenberg.indSpace χ, inferInstance, inferInstance, Λ, hfd, ?_, ?_, fun g hg hg1 => ?_,
    fun c => ?_, ?_⟩
  · have hc : Λ.comp (ι.range ⊔ H).subtype = τ := by
      ext x : 1
      exact hΛ x
    have : Representation.IsIrreducible (Λ.comp (ι.range ⊔ H).subtype) := by
      rw [hc]
      exact hτirr
    exact CyclicExt.isIrreducible_of_restrict Λ (ι.range ⊔ H).subtype
  · have hc : Λ.comp H.subtype = σ := by
      ext k : 1
      exact hΛH k k.2
    rw [hc]
    exact hσirr
  · have hgH : g ∈ H := ⟨jGroup_anti hv (Nat.le_succ _) hg, hg1⟩
    rw [hΛH g hgH]
    exact hθB _ ⟨hg, hg1⟩
  · have hx : ((⟨ι c, Subgroup.mem_sup_left ⟨c, rfl⟩⟩ : (ι.range ⊔ H : Subgroup J)) : J) =
        ι c * 1 := (mul_one _).symm
    rw [show (⟨Langlands.scalarGL F 2 c, scalarGL_mem_jGroup hv _ c⟩ : J) =
        ((⟨ι c, Subgroup.mem_sup_left ⟨c, rfl⟩⟩ : (ι.range ⊔ H : Subgroup J)) : J) from rfl, hΛ,
      centralExt_apply hι hω _ H.one_mem hx]
    rw [show (⟨1, H.one_mem⟩ : H) = 1 from rfl, map_one]
    rfl
  · obtain ⟨k, hk⟩ := exists_index_hOne_eq_pow hv hα (n / 2)
    have : Fact (ringChar 𝓀[F]).Prime := ⟨CharP.char_is_prime 𝓀[F] (ringChar 𝓀[F])⟩
    rw [h.finrank_indSpace]
    have hdvd : C.index ∣ ringChar 𝓀[F] ^ k := hk ▸ Subgroup.index_dvd_of_le hBC
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Fact.out).1 hdvd
    exact ⟨j, hj⟩

end Langlands.LocalGL2
