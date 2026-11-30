/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.EvenDatumTransport
import Langlands.Local.TypeContragredient
import Langlands.Local.LevelZeroTwist

/-!
# The contragredient of an even datum

Let $p \ne 2$. An even datum for $(L/K, \xi)$ with element $\alpha$ and type $\Lambda_0$ gives an even datum for $(L/K, \xi^{-1})$ with element $-\alpha$ and type the dual $\check\Lambda_0$. Its representation is the contragredient of the representation of the datum (BH §19.3 and §15.7).

## Main definitions

* `Langlands.LocalGL2.EvenDatum.inv`: the inverse datum.

## Main results

* `Langlands.isIrreducible_dual`: the dual of a finite-dimensional irreducible representation is irreducible.
* `Langlands.LocalGL2.typeChar_neg_inv`: the type character for $(-\alpha, \xi^{-1})$ is the inverse of the type character for $(\alpha, \xi)$.
* `Langlands.LocalGL2.EvenDatum.inv_rep_iso`: an irreducible representation isomorphic to the contragredient of the representation of a datum is isomorphic to the representation of the inverse datum.

## Proof notes

For a subrepresentation $U$ of the dual, the vectors killed by $U$ form a subrepresentation of $\Lambda$, and $U$ is its annihilator, since the dimension is finite. For the representation, compact induction commutes with the contragredient, by `Langlands.LocalGL2.cIndRep_twist_iso_of_iso_contragredient`.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, §15.7 and §19.3.
-/

namespace Langlands

section Dual

variable {G : Type*} [Group G] {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **The dual of an irreducible representation.** The dual of a finite-dimensional irreducible representation is irreducible. -/
theorem isIrreducible_dual (Λ : Representation ℂ G W) [FiniteDimensional ℂ W] [Λ.IsIrreducible] :
    Λ.dual.IsIrreducible := by
  have key : ∀ U : Subrepresentation Λ.dual, U.toSubmodule = ⊥ ∨ U.toSubmodule = ⊤ := by
    intro U
    let S : Subrepresentation Λ := ⟨U.toSubmodule.dualCoannihilator, fun g w hw => by
      rw [Submodule.mem_dualCoannihilator] at hw ⊢
      intro f hf
      have := hw _ (U.apply_mem_toSubmodule g⁻¹ hf)
      rwa [Representation.dual_apply, inv_inv, Module.Dual.transpose_apply,
        LinearMap.comp_apply] at this⟩
    have hU : U.toSubmodule = S.toSubmodule.dualAnnihilator :=
      Subspace.dualCoannihilator_dualAnnihilator_eq.symm
    rcases IsSimpleOrder.eq_bot_or_eq_top S with h | h
    · right
      rw [hU, h]
      exact Submodule.dualAnnihilator_bot
    · left
      rw [hU, h]
      exact Submodule.dualAnnihilator_top
  have hbt : (⊥ : Submodule ℂ (Module.Dual ℂ W)) ≠ ⊤ := fun h => by
    have h' := congrArg Submodule.dualCoannihilator h
    rw [Submodule.dualCoannihilator_bot, Submodule.dualCoannihilator_top] at h'
    exact (bot_ne_top : (⊥ : Subrepresentation Λ) ≠ ⊤)
      (Subrepresentation.toSubmodule_injective h'.symm)
  have : Nontrivial (Subrepresentation Λ.dual) :=
    ⟨⊥, ⊤, fun h => hbt (congrArg Subrepresentation.toSubmodule h)⟩
  exact ⟨fun U => (key U).imp (fun h => Subrepresentation.toSubmodule_injective h)
    (fun h => Subrepresentation.toSubmodule_injective h)⟩

end Dual

namespace LocalGL2

open Langlands.WeilGroup Langlands.WeilGroup.FiniteExt ValuativeRel Matrix LocalGL1 ChainOrder
  SmoothRep

universe u v

section General

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
variable {A : ChainOrder} {v : Module.Basis (Fin 2) F E} (hv : IsAdapted A v)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Valuation.HasExtension (valuation F) (valuation E)] [Algebra.IsQuadraticExtension F E]
  [Algebra.IsSeparable F E] in
/-- **Compatibility of the inverse.** If $\xi$ is compatible with $\alpha$, then $\xi^{-1}$ is compatible with $-\alpha$. -/
theorem IsCompatible.neg_inv {ψ : AddChar F ℂ} {n : ℕ} {α : E} {ξ : Eˣ →* ℂˣ}
    (h : IsCompatible ψ n α ξ) : IsCompatible ψ n (-α) ξ⁻¹ := by
  intro y hy
  rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, h y hy, neg_mul, map_neg,
    AddChar.map_neg_eq_inv]

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Valuation.HasExtension (valuation F) (valuation E)] [Algebra.IsQuadraticExtension F E]
  [Algebra.IsSeparable F E] in
/-- The matrix of $-\alpha$ lies in $\mathfrak{P}^{-n}_{\mathfrak{A}}$ when the matrix of $\alpha$ does. -/
theorem leftMulMatrix_neg_mem {n : ℕ} {α : E} (hα : Algebra.leftMulMatrix v α ∈ radPow F A (-n)) :
    Algebra.leftMulMatrix v (-α) ∈ radPow F A (-n) := by
  rw [map_neg]
  exact neg_mem hα

omit [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] in
/-- **The type character of the inverse.** The type character for $(-\alpha, \xi^{-1})$ is the inverse of the type character for $(\alpha, \xi)$. -/
theorem typeChar_neg_inv (ψ : AddChar F ℂ) (hψ : IsConductor ψ (-1)) {n : ℕ} {α : E}
    (hα : Algebra.leftMulMatrix v α ∈ radPow F A (-n)) {ξ : Eˣ →* ℂˣ} (hξ : IsCompatible ψ n α ξ)
    (g : jGroup v hv (n / 2 + 1)) :
    typeChar hv ψ hψ n (-α) (leftMulMatrix_neg_mem hα) ξ⁻¹ hξ.neg_inv g =
      (typeChar hv ψ hψ n α hα ξ hξ g)⁻¹ := by
  obtain ⟨y, u, hu, hg⟩ := (mem_jGroup_iff_exists_mul hv _ g).1 g.2
  have e : g = ⟨embGL v y, embGL_mem_jGroup hv _ y⟩ * ⟨u, unitsFilt_le_jGroup hv _ hu⟩ :=
    Subtype.ext hg
  rw [e, map_mul, map_mul, mul_inv, typeChar_apply_embGL, typeChar_apply_embGL,
    MonoidHom.inv_apply]
  congr 1
  apply Units.ext
  rw [typeChar_apply_unitsFilt hv ψ hψ n _ _ _ _ ⟨u, hu⟩, Units.val_inv_eq_inv_val,
    typeChar_apply_unitsFilt hv ψ hψ n α hα ξ hξ ⟨u, hu⟩, psiAlpha_apply, psiAlpha_apply, map_neg,
    neg_mul, Matrix.trace_neg, AddChar.map_neg_eq_inv]

end General

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

namespace EvenDatum

variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
  [Algebra.IsSeparable K L] {ξ : Lˣ →* ℂˣ}

/-- **The inverse datum.** The datum for $(L/K, \xi^{-1})$ with the element $-\alpha$, the characters $\xi_0^{-1}$ and $\chi^{-1}$, and the dual type $\check\Lambda_0$. -/
noncomputable def inv (D : EvenDatum K L ξ) : EvenDatum K L ξ⁻¹ where
  ψ := D.ψ
  hψ := D.hψ
  A := D.A
  v := D.v
  hv := D.hv
  ξ₀ := D.ξ₀⁻¹
  n := D.n
  level_eq := (level_inv_char _).trans D.level_eq
  α := -D.α
  hα := leftMulMatrix_neg_mem D.hα
  compat := D.compat.neg_inv
  χ := D.χ⁻¹
  minimal := D.minimal.inv
  even := D.even
  pos := D.pos
  minElt := D.minElt.neg
  smooth := isSmoothChar_inv D.smooth
  eq := by rw [twistChar_inv_inv, ← D.eq]
  W := Module.Dual ℂ D.W
  Λ₀ := D.Λ₀.dual
  irreducible := isIrreducible_dual D.Λ₀
  irreducible_jOne := by
    have := D.irreducible_jOne
    have e : D.Λ₀.dual.comp ((jOne D.hv (D.n / 2)).subgroupOf (jGroup D.v D.hv (D.n / 2))).subtype =
        Representation.dual
          (D.Λ₀.comp ((jOne D.hv (D.n / 2)).subgroupOf (jGroup D.v D.hv (D.n / 2))).subtype) :=
      MonoidHom.ext fun _ => rfl
    rw [e]
    exact isIrreducible_dual _
  theta := by
    intro g hg hg1
    have hg' : ((g⁻¹ : jGroup D.v D.hv (D.n / 2)) : GL (Fin 2) K) ∈
        jGroup D.v D.hv (D.n / 2 + 1) := inv_mem hg
    have hg1' : ((g⁻¹ : jGroup D.v D.hv (D.n / 2)) : GL (Fin 2) K) ∈ unitsFilt K D.A 1 :=
      inv_mem hg1
    have e1 : typeChar D.hv D.ψ D.hψ D.n D.α D.hα D.ξ₀ D.compat ⟨_, hg'⟩ =
        (typeChar D.hv D.ψ D.hψ D.n D.α D.hα D.ξ₀ D.compat ⟨g, hg⟩)⁻¹ := by
      rw [← map_inv]
      rfl
    rw [Representation.dual_apply, D.theta g⁻¹ hg' hg1', e1]
    change _ = ((typeChar D.hv D.ψ D.hψ D.n (-D.α) (leftMulMatrix_neg_mem D.hα) D.ξ₀⁻¹
      D.compat.neg_inv ⟨g, hg⟩ : ℂˣ) : ℂ) • 1
    rw [typeChar_neg_inv D.hv D.ψ D.hψ D.hα D.compat, map_smul]
    congr 1
  central := by
    intro c
    have e : (⟨Langlands.scalarGL K 2 c, scalarGL_mem_jGroup D.hv _ c⟩ :
        jGroup D.v D.hv (D.n / 2))⁻¹ = ⟨Langlands.scalarGL K 2 c⁻¹, scalarGL_mem_jGroup D.hv _ c⁻¹⟩ :=
      Subtype.ext (map_inv (Langlands.scalarGL K 2) c).symm
    rw [Representation.dual_apply, e, D.central c⁻¹,
      map_inv (Units.map (algebraMap K L).toMonoidHom) c, map_inv D.ξ₀, MonoidHom.inv_apply, map_smul]
    congr 1
  det := by
    intro x
    have e : (⟨embGL D.v x, embGL_mem_jGroup D.hv _ x⟩ : jGroup D.v D.hv (D.n / 2))⁻¹ =
        ⟨embGL D.v x⁻¹, embGL_mem_jGroup D.hv _ x⁻¹⟩ :=
      Subtype.ext (map_inv (embGL D.v) x).symm
    rw [Representation.dual_apply, e, ← LinearMap.dualMap_def, LinearMap.det_dualMap, D.det x⁻¹,
      Subspace.dual_finrank_eq, MonoidHom.inv_apply, map_inv D.ξ₀ x,
      Units.val_inv_eq_inv_val]

omit [Algebra.IsSeparable K L] in
/-- **The contragredient rule** (BH §19.3). Let $\pi'$ be irreducible and isomorphic to the contragredient of the representation of $D$. Then $\pi'$ is isomorphic to the representation of the inverse datum. -/
theorem inv_rep_iso (D : EvenDatum K L ξ) {π' : SmoothRep (GL (Fin 2) K)} (hπ' : π'.IsIrreducible)
    (hiso : π'.Iso D.rep.contragredient) : D.inv.rep.Iso π' := by
  have := nontrivial_of_isIrreducible D.Λ₀
  have hθ := isOpen_ker_detChar K 2 D.χ D.smooth
  have hθi : (detChar K 2 D.χ)⁻¹ = detChar K 2 D.χ⁻¹ := MonoidHom.ext fun _ => rfl
  have hθ' : IsOpen (((detChar K 2 D.χ)⁻¹).ker : Set (GL (Fin 2) K)) := by
    rw [hθi]
    exact isOpen_ker_detChar K 2 _ (isSmoothChar_inv D.smooth)
  have h := cIndRep_twist_iso_of_iso_contragredient (isOpen_jGroup D.hv _) D.theta.isOpen_ker
    (Λ' := D.Λ₀.dual) D.inv.theta.isOpen_ker D.inv.indRep_props.1 (LinearEquiv.refl ℂ _)
    (fun _ _ => rfl) (detChar K 2 D.χ) hθ hθ' hπ' hiso
  exact (twist_congr_iso (cIndRep D.J D.Λ₀.dual) (detChar K 2 D.χ⁻¹)
    (isOpen_ker_detChar K 2 _ (isSmoothChar_inv D.smooth)) hθ' hθi.symm).trans h

end EvenDatum

end LocalGL2

end Langlands
