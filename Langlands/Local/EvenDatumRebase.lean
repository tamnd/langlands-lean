/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.EvenDatumBasis
import Langlands.Local.CIndRepConj
import Langlands.Local.TypeIndependent

/-!
# Rebasing an even datum

An even datum for $(L/K, \xi)$ can be moved to any other basis of $L$ adapted to its chain order, by conjugating the group $J$ and the type $\Lambda_0$ by the change of basis. The representation does not change up to isomorphism. With `Langlands.LocalGL2.EvenDatum.rep_iso_of_eq_basis`, any two even data for $(L/K, \xi)$ give isomorphic representations. The field of an even datum is unramified (`Langlands.LocalGL2.EvenDatum.isUnramifiedExt`), so the results hold for each residue characteristic, also for $p = 2$.

## Main definitions

* `Langlands.LocalGL2.EvenDatum.rebase`: the datum moved to a new adapted basis.

## Main results

* `Langlands.isIrreducible_comp_of_surjective`: an irreducible representation stays irreducible when composed with a surjective homomorphism.
* `Langlands.LocalGL2.typeChar_basisChange`: the type character for a new basis is the conjugate of the type character for the old basis.
* `Langlands.LocalGL2.EvenDatum.rebase_rep_iso`: the representation of the rebased datum is isomorphic to the representation of the datum.
* `Langlands.LocalGL2.EvenDatum.rep_iso`: two even data for one pair give isomorphic representations.

## Proof notes

Let $b$ be the change of basis from the new basis $w$ to the old basis $v$. Then $b^{-1} J_w b = J_v$, $b^{-1} \iota_w(y) b = \iota_v(y)$ for $y \in L^\times$, and the trace of $\alpha (u - 1)$ is invariant under conjugation. So $\theta_w(g) = \theta_v(b^{-1} g b)$, and $\Lambda_0 \circ \mathrm{Ad}(b^{-1})$ satisfies all the conditions of a datum. Compact induction of conjugate representations gives isomorphic representations by `Langlands.SmoothRep.cIndRep_conj_iso`.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, §15 and §19.3.
-/

namespace Langlands

section Comp

variable {G H : Type*} [Group G] [Group H] {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **Composition with a surjection preserves irreducibility.** If $\Lambda$ is an irreducible representation of $G$ and $f : H \to G$ is a surjective homomorphism, then $\Lambda \circ f$ is irreducible. -/
theorem isIrreducible_comp_of_surjective (Λ : Representation ℂ G W) [Λ.IsIrreducible] (f : H →* G)
    (hf : Function.Surjective f) : Representation.IsIrreducible (Λ.comp f) := by
  have key : ∀ U : Subrepresentation (Λ.comp f), U.toSubmodule = ⊥ ∨ U.toSubmodule = ⊤ :=
    fun U => (IsSimpleOrder.eq_bot_or_eq_top (⟨U.toSubmodule, fun g w hw => by
      obtain ⟨h, rfl⟩ := hf g
      exact U.apply_mem_toSubmodule h hw⟩ : Subrepresentation Λ)).imp
      (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)
  have hbt : (⊥ : Submodule ℂ W) ≠ ⊤ := fun h =>
    (bot_ne_top : (⊥ : Subrepresentation Λ) ≠ ⊤) (Subrepresentation.toSubmodule_injective h)
  have : Nontrivial (Subrepresentation (Λ.comp f)) :=
    ⟨⊥, ⊤, fun h => hbt (congrArg Subrepresentation.toSubmodule h)⟩
  exact ⟨fun U => (key U).imp (fun h => Subrepresentation.toSubmodule_injective h)
    (fun h => Subrepresentation.toSubmodule_injective h)⟩

end Comp

namespace LocalGL2

open Langlands.WeilGroup Langlands.WeilGroup.FiniteExt ValuativeRel Matrix LocalGL1 ChainOrder
  SmoothRep

universe u v

section General

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]
variable {A : ChainOrder} {v v' : Module.Basis (Fin 2) F E} (hv : IsAdapted A v)
  (hv' : IsAdapted A v')

include hv hv' in
/-- The conjugate of $u \in U^m_{\mathfrak{A}}$ by the change of basis lies in $U^m_{\mathfrak{A}}$. -/
theorem conj_mem_unitsFilt_basisChange {m : ℕ} {u : GL (Fin 2) F} (hu : u ∈ unitsFilt F A m) :
    (basisChangeGL v v')⁻¹ * u * basisChangeGL v v' ∈ unitsFilt F A m := by
  rw [← mem_unitsFilt_basisChange_iff hv hv']
  convert hu using 1
  group

/-- **Change of basis for $J^1$.** Then $x \in J^1$ for $v$ exactly when $g^{-1} x g \in J^1$ for $v'$, with $g$ the change of basis. -/
theorem mem_jOne_basisChange_iff (m : ℕ) (x : GL (Fin 2) F) :
    x ∈ jOne hv m ↔ (basisChangeGL v v')⁻¹ * x * basisChangeGL v v' ∈ jOne hv' m := by
  rw [mem_jOne, mem_jOne, mem_jGroup_basisChange_iff hv hv']
  refine and_congr_right fun _ => ⟨conj_mem_unitsFilt_basisChange hv hv', fun h => ?_⟩
  have := (mem_unitsFilt_basisChange_iff hv hv' 1 _).2 h
  convert this using 1
  group

/-- Conjugation by the change of basis is surjective onto $E^\times U^m_{\mathfrak{A}}$ for $v'$. -/
theorem jGroupBasisChange_surjective (m : ℕ) : Function.Surjective (jGroupBasisChange hv hv' m) :=
  fun y => ⟨⟨basisChangeGL v v' * y * (basisChangeGL v v')⁻¹,
    (mem_jGroup_basisChange_iff hv hv' m _).2 (by convert y.2 using 1; group)⟩,
    Subtype.ext (by change _ * _ * _ = _; group)⟩

/-- The change of basis maps $\iota_v(y)$ to $\iota_{v'}(y)$. -/
theorem jGroupBasisChange_embGL (m : ℕ) (y : Eˣ) :
    jGroupBasisChange hv hv' m ⟨embGL v y, embGL_mem_jGroup hv m y⟩ =
      ⟨embGL v' y, embGL_mem_jGroup hv' m y⟩ :=
  Subtype.ext (embGL_basisChange v v' y).symm

/-- **The type character under a change of basis.** For the change of basis $g$ from $v$ to $v'$, $\theta_{v'}(g^{-1} x g) = \theta_v(x)$. -/
theorem typeChar_basisChange (ψ : AddChar F ℂ) (hψ : IsConductor ψ (-1)) {n : ℕ} (α : E)
    (hα : Algebra.leftMulMatrix v α ∈ radPow F A (-n))
    (hα' : Algebra.leftMulMatrix v' α ∈ radPow F A (-n)) (ξ : Eˣ →* ℂˣ)
    (hξ : IsCompatible ψ n α ξ) (g : jGroup v hv (n / 2 + 1)) :
    typeChar hv' ψ hψ n α hα' ξ hξ (jGroupBasisChange hv hv' _ g) =
      typeChar hv ψ hψ n α hα ξ hξ g := by
  obtain ⟨y, u, hu, hg⟩ := (mem_jGroup_iff_exists_mul hv _ g).1 g.2
  have e : g = ⟨embGL v y, embGL_mem_jGroup hv _ y⟩ * ⟨u, unitsFilt_le_jGroup hv _ hu⟩ :=
    Subtype.ext hg
  have hu' := conj_mem_unitsFilt_basisChange hv hv' hu
  have e2 : jGroupBasisChange hv hv' _ ⟨u, unitsFilt_le_jGroup hv _ hu⟩ =
      ⟨_, unitsFilt_le_jGroup hv' _ hu'⟩ := rfl
  rw [e, map_mul, map_mul, map_mul, jGroupBasisChange_embGL, e2, typeChar_apply_embGL,
    typeChar_apply_embGL]
  congr 1
  apply Units.ext
  refine ((typeChar_apply_unitsFilt hv' ψ hψ n α hα' ξ hξ ⟨_, hu'⟩).trans ?_).trans
    (typeChar_apply_unitsFilt hv ψ hψ n α hα ξ hξ ⟨u, hu⟩).symm
  rw [psiAlpha_apply, psiAlpha_apply]
  congr 1
  change (Algebra.leftMulMatrix v' α * ((((basisChangeGL v v')⁻¹ * u * basisChangeGL v v' :
    GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) - 1)).trace = _
  rw [Units.val_mul, Units.val_mul, val_basisChangeGL, val_basisChangeGL_inv,
    leftMulMatrix_basisChange v v', ← trace_basisChange v v' (Algebra.leftMulMatrix v α *
      (((u : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) - 1))]
  congr 1
  have hPQ := v.toMatrix_mul_toMatrix_flip v'
  calc v'.toMatrix v * Algebra.leftMulMatrix v α * v.toMatrix v' *
        (v'.toMatrix v * ((u : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * v.toMatrix v' - 1)
      = v'.toMatrix v * Algebra.leftMulMatrix v α * (v.toMatrix v' * v'.toMatrix v) *
          ((u : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * v.toMatrix v' -
        v'.toMatrix v * Algebra.leftMulMatrix v α * v.toMatrix v' := by noncomm_ring
    _ = _ := by rw [hPQ, mul_one]; noncomm_ring

/-- Conjugation by the change of basis, as a homomorphism between the groups $J^1$ inside $J$. -/
noncomputable def jOneBasisChange (m : ℕ) :
    (jOne hv m).subgroupOf (jGroup v hv m) →* (jOne hv' m).subgroupOf (jGroup v' hv' m) :=
  ((jGroupBasisChange hv hv' m).comp ((jOne hv m).subgroupOf (jGroup v hv m)).subtype).codRestrict
    _ fun x => (mem_jOne_basisChange_iff hv hv' m _).1 x.2

/-- Conjugation by the change of basis is surjective between the groups $J^1$. -/
theorem jOneBasisChange_surjective (m : ℕ) : Function.Surjective (jOneBasisChange hv hv' m) := by
  intro y
  obtain ⟨x, hx⟩ := jGroupBasisChange_surjective hv hv' m (y : jGroup v' hv' m)
  have hmem : x ∈ (jOne hv m).subgroupOf (jGroup v hv m) := by
    rw [Subgroup.mem_subgroupOf, mem_jOne_basisChange_iff hv hv' m]
    have h := y.2
    rw [Subgroup.mem_subgroupOf, ← hx] at h
    exact h
  exact ⟨⟨x, hmem⟩, Subtype.ext hx⟩

end General

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

namespace EvenDatum

variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
  {ξ : Lˣ →* ℂˣ}

/-- **Rebasing an even datum.** For a basis $w$ of $L$ adapted to the chain order of $D$, the datum with the basis $w$ and the type $\Lambda_0 \circ \mathrm{Ad}(b^{-1})$, where $b$ is the change of basis from $w$ to the basis of $D$. -/
noncomputable def rebase (D : EvenDatum K L ξ) (w : Module.Basis (Fin 2) K L) (hw : IsAdapted D.A w) :
    EvenDatum K L ξ where
  ψ := D.ψ
  hψ := D.hψ
  A := D.A
  v := w
  hv := hw
  ξ₀ := D.ξ₀
  n := D.n
  level_eq := D.level_eq
  α := D.α
  hα := by
    rw [leftMulMatrix_basisChange D.v w]
    exact (mem_radPow_basisChange_iff hw D.hv _ _).2 D.hα
  compat := D.compat
  χ := D.χ
  minimal := D.minimal
  even := D.even
  pos := D.pos
  minElt := D.minElt
  smooth := D.smooth
  eq := D.eq
  W := D.W
  Λ₀ := D.Λ₀.comp (jGroupBasisChange hw D.hv _)
  irreducible := isIrreducible_comp_of_surjective D.Λ₀ _ (jGroupBasisChange_surjective hw D.hv _)
  irreducible_jOne := by
    have := D.irreducible_jOne
    exact isIrreducible_comp_of_surjective
      (D.Λ₀.comp ((jOne D.hv (D.n / 2)).subgroupOf (jGroup D.v D.hv (D.n / 2))).subtype)
      (jOneBasisChange hw D.hv _) (jOneBasisChange_surjective hw D.hv _)
  theta := by
    intro g hg hg1
    have hg' : ((jGroupBasisChange hw D.hv _ g : jGroup D.v D.hv (D.n / 2)) : GL (Fin 2) K) ∈
        jGroup D.v D.hv (D.n / 2 + 1) := (mem_jGroup_basisChange_iff hw D.hv _ _).1 hg
    have hg1' : ((jGroupBasisChange hw D.hv _ g : jGroup D.v D.hv (D.n / 2)) : GL (Fin 2) K) ∈
        unitsFilt K D.A 1 := conj_mem_unitsFilt_basisChange hw D.hv hg1
    have e : typeChar D.hv D.ψ D.hψ D.n D.α D.hα D.ξ₀ D.compat ⟨_, hg'⟩ =
        typeChar hw D.ψ D.hψ D.n D.α (by
          rw [leftMulMatrix_basisChange D.v w]
          exact (mem_radPow_basisChange_iff hw D.hv _ _).2 D.hα) D.ξ₀ D.compat ⟨g, hg⟩ :=
      typeChar_basisChange hw D.hv _ _ _ _ _ _ _ ⟨g, hg⟩
    exact (D.theta (jGroupBasisChange hw D.hv _ g) hg' hg1').trans (by rw [e])
  central := by
    intro c
    change D.Λ₀ (jGroupBasisChange hw D.hv _ _) = _
    rw [← D.central c]
    refine congrArg D.Λ₀ (Subtype.ext ?_)
    change _ * _ * _ = _
    rw [mul_assoc, ← Subgroup.mem_center_iff.1 (scalarGL_mem_center c), inv_mul_cancel_left]
  det := by
    intro x
    change LinearMap.det (D.Λ₀ (jGroupBasisChange hw D.hv _ _)) = _
    rw [jGroupBasisChange_embGL]
    exact D.det x

/-- **The representation of a rebased datum** is isomorphic to the representation of the datum, because the two types are conjugate by the change of basis. -/
theorem rebase_rep_iso (D : EvenDatum K L ξ) (w : Module.Basis (Fin 2) K L) (hw : IsAdapted D.A w) :
    D.rep.Iso (D.rebase w hw).rep := by
  have h : (cIndRep D.J D.Λ₀).Iso (cIndRep (D.rebase w hw).J (D.rebase w hw).Λ₀) :=
    cIndRep_conj_iso (J := D.J) (J' := (D.rebase w hw).J) (Λ := D.Λ₀)
      (Λ' := (D.rebase w hw).Λ₀) (basisChangeGL w D.v)
      (fun x => mem_jGroup_basisChange_iff hw D.hv _ x) (LinearEquiv.refl ℂ D.W) fun _ _ => rfl
  exact h.twist (detChar K 2 D.χ) (isOpen_ker_detChar K 2 D.χ D.smooth)

/-- The chain order of an even datum is determined by $L$, because its period is $e(L|K)$. -/
theorem A_eq (D D' : EvenDatum K L ξ) : D'.A = D.A :=
  ChainOrder.eq_of_e_eq (D'.hv.ramIdx_eq.symm.trans D.hv.ramIdx_eq)

/-- **Independence for one pair** (BH §19.3). Two even data for $(L/K, \xi)$ give isomorphic representations. -/
theorem rep_iso [Algebra.IsSeparable K L] (D D' : EvenDatum K L ξ) :
    D.rep.Iso D'.rep := by
  have hw : IsAdapted D'.A D.v := (D.A_eq D') ▸ D.hv
  exact (D.rep_iso_of_eq_basis (D'.rebase D.v hw) (D.A_eq D') rfl).trans
    (D'.rebase_rep_iso D.v hw).symm

end EvenDatum

end LocalGL2

end Langlands
