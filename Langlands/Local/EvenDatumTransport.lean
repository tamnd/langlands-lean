/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.EvenDatumRebase

/-!
# Transport of an even datum

An even datum for $(L'/K, \xi')$ and a $K$-isomorphism $j : L \to L'$ give an even datum for $(L/K, \xi' \circ j)$, with the same group and the same type. So isomorphic pairs have isomorphic representations. The field of an even datum is unramified (`Langlands.LocalGL2.EvenDatum.isUnramifiedExt`), so the results hold for each residue characteristic, also for $p = 2$.

## Main definitions

* `Langlands.LocalGL2.EvenDatum.transport`: the datum moved along $j$.

## Main results

* `Langlands.LocalGL2.typeChar_basis_map`: the type character for the transported data is the type character of the data.
* `Langlands.LocalGL2.EvenDatum.transport_rep_iso`: the transported datum has the same representation up to isomorphism.
* `Langlands.LocalGL2.EvenDatum.rep_iso_of_iso`: even data for isomorphic pairs give isomorphic representations.

## Proof notes

For the basis $j^{-1}(v)$ of $L$, the embedding of $y \in L^\times$ is the embedding of $j(y)$ for $v$, and the matrix of $j^{-1}(\alpha)$ is the matrix of $\alpha$. So the group $J$ and the character $\theta$ do not change.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, §19.3.
-/

namespace Langlands.LocalGL2

open Langlands.WeilGroup Langlands.WeilGroup.FiniteExt ValuativeRel Matrix LocalGL1 ChainOrder
  SmoothRep

universe u v

section General

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {E E' : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Valuation.HasExtension (valuation F) (valuation E)]
  [Field E'] [ValuativeRel E'] [TopologicalSpace E'] [IsNonarchimedeanLocalField E']
  [Algebra F E'] [Valuation.HasExtension (valuation F) (valuation E')] [Algebra.IsQuadraticExtension F E]
  [Algebra.IsQuadraticExtension F E'] [Algebra.IsSeparable F E] [Algebra.IsSeparable F E']
variable {A : ChainOrder} {v : Module.Basis (Fin 2) F E'} (hv : IsAdapted A v) (j : E ≃ₐ[F] E')

/-- **Transport of compatibility.** If $\xi$ is compatible with $\alpha$, then $\xi \circ j$ is compatible with $j^{-1}(\alpha)$. -/
theorem IsCompatible.comp_unitsMap {ψ : AddChar F ℂ} {n : ℕ} {α : E'} {ξ : E'ˣ →* ℂˣ} (h : IsCompatible ψ n α ξ) :
    IsCompatible ψ n (j.symm α) (ξ.comp (unitsMap j)) := by
  intro y hy
  rw [MonoidHom.comp_apply, h _ ((unitsMap_mem_unitFilt_iff j y _).2 hy), val_unitsMap,
    ← Algebra.trace_eq_of_algEquiv j (j.symm α * ((y : E) - 1))]
  congr 2
  rw [map_mul, map_sub, map_one, AlgEquiv.apply_symm_apply]

/-- **The type character of transported data.** For the basis $j^{-1}(v)$, the element $j^{-1}(\alpha)$ and the character $\xi \circ j$, the type character is the type character for $v$, $\alpha$ and $\xi$. -/
theorem typeChar_basis_map (ψ : AddChar F ℂ) (hψ : IsConductor ψ (-1)) {n : ℕ} {α : E'}
    (hα : Algebra.leftMulMatrix v α ∈ radPow F A (-n))
    (hα' : Algebra.leftMulMatrix (v.map j.symm.toLinearEquiv) (j.symm α) ∈ radPow F A (-n))
    {ξ : E'ˣ →* ℂˣ} (hξ : IsCompatible ψ n α ξ)
    (hξ' : IsCompatible ψ n (j.symm α) (ξ.comp (unitsMap j)))
    (g : jGroup (v.map j.symm.toLinearEquiv) (hv.basis_map j) (n / 2 + 1)) :
    typeChar (hv.basis_map j) ψ hψ n (j.symm α) hα' (ξ.comp (unitsMap j)) hξ' g =
      typeChar hv ψ hψ n α hα ξ hξ ⟨g, (mem_jGroup_basis_map_iff hv j _ g).1 g.2⟩ := by
  obtain ⟨y, u, hu, hg⟩ := (mem_jGroup_iff_exists_mul (hv.basis_map j) _ g).1 g.2
  have e : g = ⟨_, embGL_mem_jGroup (hv.basis_map j) _ y⟩ *
      ⟨u, unitsFilt_le_jGroup (hv.basis_map j) _ hu⟩ := Subtype.ext hg
  have e' : (⟨g, (mem_jGroup_basis_map_iff hv j _ g).1 g.2⟩ : jGroup v hv (n / 2 + 1)) =
      ⟨_, embGL_mem_jGroup hv _ (unitsMap j y)⟩ * ⟨u, unitsFilt_le_jGroup hv _ hu⟩ :=
    Subtype.ext (by rw [hg, Subgroup.coe_mul, embGL_basis_map])
  rw [e', e, map_mul, map_mul, typeChar_apply_embGL, typeChar_apply_embGL, MonoidHom.comp_apply]
  congr 1
  apply Units.ext
  rw [typeChar_apply_unitsFilt (hv.basis_map j) ψ hψ n _ hα' _ hξ' ⟨u, hu⟩,
    typeChar_apply_unitsFilt hv ψ hψ n α hα ξ hξ ⟨u, hu⟩, psiAlpha_apply, psiAlpha_apply,
    leftMulMatrix_basis_map, AlgEquiv.apply_symm_apply]

end General

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

namespace EvenDatum

variable {L L' : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
  [Algebra.IsQuadraticExtension K L'] [Algebra.IsSeparable K L] [Algebra.IsSeparable K L']
  {ξ : Lˣ →* ℂˣ} {ξ' : L'ˣ →* ℂˣ}

/-- The group $J$ of the transported datum lies in the group $J$ of the datum. -/
theorem transport_jGroup_le (D : EvenDatum K L' ξ') (j : L ≃ₐ[K] L') :
    jGroup (D.v.map j.symm.toLinearEquiv) (D.hv.basis_map j) (D.n / 2) ≤ D.J := fun g hg =>
  (mem_jGroup_basis_map_iff D.hv j _ g).1 hg

/-- The inclusion of the group $J$ of the transported datum is surjective. -/
theorem transport_inclusion_surjective (D : EvenDatum K L' ξ') (j : L ≃ₐ[K] L') :
    Function.Surjective (Subgroup.inclusion (D.transport_jGroup_le j)) := fun g =>
  ⟨⟨g, (mem_jGroup_basis_map_iff D.hv j _ g).2 g.2⟩, rfl⟩

/-- The inclusion of the group $J^1$ of the transported datum, inside the groups $J$. -/
noncomputable def transportJOne (D : EvenDatum K L' ξ') (j : L ≃ₐ[K] L') :
    (jOne (D.hv.basis_map j) (D.n / 2)).subgroupOf
        (jGroup (D.v.map j.symm.toLinearEquiv) (D.hv.basis_map j) (D.n / 2)) →*
      (jOne D.hv (D.n / 2)).subgroupOf D.J :=
  ((Subgroup.inclusion (D.transport_jGroup_le j)).comp (Subgroup.subtype _)).codRestrict _
    fun x => ⟨D.transport_jGroup_le j x.2.1, x.2.2⟩

/-- The inclusion of the group $J^1$ of the transported datum is surjective. -/
theorem transportJOne_surjective (D : EvenDatum K L' ξ') (j : L ≃ₐ[K] L') :
    Function.Surjective (D.transportJOne j) := fun g =>
  ⟨⟨⟨g, (mem_jGroup_basis_map_iff D.hv j _ g).2 g.1.2⟩,
    ⟨(mem_jGroup_basis_map_iff D.hv j _ g).2 g.2.1, g.2.2⟩⟩, rfl⟩

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra.IsQuadraticExtension K L] [Algebra.IsQuadraticExtension K L'] [Algebra.IsSeparable K L]
  [Algebra.IsSeparable K L'] in
/-- The map $j$ on units commutes with the inclusion of $K^\times$. -/
theorem unitsMap_algebraMap (j : L ≃ₐ[K] L') (c : Kˣ) :
    unitsMap j (Units.map (algebraMap K L).toMonoidHom c) =
      Units.map (algebraMap K L').toMonoidHom c :=
  Units.ext (by simp)

/-- **Transport of an even datum** along a $K$-isomorphism $j : L \to L'$. An even datum for $(L'/K, \xi')$ gives an even datum for $(L/K, \xi' \circ j)$, with the basis $j^{-1}(v)$, the character $\xi_0 \circ j$ and the element $j^{-1}(\alpha)$. The group $J$ and the type do not change. -/
noncomputable def transport (D : EvenDatum K L' ξ') (j : L ≃ₐ[K] L') :
    EvenDatum K L (ξ'.comp (unitsMap j)) where
  ψ := D.ψ
  hψ := D.hψ
  A := D.A
  v := D.v.map j.symm.toLinearEquiv
  hv := D.hv.basis_map j
  ξ₀ := D.ξ₀.comp (unitsMap j)
  n := D.n
  level_eq := (level_comp_unitsMap D.minimal.admissible j).trans D.level_eq
  α := j.symm D.α
  hα := by
    rw [leftMulMatrix_basis_map, AlgEquiv.apply_symm_apply]
    exact D.hα
  compat := D.compat.comp_unitsMap j
  χ := D.χ
  minimal := D.minimal.comp_unitsMap j
  even := D.even
  pos := D.pos
  minElt := D.minElt.algEquiv_symm j
  smooth := D.smooth
  eq := (congrArg (·.comp (unitsMap j)) D.eq).trans (twistChar_comp_unitsMap _ _ _)
  W := D.W
  Λ₀ := D.Λ₀.comp (Subgroup.inclusion (D.transport_jGroup_le j))
  irreducible := isIrreducible_comp_of_surjective D.Λ₀ _ (D.transport_inclusion_surjective j)
  irreducible_jOne := by
    have := D.irreducible_jOne
    exact isIrreducible_comp_of_surjective
      (D.Λ₀.comp ((jOne D.hv (D.n / 2)).subgroupOf (jGroup D.v D.hv (D.n / 2))).subtype)
      (D.transportJOne j) (D.transportJOne_surjective j)
  theta := by
    intro g hg hg1
    have hg' : (g : GL (Fin 2) K) ∈ jGroup D.v D.hv (D.n / 2 + 1) :=
      (mem_jGroup_basis_map_iff D.hv j _ g).1 hg
    refine (D.theta (Subgroup.inclusion (D.transport_jGroup_le j) g) hg' hg1).trans ?_
    rw [typeChar_basis_map D.hv j D.ψ D.hψ D.hα _ D.compat]
    rfl
  central := by
    intro c
    change D.Λ₀ _ = _
    rw [MonoidHom.comp_apply, unitsMap_algebraMap]
    exact D.central c
  det := by
    intro x
    change LinearMap.det (D.Λ₀ _) = _
    rw [MonoidHom.comp_apply, ← D.det (unitsMap j x)]
    exact congrArg (fun g => LinearMap.det (D.Λ₀ g)) (Subtype.ext (embGL_basis_map D.v j x))

/-- **The representation of a transported datum** is isomorphic to the representation of the datum. -/
theorem transport_rep_iso (D : EvenDatum K L' ξ') (j : L ≃ₐ[K] L') :
    D.rep.Iso (D.transport j).rep := by
  have h : (cIndRep D.J D.Λ₀).Iso (cIndRep (D.transport j).J (D.transport j).Λ₀) :=
    cIndRep_conj_iso (J := D.J) (J' := (D.transport j).J) (Λ := D.Λ₀)
      (Λ' := (D.transport j).Λ₀) 1
      (fun x => by rw [inv_one, one_mul, mul_one]; exact mem_jGroup_basis_map_iff D.hv j _ x)
      (LinearEquiv.refl ℂ D.W) fun x _ => by
        change D.Λ₀ _ _ = D.Λ₀ _ _
        congr 2
        exact Subtype.ext (by simp only [inv_one, one_mul, mul_one]; rfl)
  exact h.twist (detChar K 2 D.χ) (isOpen_ker_detChar K 2 D.χ D.smooth)

/-- **Independence for isomorphic pairs** (BH §19.3). Let $P \cong Q$ be isomorphic pairs. Even data for $P$ and $Q$ give isomorphic representations. -/
theorem rep_iso_of_iso {P Q : TamePair K} (hPQ : P.Iso Q)
    (D : EvenDatum K P.L P.ξ) (D' : EvenDatum K Q.L Q.ξ) : D.rep.Iso D'.rep := by
  obtain ⟨j, hj⟩ := hPQ
  have : Algebra.IsSeparable K P.L := P.sep
  exact (D.rep_iso ((D'.transport j).congrChar hj.symm)).trans (D'.transport_rep_iso j).symm

end EvenDatum

end Langlands.LocalGL2
