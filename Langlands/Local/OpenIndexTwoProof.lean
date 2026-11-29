/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Bridge.NYLL
import Langlands.Local.GaloisTameParam
import Langlands.Local.TameGalois
import Langlands.Reciprocity.Exists

/-!
# Open subgroups of index two of the Weil group

An open subgroup `H` of index `2` of `W_K` contains the closure of the commutator subgroup, so it
is the preimage of an open subgroup of index `2` of `W_K^{ab}`. Through the reciprocity map this
is an open subgroup `U` of index `2` of `K^×`. The local existence theorem gives a finite abelian
extension `L` with norm group `U`, and the kernel property of the reciprocity map gives
`W_L = H`. So `L / K` is quadratic. This proves `OpenIndexTwoQuad` (`openIndexTwoQuad_holds`).
-/

universe u

namespace Langlands.LocalGL2

open Langlands.WeilGroup

/-- A subgroup of index `2` contains the commutator subgroup. -/
theorem commutator_le_of_index_two {G : Type*} [Group G] {H : Subgroup G} (h : H.index = 2) :
    commutator G ≤ H := by
  rw [commutator_def, Subgroup.commutator_le]
  intro a _ b _
  rw [commutatorElement_def, Subgroup.mul_mem_iff_of_index_two h,
    Subgroup.mul_mem_iff_of_index_two h, Subgroup.mul_mem_iff_of_index_two h, inv_mem_iff,
    inv_mem_iff]
  tauto

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **Open subgroups of index two** (Tate, Number theoretic background, Section 1.4). Each open
subgroup of index `2` of `W_K` is the Weil group of a quadratic separable extension of `K`. -/
theorem exists_quad_of_index_two (H : Subgroup (WeilGroup K))
    (hHo : IsOpen (H : Set (WeilGroup K))) (hH2 : H.index = 2) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (_ : Algebra.IsQuadraticExtension K L)
      (_ : Algebra.IsSeparable K L), restrictSubgroup K L = H := by
  have hHc : IsClosed (H : Set (WeilGroup K)) := Subgroup.isClosed_of_isOpen H hHo
  have hle : (commutator (WeilGroup K)).topologicalClosure ≤ H :=
    Subgroup.topologicalClosure_minimal _ (commutator_le_of_index_two hH2) hHc
  let π : WeilGroup K →* Ab K := QuotientGroup.mk' _
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hker : π.ker ≤ H := by
    rw [QuotientGroup.ker_mk']
    exact hle
  let ρ : Kˣ →* Ab K := (RecExists.recEquiv K : Kˣ ≃* Ab K)
  have hρ : Function.Surjective ρ := (RecExists.recEquiv K).surjective
  let U : Subgroup Kˣ := (H.map π).comap ρ
  have hUo : IsOpen (U : Set Kˣ) := by
    have : IsOpen ((H.map π : Subgroup (Ab K)) : Set (Ab K)) := by
      rw [Subgroup.coe_map]
      exact QuotientGroup.isOpenMap_coe _ hHo
    exact this.preimage (RecExists.recEquiv K).continuous
  have hUi : U.index = 2 := by
    rw [Subgroup.index_comap_of_surjective _ hρ, Subgroup.index_map_eq H hπ hker, hH2]
  obtain ⟨L, hfd, hab, hN⟩ :=
    Langlands.Bridge.localExistence K U hUo ⟨by rw [hUi]; exact two_ne_zero⟩
  have hR : restrictSubgroup K L = H := by
    ext w
    rw [restrictSubgroup_eq_ker, MonoidHom.mem_ker, ← Ab.restrict_mk]
    obtain ⟨x, hx⟩ := hρ (π w)
    change Ab.restrict K L (π w) = 1 ↔ _
    rw [← hx]
    change Ab.restrict K L (RecExists.recEquiv K x) = 1 ↔ _
    rw [RecExists.rec_ker, hN]
    change ρ x ∈ H.map π ↔ _
    rw [hx, ← Subgroup.mem_comap, Subgroup.comap_map_eq_self hker]
  have hfr : Module.finrank K L = 2 := by
    rw [← index_restrictSubgroup K L, hR, hH2]
  exact ⟨L, { finrank_eq_two' := hfr }, inferInstance, hR⟩

/-- The fact `Langlands.LocalGL2.OpenIndexTwoQuad`. -/
theorem openIndexTwoQuad_holds : OpenIndexTwoQuad K :=
  exists_quad_of_index_two K

end Langlands.LocalGL2
