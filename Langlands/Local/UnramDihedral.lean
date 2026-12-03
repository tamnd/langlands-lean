/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.GaloisUnramified

/-!
# The class of an unramified pair is unramified dihedral

Let $K$ be a nonarchimedean local field, let $\kappa_u$ be the unramified quadratic character of $K^\times$, and let $P = (L / K, \xi)$ be an admissible pair with $L / K$ unramified. This file shows that the class $\pi_P$ of $P$ on the $GL_2(K)$ side is unramified dihedral: $\pi_P \otimes (\kappa_u \circ \det) \cong \pi_P$. This holds for the classes of odd level, which come from a cuspidal type datum, and for the classes of even level. There is no hypothesis on $p$.

## Main results

* `Langlands.LocalGL2.TamePair.twist_unramQuadChar`: for $L / K$ unramified, the twist of $P$ by $\kappa_u$ is $P$.
* `Langlands.LocalGL2.isUnramDihedral_mk_of_iso`: a class is unramified dihedral if one representative is isomorphic to its twist by $\kappa_u \circ \det$.
* `Langlands.LocalGL2.TamePair.isUnramDihedral_mk_of_iso_rep`: the class of the representation of a datum for $P$ is unramified dihedral.
* `Langlands.LocalGL2.TamePair.isUnramDihedral_typeParam`: the class $\pi_P$ of a covered pair is unramified dihedral.
* `Langlands.LocalGL2.TamePair.isUnramDihedral_evenClass`: the even level class of $P$ is unramified dihedral.

## Proof notes

For $L / K$ unramified, $\xi \otimes (\kappa_u \circ N_{L/K}) = \xi$ (`Langlands.LocalGL2.twistChar_unramQuadChar`). The twist of the representation of a datum $D$ for $(L, \xi)$ by $\chi \circ \det$ is the representation of the twisted datum $D \otimes \chi$, a datum for $(L, \xi \otimes \chi_L)$. For $\chi = \kappa_u$ this is a second datum for $(L, \xi)$. The representations of two data for the same pair are isomorphic (`Langlands.LocalGL2.typeRepIndependent` for odd level, `Langlands.LocalGL2.EvenDatum.rep_iso_of_iso` for even level).
-/

universe u

namespace Langlands

namespace LocalGL2

open LocalGL1 SmoothRep Langlands.WeilGroup Langlands.WeilGroup.FiniteExt Langlands.LocalField ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- A class is unramified dihedral if one representative $\pi$ satisfies $\pi \otimes (\kappa_u \circ \det) \cong \pi$. -/
theorem isUnramDihedral_mk_of_iso (π : IrrRep (GL (Fin 2) K))
    (h : (π.1.twist (detChar K 2 (unramQuadChar K))
      (isOpen_ker_detChar K 2 _ isSmoothChar_unramQuadChar)).Iso π.1) :
    IsUnramDihedral (IrrSmooth.mk π) :=
  ⟨π, π, rfl, rfl, h.symm⟩

namespace TamePair

/-- **The unramified twist fixes an unramified pair.** For $P = (L / K, \xi)$ with $L / K$ unramified, the twist of $P$ by $\kappa_u$ is $P$. -/
theorem twist_unramQuadChar (P : TamePair K) (hu : IsUnramifiedExt K P.L) :
    P.twist (unramQuadChar K) isSmoothChar_unramQuadChar = P := by
  obtain ⟨L, ξ, adm⟩ := P
  have h : twistChar K L ξ (unramQuadChar K) = ξ := twistChar_unramQuadChar hu ξ
  change TamePair.mk L (twistChar K L ξ (unramQuadChar K)) _ = TamePair.mk L ξ adm
  congr 1

/-- **A class of odd level.** Let $P = (L / K, \xi)$ with $L / K$ unramified, and let $D$ be a datum for $P$. If $\pi$ is isomorphic to the representation of $D$, then the class of $\pi$ is unramified dihedral. -/
theorem isUnramDihedral_mk_of_iso_rep (P : TamePair K) (hu : IsUnramifiedExt K P.L)
    (D : TameDatum K P.L P.ξ) (π : IrrRep (GL (Fin 2) K)) (hπ : π.1.Iso D.rep) :
    IsUnramDihedral (IrrSmooth.mk π) := by
  have hκ := isSmoothChar_unramQuadChar (K := K)
  have hP : (P.twist (unramQuadChar K) hκ).Iso P := by
    rw [P.twist_unramQuadChar hu]
    exact Iso.refl P
  have hD : (D.twist (unramQuadChar K) hκ).rep.Iso D.rep :=
    typeRepIndependent (P.twist (unramQuadChar K) hκ) P (Or.inr hu) (D.twist _ hκ) D hP
  exact isUnramDihedral_mk_of_iso π
    ((hπ.twist _ _).trans ((D.iso_twist _ hκ).trans (hD.trans hπ.symm)))

/-- **The class of a covered pair.** For a covered pair $P = (L / K, \xi)$ with $L / K$ unramified, the class $\pi_P$ is unramified dihedral. -/
theorem isUnramDihedral_typeParam {hsc : CIndSupercuspidal K}
    {σ : TamePair K → IrrSmooth (GL (Fin 2) K)} {P : TamePair K} (hu : IsUnramifiedExt K P.L)
    (hc : Covered K P) : IsUnramDihedral (typeParam hsc σ P) := by
  have hu' : IsUnramifiedExt K hc.pair.L := by
    obtain ⟨j, -⟩ := hc.pair_iso
    exact IsUnramifiedExt.of_algEquiv j hu
  rw [typeParam_of_covered hc]
  exact isUnramDihedral_mk_of_iso_rep hc.pair hu' hc.datum _ (SmoothRep.Iso.refl _)

/-- **A class of even level.** For $P = (L / K, \xi)$ with $L / K$ unramified and an even datum, the class $\pi_P$ is unramified dihedral. -/
theorem isUnramDihedral_evenClass (P : TamePair K) (hu : IsUnramifiedExt K P.L)
    (h : Nonempty (EvenDatum K P.L P.ξ)) : IsUnramDihedral (P.evenClass h) := by
  have hκ := isSmoothChar_unramQuadChar (K := K)
  have hP : (P.twist (unramQuadChar K) hκ).Iso P := by
    rw [P.twist_unramQuadChar hu]
    exact Iso.refl P
  have hD : (h.some.twist (unramQuadChar K) hκ).rep.Iso h.some.rep :=
    EvenDatum.rep_iso_of_iso (P := P.twist (unramQuadChar K) hκ) hP _ _
  exact isUnramDihedral_mk_of_iso (P.evenRep h) ((h.some.twist_rep_iso _ hκ).trans hD)

end TamePair

end LocalGL2

end Langlands
