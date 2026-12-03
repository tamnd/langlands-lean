/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.EvenLevelNormal
import Langlands.Local.EvenLevelPairs
import Langlands.Local.LevelZeroUncovered

/-!
# Data of even level

Let $(L/K, \xi)$ be a pair with $\xi = \xi_0 \otimes \chi_L$ for a minimal character $\xi_0$ of even level $n = 2m \ge 2$. An *even datum* for $(L/K, \xi)$ records the choices that give the representation $\pi_\xi$ of BH §19.3: a character $\psi$ of $K$ of level one, an adapted basis $v$ of $L$, an element $\alpha$ compatible with $\xi_0$, and a normalized type $\Lambda_0$ of $J_\alpha = L^\times U^m_{\mathfrak{A}}$. The representation of the datum is $(c\text{-}\mathrm{Ind}_{J_\alpha}^{GL_2(K)} \Lambda_0) \otimes (\chi \circ \det)$.

## Main definitions

* `Langlands.LocalGL2.EvenDatum`: a datum of even level for $(L/K, \xi)$.
* `Langlands.LocalGL2.EvenDatum.rep`: its representation.
* `Langlands.LocalGL2.EvenDatum.twist`: the twist of a datum by a smooth character of $K^\times$.

## Main results

* `Langlands.LocalGL2.EvenDatum.isUnramifiedExt`: the field of an even datum is unramified over $K$, for each $p$.
* `Langlands.LocalGL2.EvenDatum.rep_props`: the representation is irreducible, admissible and supercuspidal.
* `Langlands.LocalGL2.EvenDatum.hasCentralChar_rep`: its central character is $\xi|_{K^\times}$.
* `Langlands.LocalGL2.EvenDatum.twist_rep_iso`: the twist rule $\pi_D \otimes (\varphi \circ \det) \cong \pi_{D \otimes \varphi}$.
* `Langlands.LocalGL2.EvenDatum.nonempty_of_isMinimal`: a datum exists for $\xi_0 \otimes \chi_L$ when $\xi_0$ is minimal of even level.

## Proof notes

The normalized type comes from `Langlands.LocalGL2.exists_evenType_detNormal`. The condition $\det \Lambda_0(x) = \xi_0(x)^{\dim \Lambda_0}$ on $L^\times$ replaces the trace condition of BH 19.3: it pins down $\Lambda_0$ up to isomorphism, see `Langlands.LocalGL2.evenType_equiv_of_detNormal`.

## Still open

* The contragredient rule and the injectivity of $\xi \mapsto \pi_\xi$ (BH §20.2).

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Springer 2006, §19.3.
-/

namespace Langlands.LocalGL2

open Langlands.WeilGroup Langlands.WeilGroup.FiniteExt ValuativeRel Matrix LocalGL1 ChainOrder
  SmoothRep

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- **A datum of even level** for a pair $(L/K, \xi)$ (BH §19.3). It records a character $\psi$ of $K$ of level one, an adapted basis $v$ of $L$, a minimal character $\xi_0$ of even level $n = 2m \ge 2$, a minimal element $\alpha$ compatible with $\xi_0$, a smooth character $\chi$ with $\xi = \xi_0 \otimes \chi_L$, and a normalized type $\Lambda_0$ of $J_\alpha = L^\times U^m_{\mathfrak{A}}$. -/
structure EvenDatum (L : IntermediateField K (AlgebraicClosure K)) [Algebra.IsQuadraticExtension K L]
    (ξ : Lˣ →* ℂˣ) : Type (u + 1) where
  /-- The additive character of level one. -/
  ψ : AddChar K ℂ
  /-- The character $\psi$ has level one. -/
  hψ : IsConductor ψ (-1)
  /-- The chain order. -/
  A : ChainOrder
  /-- The basis of $L$ over $K$. -/
  v : Module.Basis (Fin 2) K L
  /-- The basis is adapted to the chain order. -/
  hv : IsAdapted A v
  /-- The minimal character. -/
  ξ₀ : Lˣ →* ℂˣ
  /-- The level $n$ of $\xi_0$. -/
  n : ℕ
  /-- The level of $\xi_0$ is $n$. -/
  level_eq : level ξ₀ = n
  /-- The element $\alpha$. -/
  α : L
  /-- The matrix of $\alpha$ lies in $\mathfrak{P}^{-n}_{\mathfrak{A}}$. -/
  hα : Algebra.leftMulMatrix v α ∈ radPow K A (-(n : ℤ))
  /-- The character $\xi_0$ is compatible with $\alpha$. -/
  compat : IsCompatible ψ n α ξ₀
  /-- The twisting character. -/
  χ : Kˣ →* ℂˣ
  /-- The character $\xi_0$ is minimal. -/
  minimal : IsMinimal K L ξ₀
  /-- The level of $\xi_0$ is even. -/
  even : 2 * (n / 2) = n
  /-- The level of $\xi_0$ is at least $2$. -/
  pos : 1 ≤ n / 2
  /-- The element $\alpha$ is minimal. -/
  minElt : IsMinimalElt K n α
  /-- The character $\chi$ is smooth. -/
  smooth : IsSmoothChar K χ
  /-- The equation $\xi = \xi_0 \otimes \chi_L$. -/
  eq : ξ = twistChar K L ξ₀ χ
  /-- The space of the type. -/
  W : Type u
  /-- The space of the type is an additive group. -/
  [addCommGroup : AddCommGroup W]
  /-- The space of the type is a complex vector space. -/
  [module : Module ℂ W]
  /-- The space of the type is finite-dimensional. -/
  [finiteDimensional : FiniteDimensional ℂ W]
  /-- The type. -/
  Λ₀ : Representation ℂ (jGroup v hv (n / 2)) W
  /-- The type is irreducible. -/
  irreducible : Λ₀.IsIrreducible
  /-- The restriction of the type to $J^1$ is irreducible. -/
  irreducible_jOne : Representation.IsIrreducible
    (Λ₀.comp ((jOne hv (n / 2)).subgroupOf (jGroup v hv (n / 2))).subtype)
  /-- The type acts on $H^1$ by the character $\theta$. -/
  theta : IsThetaScalar hv ψ hψ hα ξ₀ compat Λ₀
  /-- The type acts on $K^\times$ by $\xi_0$. -/
  central : ∀ c : Kˣ, Λ₀ ⟨Langlands.scalarGL K 2 c, scalarGL_mem_jGroup hv _ c⟩ =
    (ξ₀ (Units.map (algebraMap K L).toMonoidHom c) : ℂ) • 1
  /-- The type is determinant normalized for $\xi_0$. -/
  det : IsDetNormal ξ₀ Λ₀

attribute [instance] EvenDatum.addCommGroup EvenDatum.module EvenDatum.finiteDimensional
  EvenDatum.irreducible

variable {K}

namespace EvenDatum

variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]
  {ξ : Lˣ →* ℂˣ}

/-- The group $J_\alpha = L^\times U^m_{\mathfrak{A}}$ of a datum, $n = 2m$. -/
noncomputable abbrev J (D : EvenDatum K L ξ) : Subgroup (GL (Fin 2) K) :=
  jGroup D.v D.hv (D.n / 2)

/-- The representation $c\text{-}\mathrm{Ind}_{J_\alpha}^{GL_2(K)} \Lambda_0$ of a datum, before the twist. -/
noncomputable abbrev indRep (D : EvenDatum K L ξ) : SmoothRep (GL (Fin 2) K) :=
  cIndRep D.J D.Λ₀

/-- The representation $\pi_D = (c\text{-}\mathrm{Ind}_{J_\alpha}^{GL_2(K)} \Lambda_0) \otimes (\chi \circ \det)$ of a datum. -/
noncomputable def rep (D : EvenDatum K L ξ) : SmoothRep (GL (Fin 2) K) :=
  D.indRep.twist (detChar K 2 D.χ) (isOpen_ker_detChar K 2 D.χ D.smooth)

/-- The representation $c\text{-}\mathrm{Ind}_{J_\alpha}^{GL_2(K)} \Lambda_0$ is irreducible and supercuspidal. -/
theorem indRep_props (D : EvenDatum K L ξ) :
    D.indRep.IsIrreducible ∧ D.indRep.IsSupercuspidal (scalarGL K 2) :=
  isIrreducible_isSupercuspidal_evenType D.theta D.minElt D.even D.pos

/-- **The representation of a datum** is irreducible, admissible and supercuspidal. -/
theorem rep_props (D : EvenDatum K L ξ) :
    D.rep.IsIrreducible ∧ D.rep.IsAdmissible ∧ D.rep.IsSupercuspidal (scalarGL K 2) := by
  have h1 : D.rep.IsIrreducible := D.indRep_props.1.twist _ _
  exact ⟨h1, isAdmissible_of_isIrreducible _ h1, D.indRep_props.2.twist _ _⟩

/-- The representation $c\text{-}\mathrm{Ind}_{J_\alpha}^{GL_2(K)} \Lambda_0$ has central character $\xi_0|_{K^\times}$. -/
theorem hasCentralChar_indRep (D : EvenDatum K L ξ) :
    D.indRep.HasCentralChar (D.ξ₀.comp (Units.map (algebraMap K L).toMonoidHom)) := fun a f =>
  (cIndRep.ρ_center (scalarGL_mem_center a) (scalarGL_mem_jGroup _ _ a) (D.central a) f).trans
    (Units.smul_def _ _).symm

/-- **The central character of a datum** is $\xi|_{K^\times}$. -/
theorem hasCentralChar_rep (D : EvenDatum K L ξ) :
    D.rep.HasCentralChar (ξ.comp (Units.map (algebraMap K L).toMonoidHom)) := by
  have he : ξ.comp (Units.map (algebraMap K L).toMonoidHom) =
      D.ξ₀.comp (Units.map (algebraMap K L).toMonoidHom) * D.χ ^ 2 := by
    refine MonoidHom.ext fun z => ?_
    rw [MonoidHom.mul_apply, MonoidHom.pow_apply, ← twistChar_comp_algebraMap, ← D.eq]
  rw [he]
  exact D.hasCentralChar_indRep.twist_detChar D.χ _

/-- The twist of a datum by a smooth character $\varphi$ of $K^\times$: a datum for $\xi \otimes \varphi_L$, with the character $\chi \varphi$ in place of $\chi$. -/
noncomputable def twist (D : EvenDatum K L ξ) (φ : Kˣ →* ℂˣ) (hφ : IsSmoothChar K φ) :
    EvenDatum K L (twistChar K L ξ φ) :=
  { D with
    χ := D.χ * φ
    smooth := LocalGL1.isSmoothChar_mul D.smooth hφ
    eq := by
      rw [← twistChar_twistChar]
      exact congrArg (twistChar K L · φ) D.eq }

/-- **The twist rule** (BH §19): $\pi_D \otimes (\varphi \circ \det) \cong \pi_{D \otimes \varphi}$. -/
theorem twist_rep_iso (D : EvenDatum K L ξ) (φ : Kˣ →* ℂˣ) (hφ : IsSmoothChar K φ) :
    (D.rep.twist (detChar K 2 φ) (isOpen_ker_detChar K 2 φ hφ)).Iso (D.twist φ hφ).rep := by
  have ho := isOpen_ker_detChar K 2 D.χ D.smooth
  have hφo := isOpen_ker_detChar K 2 φ hφ
  have heq : detChar K 2 D.χ * detChar K 2 φ = detChar K 2 (D.χ * φ) := by
    refine MonoidHom.ext fun g => ?_
    simp [detChar]
  exact (D.indRep.twist_twist_iso _ ho _ hφo (isOpen_ker_mul ho hφo)).trans
    (D.indRep.twist_congr_iso _ _ _ heq)

/-- The same datum, seen as a datum for an equal character $\xi'$. -/
noncomputable def congrChar {ξ' : Lˣ →* ℂˣ} (D : EvenDatum K L ξ) (h : ξ = ξ') :
    EvenDatum K L ξ' :=
  { D with eq := h ▸ D.eq }

/-- The representation of `EvenDatum.congrChar` is the representation of the datum. -/
theorem congrChar_rep {ξ' : Lˣ →* ℂˣ} (D : EvenDatum K L ξ) (h : ξ = ξ') :
    (D.congrChar h).rep = D.rep :=
  rfl

/-- **An even datum has an unramified field.** The element $\alpha$ of the datum is minimal of even level. Over a ramified extension a minimal element has odd level (`Langlands.LocalGL2.IsMinimalElt.odd_of_ramIdx_eq_two`), so $L/K$ is unramified. This holds for each residue characteristic. -/
theorem isUnramifiedExt (D : EvenDatum K L ξ) : IsUnramifiedExt K L := by
  rcases ramIdx_eq_one_or_two K L with h | h
  · exact isUnramifiedExt_iff_ramIdx.2 h
  · obtain ⟨k, hk⟩ := D.minElt.odd_of_ramIdx_eq_two h
    have := D.even
    omega

end EvenDatum

variable {L : IntermediateField K (AlgebraicClosure K)} [Algebra.IsQuadraticExtension K L]

/-- **Data of even level exist** (BH §19.3). Let $L/K$ be tamely ramified and separable, let $\psi$ be a character of $K$ of level one and let $\xi_0$ be a minimal character of $L^\times$ of even level $n \ge 2$. There is an even datum for $(L/K, \xi_0)$. -/
theorem EvenDatum.nonempty_of_isMinimal [Algebra.IsSeparable K L] (ht : IsTameQuadratic K L)
    {ψ : AddChar K ℂ} (hψ : IsConductor ψ (-1)) {ξ₀ : Lˣ →* ℂˣ} (hξ : IsMinimal K L ξ₀) (heven : Even (level ξ₀))
    (hn : 1 ≤ level ξ₀) : Nonempty (EvenDatum K L ξ₀) := by
  obtain ⟨α, hα0, hord, hαξ⟩ := hξ.admissible.exists_alpha ht hψ hn
  have hcomp : IsCompatible ψ (level ξ₀) α ξ₀ := fun y hy =>
    hαξ _ (mem_unitFilt.1 hy).2 y (by ring)
  have hu := hξ.isUnramifiedExt_of_even ht heven
  have hα := (isSimpleStratum_unramBasis hu hn hord
    (hξ.alpha_not_mem hu hψ hn (mem_ordBall_of_le hα0 hord.ge) hαξ)).mem
  have hmin := hξ.isMinimalElt_unram hu hψ hn hα0 hord hαξ
  have hn2 : 2 * (level ξ₀ / 2) = level ξ₀ := by
    obtain ⟨k, hk⟩ := heven
    omega
  have hm : 1 ≤ level ξ₀ / 2 := by
    obtain ⟨k, hk⟩ := heven
    omega
  obtain ⟨W, _, _, Λ, hfd, hirr, hirr1, hθ, hz, hd⟩ := exists_evenType_detNormal
    (isAdapted_unramBasis hu) ψ hψ hα ξ₀ hcomp (Or.inr hu) hmin hn2 hm
  exact ⟨{
    ψ := ψ
    hψ := hψ
    A := _
    v := _
    hv := isAdapted_unramBasis hu
    ξ₀ := ξ₀
    n := level ξ₀
    level_eq := rfl
    α := α
    hα := hα
    compat := hcomp
    χ := 1
    minimal := hξ
    even := hn2
    pos := hm
    minElt := hmin
    smooth := isSmoothChar_one'
    eq := (twistChar_one ξ₀).symm
    W := W
    Λ₀ := Λ
    irreducible := hirr
    irreducible_jOne := hirr1
    theta := hθ
    central := hz
    det := hd }⟩

/-- **Data of even level exist for twists** (BH §19.3). Let $L/K$ be tamely ramified and separable, let $\psi$ be a character of $K$ of level one, let $\xi_0$ be minimal of even level $n \ge 2$ and $\chi$ a smooth character of $K^\times$. There is an even datum for $(L/K, \xi_0 \otimes \chi_L)$. -/
theorem EvenDatum.nonempty_of_twistChar [Algebra.IsSeparable K L] (ht : IsTameQuadratic K L)
    {ψ : AddChar K ℂ} (hψ : IsConductor ψ (-1)) {ξ₀ : Lˣ →* ℂˣ} (hξ : IsMinimal K L ξ₀) (heven : Even (level ξ₀))
    (hn : 1 ≤ level ξ₀) {χ : Kˣ →* ℂˣ} (hχ : IsSmoothChar K χ) :
    Nonempty (EvenDatum K L (twistChar K L ξ₀ χ)) := by
  obtain ⟨D⟩ := EvenDatum.nonempty_of_isMinimal ht hψ hξ heven hn
  exact ⟨D.twist χ hχ⟩

end Langlands.LocalGL2
