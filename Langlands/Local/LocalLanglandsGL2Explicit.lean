/-
Copyright (c) 2026 The langlands-lean authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Langlands.Local.LocalLanglandsOdd
import Langlands.Statements.LocalLanglands

/-!
# The local Langlands correspondence for $GL_2$ with its explicit form, $p$ odd

Let $K$ be a nonarchimedean local field with $2 \ne 0$ in the residue field $k_K$. This file proves the body of `Langlands.LocalLanglandsGL2` for $K$. So there is a bijection $\mathrm{rec} : \mathrm{Irr}(GL_2(K)) \to \mathrm{WD}_2(W_K)$ with the conditions of `Langlands.IsLanglandsMap`, with the explicit form on the subrepresentations of the principal series, and such that $\pi$ is supercuspidal exactly when $\mathrm{rec}(\pi)$ is irreducible.

## Main results

* `Langlands.LocalGL2.IsNSEquiv`: the properties of a bijection off the supercuspidal classes, as in `Langlands.LocalGL2.NonSupercuspidalLLC`.
* `Langlands.LocalGL2.isNSEquiv_nsEquiv`: the explicit bijection `Langlands.LocalGL2.nsEquiv` has these properties.
* `Langlands.LocalGL2.exists_isLanglandsMap_two_of_isNSEquiv`: the glued bijection is a Langlands map, it is $e$ off the supercuspidal classes, and it sends the supercuspidal classes to irreducible classes.
* `Langlands.localLanglandsGL2_of_two_ne_zero`: the body of `Langlands.LocalLanglandsGL2` for $K$ with $2 \ne 0$ in $k_K$.
* `Langlands.LocalLanglandsGL2Dyadic`: the body of `Langlands.LocalLanglandsGL2` for residue characteristic $2$.
* `Langlands.localLanglandsGL2_of_dyadic`, `Langlands.localLanglandsGL2_iff_dyadic`: `Langlands.LocalLanglandsGL2` holds exactly when its dyadic case holds.

## Proof notes

The proof of `Langlands.LocalGL2.exists_isLanglandsMap_two` takes the bijection $e$ from the existential statement `Langlands.LocalGL2.NonSupercuspidalLLC`, so its explicit form is lost. Here we fix $e$ to be `Langlands.LocalGL2.nsEquiv` and redo the gluing with this $e$. On a class that is not supercuspidal, $\mathrm{rec}$ is then `Langlands.LocalGL2.psParam` of an inducing pair $(\chi_1, \chi_2)$, which is the class of the model `Langlands.LocalGL2.wdModel` for $\varphi_i = \chi_i \circ \mathrm{art}_K^{-1}$. A character $\varphi_i$ that corresponds to $\chi_i$ through $\mathrm{art}_K$ is equal to $\chi_i \circ \mathrm{art}_K^{-1}$, and the Steinberg condition is the same on both sides. For the last clause: a supercuspidal class goes to the class of a tame parameter, which is irreducible. A class that is not supercuspidal lies in a principal series and goes to the class of a model, which is not irreducible.

## Still open

* The case $p = 2$, that is `Langlands.LocalLanglandsGL2Dyadic`. It needs the wild supercuspidal types, the exhaustion for dyadic fields and the dyadic Galois side.

## References

* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, Grundlehren 335, Springer, 2006.
* H. Jacquet and R. P. Langlands, *Automorphic forms on GL(2)*, Lecture Notes in Math. 114, Springer, 1970.
-/

universe u

namespace Langlands

open Langlands.WeilGroup Langlands.WeilGroup.FiniteExt ValuativeRel

namespace LocalGL2

open LocalGL1

section Explicit

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

attribute [local instance] TamePair.quad TamePair.sep

variable (K) in
/-- The properties of a bijection $e$ from the classes that are not supercuspidal to the classes that are not irreducible, as in `Langlands.LocalGL2.NonSupercuspidalLLC`: central characters, twists, contragredients and L-factors, and the stability of the domain under twists and contragredients. -/
def IsNSEquiv (art : Kˣ ≃ₜ* WeilGroup.Ab K)
    (e : {x // x ∉ scClasses K} ≃ {y // y ∉ irrClasses K}) : Prop :=
  (∀ (π : IrrRep (GL (Fin 2) K)) (hπ : IrrSmooth.mk π ∉ scClasses K) (ω : Kˣ →* ℂˣ),
      π.1.HasCentralChar ω → ∀ ρ : WeilDeligneRep K 2, WDIso.mk ρ = (e ⟨_, hπ⟩).1 →
        CharCorrespond K art ω ρ.det) ∧
    (∀ x (hx : x ∉ scClasses K) y (hy : y ∉ scClasses K) (χ : Kˣ →* ℂˣ)
      (hχ : IsSmoothChar K χ),
      IrrSmooth.IsTwist y x (detChar K 2 χ) (isOpen_ker_detChar K 2 χ hχ) →
        ∀ φ : WeilGroup K →* ℂˣ, CharCorrespond K art χ φ →
          WDIso.IsTwist (e ⟨y, hy⟩).1 (e ⟨x, hx⟩).1 φ) ∧
    (∀ x (hx : x ∉ scClasses K) y (hy : y ∉ scClasses K), IrrSmooth.IsContragredient y x →
      WDIso.IsDual (e ⟨y, hy⟩).1 (e ⟨x, hx⟩).1) ∧
    (∀ (π : IrrRep (GL (Fin 2) K)) (hπ : IrrSmooth.mk π ∉ scClasses K)
      (ρ : WeilDeligneRep K 2), WDIso.mk ρ = (e ⟨_, hπ⟩).1 → IsGJLFactor K π.1 ρ.lFactor) ∧
    (∀ x y (χ : Kˣ →* ℂˣ) (hχ : IsSmoothChar K χ), x ∉ scClasses K →
      IrrSmooth.IsTwist y x (detChar K 2 χ) (isOpen_ker_detChar K 2 χ hχ) → y ∉ scClasses K) ∧
    ∀ x y, x ∉ scClasses K → IrrSmooth.IsContragredient y x → y ∉ scClasses K

/-- **The explicit bijection off the supercuspidal classes.** For a local Artin map $\mathrm{art}_K$, the bijection `Langlands.LocalGL2.nsEquiv` has the properties `Langlands.LocalGL2.IsNSEquiv`. The proof is the one of `Langlands.LocalGL2.nonSupercuspidalLLC_of_inputs`, with the bijection kept explicit. -/
theorem isNSEquiv_nsEquiv (art : Kˣ ≃ₜ* WeilGroup.Ab K) (hart : IsLocalArtinMap K art)
    (h : NonSupercuspidalInputs K) : IsNSEquiv K art (nsEquiv art hart h) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π hπ ω hω ρ hρ
    obtain ⟨χ₁, χ₂, h₁, h₂, hh⟩ := exists_hasHom h π hπ
    rw [nsEquiv_apply, nsMap_eq art hart h _ π rfl h₁ h₂ hh] at hρ
    have := π.2.1.1
    rw [eq_of_hasCentralChar hω (hasCentralChar_of_hasHom π hh),
      ← WeilDeligneRep.det_eq_of_iso (Quotient.exact hρ), det_wdModel, ← weilChar_mul]
    exact charCorrespond_weilChar K art _
  · rintro x hx y hy χ hχ ⟨π, π', rfl, rfl, hiso⟩ φ hφ
    obtain ⟨χ₁, χ₂, h₁, h₂, hh⟩ := exists_hasHom h π hx
    have hh' := hasHom_of_iso hiso (hasHom_twist π.1 hχ hh)
    rw [nsEquiv_apply, nsEquiv_apply, nsMap_eq art hart h ⟨_, hx⟩ π rfl h₁ h₂ hh,
      nsMap_eq art hart h _ π' rfl (isSmoothChar_mul h₁ hχ) (isSmoothChar_mul h₂ hχ) hh', psParam,
      psParam, eq_weilChar_of_charCorrespond art hφ,
      mk_wdModel_congr (weilChar_mul art χ₁ χ) (weilChar_mul art χ₂ χ) _ _
        (isOpen_ker_mul (isOpen_ker_weilChar art h₁) (isOpen_ker_weilChar art hχ))
        (isOpen_ker_mul (isOpen_ker_weilChar art h₂) (isOpen_ker_weilChar art hχ))]
    exact isTwist_wdModel _ _ _ _ _ (isOpen_ker_weilChar art hχ)
  · rintro x hx y hy ⟨π, π', rfl, rfl, hiso⟩
    obtain ⟨χ₁, χ₂, h₁, h₂, hh⟩ := exists_hasHom h π hx
    have hh' := h.contragredient χ₁ χ₂ h₁ h₂ π π' hh hiso
    rw [nsEquiv_apply, nsEquiv_apply, nsMap_eq art hart h ⟨_, hx⟩ π rfl h₁ h₂ hh,
      nsMap_eq art hart h _ π' rfl (LocalGL2.isSmoothChar_inv h₂) (LocalGL2.isSmoothChar_inv h₁) hh',
      psParam, psParam,
      mk_wdModel_congr (weilChar_inv art χ₂) (weilChar_inv art χ₁) _ _
        (isOpen_ker_inv (isOpen_ker_weilChar art h₂)) (isOpen_ker_inv (isOpen_ker_weilChar art h₁))]
    exact isDual_wdModel _ _ _ _
  · intro π hπ ρ hρ
    obtain ⟨χ₁, χ₂, h₁, h₂, hh⟩ := exists_hasHom h π hπ
    rw [nsEquiv_apply, nsMap_eq art hart h _ π rfl h₁ h₂ hh] at hρ
    rw [lFactor_of_mk_eq_psParam art hart h₁ h₂ hρ]
    exact h.lFactor χ₁ χ₂ h₁ h₂ π hh
  · rintro x y χ hχ hx ⟨π, π', rfl, rfl, hiso⟩
    obtain ⟨χ₁, χ₂, h₁, h₂, hh⟩ := exists_hasHom h π hx
    exact notMem_scClasses_of_hasHom h π' (isSmoothChar_mul h₁ hχ) (isSmoothChar_mul h₂ hχ)
      (hasHom_of_iso hiso (hasHom_twist π.1 hχ hh))
  · rintro x y hx ⟨π, π', rfl, rfl, hiso⟩
    obtain ⟨χ₁, χ₂, h₁, h₂, hh⟩ := exists_hasHom h π hx
    exact notMem_scClasses_of_hasHom h π' (LocalGL2.isSmoothChar_inv h₂)
      (LocalGL2.isSmoothChar_inv h₁) (h.contragredient χ₁ χ₂ h₁ h₂ π π' hh hiso)

/-- **The glued Langlands map with a fixed bijection off the supercuspidal classes.** Let $p \ne 2$, and let $e$ be a bijection from the classes that are not supercuspidal to the classes that are not irreducible with the properties `Langlands.LocalGL2.IsNSEquiv`. Given the other published inputs, there is a bijection $\mathrm{rec}$ with the conditions of `Langlands.IsLanglandsMap` that is $e$ off the supercuspidal classes and sends each supercuspidal class to an irreducible class. The proof is the one of `Langlands.LocalGL2.exists_isLanglandsMap_two`. -/
theorem exists_isLanglandsMap_two_of_isNSEquiv (art : Kˣ ≃ₜ* WeilGroup.Ab K)
    (hart : IsLocalArtinMap K art) (hp : (2 : 𝓀[K]) ≠ 0) (hartin : ArtinCompat K)
    (htame : TameParametrizationGL2 K) (hgal : GaloisTameParametrization K) (hrect : Rectifier K)
    (hL : SupercuspidalLFactor K) (e : {x // x ∉ scClasses K} ≃ {y // y ∉ irrClasses K})
    (he : IsNSEquiv K art e) :
    ∃ rec : IrrSmooth (GL (Fin 2) K) ≃ WDIso K 2, IsLanglandsMap K art 2 rec ∧
      (∀ x (hx : x ∉ scClasses K), rec x = (e ⟨x, hx⟩).1) ∧
      ∀ x ∈ scClasses K, rec x ∈ irrClasses K := by
  obtain ⟨pi, hpa, hpb, hpc, hpd, hpe, hpf⟩ := htame hp
  obtain ⟨Δ, hΔ, hres, hinj, hsurj, htw, hinv⟩ := hrect hp
  obtain ⟨gsurj, gfield⟩ := hgal hp
  obtain ⟨ec, et, ed, el, ecl1, ecl2⟩ := he
  have hconj : ∀ (L : IntermediateField K (AlgebraicClosure K)) [Algebra.IsQuadraticExtension K L]
      [Algebra.IsSeparable K L], ArtinConjCompat K L := fun L _ _ => (hartin L).1
  let R : TamePair K → TamePair K := TamePair.rectify Δ hΔ
  let g : Quotient (TamePair.setoid (K := K)) → IrrSmooth (GL (Fin 2) K) :=
    Quotient.lift (fun P => pi (R P)) (fun P Q hPQ => (hpc _ _).2 ((hinj P Q).2 hPQ))
  let f : Quotient (TamePair.setoid (K := K)) → WDIso K 2 :=
    Quotient.lift (fun P => WDIso.mk P.param) (fun P Q hPQ => (mk_param_eq_iff hconj gfield P Q).2 hPQ)
  have hg : Function.Injective g := by
    intro a b hab
    induction a using Quotient.ind
    induction b using Quotient.ind
    exact Quotient.sound ((hinj _ _).1 ((hpc _ _).1 hab))
  have hf : Function.Injective f := by
    intro a b hab
    induction a using Quotient.ind
    induction b using Quotient.ind
    exact Quotient.sound ((mk_param_eq_iff hconj gfield _ _).1 hab)
  have hgS : ∀ x, x ∈ scClasses K ↔ ∃ t, g t = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨Q, hQ⟩ := hpb x hx
      obtain ⟨P, hP⟩ := hsurj Q
      exact ⟨Quotient.mk _ P, ((hpc _ _).2 hP).trans hQ⟩
    · rintro ⟨t, rfl⟩
      induction t using Quotient.ind
      exact hpa _
  have hfI : ∀ y, y ∈ irrClasses K ↔ ∃ t, f t = y := by
    intro y
    constructor
    · rintro ⟨ρ, rfl, hρ⟩
      obtain ⟨P, hP⟩ := gsurj ρ hρ
      exact ⟨Quotient.mk _ P, Quotient.sound (Setoid.symm (hP _ (isLocalArtinMap_artOf P.L)))⟩
    · rintro ⟨t, rfl⟩
      induction t using Quotient.ind
      rename_i P
      exact ⟨P.param, rfl, isIrreducible_tameParam (hconj P.L) (isLocalArtinMap_artOf P.L) P.adm⟩
  obtain ⟨rec, hrg, hre⟩ := exists_equiv_glue _ _ g f hg hf hgS hfI e
  have hrg' : ∀ P, rec (pi (R P)) = WDIso.mk P.param := fun P => hrg (Quotient.mk _ P)
  have hS : ∀ x ∈ scClasses K, ∃ P, x = pi (R P) ∧ rec x = WDIso.mk P.param := by
    intro x hx
    obtain ⟨t, rfl⟩ := (hgS x).1 hx
    induction t using Quotient.ind
    rename_i P
    exact ⟨P, rfl, hrg' P⟩
  refine ⟨rec, ⟨?_, ?_, ?_, ?_⟩, hre, fun x hx => ?_⟩
  · intro π ω hω ρ hρ
    by_cases hx : IrrSmooth.mk π ∈ scClasses K
    · obtain ⟨P, hxP, hrP⟩ := hS _ hx
      rw [hrP] at hρ
      have hiso : ρ.Iso P.param := Quotient.exact hρ
      have := π.2.1.1
      have hω' := eq_of_hasCentralChar hω (hpd (R P) π hxP)
      have h2 : (R P).ξ.comp (Units.map (algebraMap K (R P).L).toMonoidHom) =
          quadChar P.L art * P.ξ.comp (Units.map (algebraMap K P.L).toMonoidHom) := by
        rw [← hres P art hart]
        rfl
      rw [← WeilDeligneRep.det_eq_of_iso hiso, hω', h2]
      exact det_tameParam (hartin P.L).2.2 hart (isLocalArtinMap_artOf P.L) P.ξ P.adm.smooth
    · rw [hre _ hx] at hρ
      exact ec π hx ω hω ρ hρ
  · intro x y χ hχ hxy φ hφ
    by_cases hx : x ∈ scClasses K
    · obtain ⟨P, rfl, hrP⟩ := hS _ hx
      have hy : y = pi (R (P.twist χ hχ)) :=
        (hpe (R P) χ hχ y hxy).trans ((hpc _ _).2 (htw P χ hχ)).symm
      subst hy
      rw [hrP, hrg']
      exact tameParam_isTwist (hartin P.L).2.1 hart (isLocalArtinMap_artOf P.L) P.adm.smooth hχ hφ
    · have hy := ecl1 x y χ hχ hx hxy
      rw [hre _ hx, hre _ hy]
      exact et x hx y hy χ hχ hxy φ hφ
  · intro x y hxy
    by_cases hx : x ∈ scClasses K
    · obtain ⟨P, rfl, hrP⟩ := hS _ hx
      have hy : y = pi (R P.inv) := (hpf (R P) y hxy).trans ((hpc _ _).2 (hinv P)).symm
      subst hy
      rw [hrP, hrg']
      exact tameParam_isDual (artOf P.L) P.adm.smooth P.inv.adm.smooth
    · have hy := ecl2 x y hx hxy
      rw [hre _ hx, hre _ hy]
      exact ed x hx y hy hxy
  · intro π ρ hρ
    by_cases hx : IrrSmooth.mk π ∈ scClasses K
    · obtain ⟨P, -, hrP⟩ := hS _ hx
      rw [hrP] at hρ
      have hiso : P.param.Iso ρ := Setoid.symm (Quotient.exact hρ)
      have hirr := isIrreducible_of_iso hiso
        (isIrreducible_tameParam (hconj P.L) (isLocalArtinMap_artOf P.L) P.adm)
      rw [lFactor_eq_one_of_isIrreducible hirr]
      exact hL π hx
    · rw [hre _ hx] at hρ
      exact el π hx ρ hρ
  · obtain ⟨t, rfl⟩ := (hgS x).1 hx
    rw [hrg]
    exact (hfI _).2 ⟨t, rfl⟩

end Explicit

end LocalGL2

open LocalGL1 LocalGL2 in
open scoped Classical in
/-- **The local Langlands correspondence for $GL_2$ with its explicit form, $p$ odd** (Kutzko 1980, Bushnell and Henniart, Chapter 8). Let $K$ be a nonarchimedean local field with $2 \ne 0$ in $k_K$, and let $\mathrm{art}_K$ be a local Artin map. There is a bijection $\mathrm{rec} : \mathrm{Irr}(GL_2(K)) \to \mathrm{WD}_2(W_K)$ with the conditions of `Langlands.IsLanglandsMap` such that:

* if $\pi$ is a subrepresentation of $\mathrm{Ind}(\chi_1, \chi_2)$ and $\varphi_i$ corresponds to $\chi_i$ through $\mathrm{art}_K$, then $\mathrm{rec}(\pi)$ is $r = \varphi_1 \oplus \varphi_2$, with $N = E_{12}$ if $\chi_1 = \chi_2 |\cdot|$ and $N = 0$ otherwise;
* $\pi$ is supercuspidal exactly when $\mathrm{rec}(\pi)$ is irreducible.

This is the body of `Langlands.LocalLanglandsGL2` for $K$. -/
theorem localLanglandsGL2_of_two_ne_zero (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hp : (2 : 𝓀[K]) ≠ 0)
    (art : Kˣ ≃ₜ* WeilGroup.Ab K) (hart : IsLocalArtinMap K art) :
    ∃ rec : IrrSmooth (GL (Fin 2) K) ≃ WDIso K 2, IsLanglandsMap K art 2 rec ∧
      (∀ (π : IrrRep (GL (Fin 2) K)) (χ₁ χ₂ : Kˣ →* ℂˣ), IsSmoothChar K χ₁ → IsSmoothChar K χ₂ →
        π.1.HasHom (principalSeries K χ₁ χ₂) →
          ∀ φ₁ φ₂ : WeilGroup K →* ℂˣ, CharCorrespond K art χ₁ φ₁ → CharCorrespond K art χ₂ φ₂ →
            ∃ ρ : WeilDeligneRep K 2, WDIso.mk ρ = rec (IrrSmooth.mk π) ∧
              (∀ w, (ρ.r w : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![(φ₁ w : ℂ), φ₂ w]) ∧
              ρ.N = if ∀ x : Kˣ, (χ₁ x : ℂ) = χ₂ x * (normAbs K x : ℂ) then
                Matrix.single 0 1 1 else 0) ∧
      ∀ π : IrrRep (GL (Fin 2) K), π.1.IsSupercuspidal (scalarGL K 2) ↔
        ∀ ρ : WeilDeligneRep K 2, WDIso.mk ρ = rec (IrrSmooth.mk π) → ρ.IsIrreducible := by
  have hns : NonSupercuspidalInputs K := nonSupercuspidalInputs_holds
  obtain ⟨rec, hrec, hre, hsc⟩ := exists_isLanglandsMap_two_of_isNSEquiv art hart hp
    (artinCompat_holds K) (tameParametrizationGL2 K) (galoisTameParametrization_holds K)
    (rectifier_holds (K := K)) (supercuspidalLFactor_holds K) (nsEquiv art hart hns)
    (isNSEquiv_nsEquiv art hart hns)
  -- On a subrepresentation of $\mathrm{Ind}(\chi_1, \chi_2)$, `rec` is `psParam`.
  have hps : ∀ (π : IrrRep (GL (Fin 2) K)) (χ₁ χ₂ : Kˣ →* ℂˣ) (h₁ : IsSmoothChar K χ₁)
      (h₂ : IsSmoothChar K χ₂), π.1.HasHom (principalSeries K χ₁ χ₂) →
        rec (IrrSmooth.mk π) = psParam art χ₁ χ₂ h₁ h₂ := by
    intro π χ₁ χ₂ h₁ h₂ hh
    have hx := notMem_scClasses_of_hasHom hns π h₁ h₂ hh
    rw [hre _ hx, nsEquiv_apply, nsMap_eq art hart hns _ π rfl h₁ h₂ hh]
  refine ⟨rec, hrec, ?_, ?_⟩
  · intro π χ₁ χ₂ h₁ h₂ hh φ₁ φ₂ hφ₁ hφ₂
    obtain rfl := eq_weilChar_of_charCorrespond art hφ₁
    obtain rfl := eq_weilChar_of_charCorrespond art hφ₂
    refine ⟨wdModel K (weilChar K art χ₁) (weilChar K art χ₂) (isOpen_ker_weilChar art h₁)
      (isOpen_ker_weilChar art h₂), (hps π χ₁ χ₂ h₁ h₂ hh).symm, fun w => wdModel_r _ _ _ _ w, ?_⟩
    rw [wdModel_N]
    exact if_congr (isStW_weilChar_iff art hart χ₁ χ₂) rfl rfl
  · intro π
    constructor
    · intro hπ ρ hρ
      obtain ⟨ρ', hρ', hirr⟩ := hsc _ ⟨π, rfl, hπ⟩
      exact isIrreducible_of_iso (Quotient.exact (hρ'.trans hρ.symm)) hirr
    · intro hirr
      by_contra hπ
      obtain ⟨χ₁, χ₂, h₁, h₂, hh⟩ := hns.exhaustion π hπ
      exact not_isIrreducible_wdModel _ _ _ _ (hirr _ (hps π χ₁ χ₂ h₁ h₂ hh).symm)

open scoped Classical in
/-- **The dyadic case of the local Langlands correspondence for $GL_2$.** This is the body of `Langlands.LocalLanglandsGL2` for the local fields $K$ with $2 = 0$ in the residue field $k_K$, that is with residue characteristic $2$. It is the named hypothesis of `Langlands.localLanglandsGL2_of_dyadic`. -/
def LocalLanglandsGL2Dyadic : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K],
    (2 : 𝓀[K]) = 0 → ∀ (art : Kˣ ≃ₜ* WeilGroup.Ab K), IsLocalArtinMap K art →
      ∃ rec : IrrSmooth (GL (Fin 2) K) ≃ WDIso K 2, IsLanglandsMap K art 2 rec ∧
        (∀ (π : IrrRep (GL (Fin 2) K)) (χ₁ χ₂ : Kˣ →* ℂˣ), IsSmoothChar K χ₁ → IsSmoothChar K χ₂ →
          π.1.HasHom (principalSeries K χ₁ χ₂) →
            ∀ φ₁ φ₂ : WeilGroup K →* ℂˣ, CharCorrespond K art χ₁ φ₁ → CharCorrespond K art χ₂ φ₂ →
              ∃ ρ : WeilDeligneRep K 2, WDIso.mk ρ = rec (IrrSmooth.mk π) ∧
                (∀ w, (ρ.r w : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![(φ₁ w : ℂ), φ₂ w]) ∧
                ρ.N = if ∀ x : Kˣ, (χ₁ x : ℂ) = χ₂ x * (normAbs K x : ℂ) then
                  Matrix.single 0 1 1 else 0) ∧
        ∀ π : IrrRep (GL (Fin 2) K), π.1.IsSupercuspidal (scalarGL K 2) ↔
          ∀ ρ : WeilDeligneRep K 2, WDIso.mk ρ = rec (IrrSmooth.mk π) → ρ.IsIrreducible

/-- **The local Langlands correspondence for $GL_2$, modulo the dyadic case.** The statement `Langlands.LocalLanglandsGL2` holds for all $p$ if it holds for residue characteristic $2$: the case $2 \ne 0$ in $k_K$ is `Langlands.localLanglandsGL2_of_two_ne_zero`. -/
theorem localLanglandsGL2_of_dyadic (h : LocalLanglandsGL2Dyadic.{u}) :
    LocalLanglandsGL2.{u} := by
  intro K _ _ _ _ art hart
  by_cases hp : (2 : 𝓀[K]) = 0
  · exact h K hp art hart
  · exact localLanglandsGL2_of_two_ne_zero K hp art hart

/-- `Langlands.LocalLanglandsGL2` is equivalent to its dyadic case. -/
theorem localLanglandsGL2_iff_dyadic : LocalLanglandsGL2.{u} ↔ LocalLanglandsGL2Dyadic.{u} :=
  ⟨fun h K _ _ _ _ _ art hart => h K art hart, localLanglandsGL2_of_dyadic⟩

end Langlands
