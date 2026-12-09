# Changelog

All changes that a user can see are in this file. The format follows Keep a Changelog, and the versions follow Semantic Versioning.

## Unreleased

### Added

- The rectifier on the pairs with a tame field, for each p: the statement `LocalGL2.RectifierTame` and its proof `LocalGL2.rectifierTame_holds`. For an unramified field the character R_L is `LocalGL2.rectUnr` composed with the norm (`LocalGL2.rectUnr_normUnits_restrict`, `LocalGL2.rectUnr_normUnits_le_ker`), so it needs no hypothesis on p.

- The field of a stratum on the maximal order from a root of its characteristic polynomial, for each p: `LocalGL2.exists_field_of_maximal_root` gives L = K(gamma), quadratic, separable and unramified over K, with gamma minimal and a basis of L adapted to the maximal order (`LocalGL2.exists_adapted_of_maximal_root`). The proof uses no square root. New lemma `LocalGL2.mem_ordBall_of_root`.
- The Galois inputs hold for each p (`LocalGL2.galoisTameInputs_holds`). The parameter map is injective on the pairs whose fields are tame over K, for each p: `LocalGL2.eq_of_tameParam_iso_of_isTameQuadratic` and `LocalGL2.TamePair.mk_param_eq_iff_of_isTameQuadratic`. For p = 2 both fields are unramified, and the proof uses the uniqueness of the unramified quadratic extension.
- The parameter of an unramified pair is fixed by the twist with the unramified quadratic character kappa_u, for each p: `LocalGL2.TamePair.isTwist_param_self`, `LocalGL2.TamePair.isUnramImprimitive_param` and `LocalGL2.TamePair.isImprimitive_param`, in the new file `GaloisUnramified`. The proof uses that kappa_u is trivial on the norms from an unramified quadratic extension (`LocalGL2.unramQuadChar_normUnits`).
- Clifford theory for the unramified quadratic twist, for each p: an irreducible parameter whose class is fixed by the twist with kappa_u is sigma(P) for a pair P with an unramified field (`LocalGL2.exists_unramPair_of_isUnramImprimitive`). New lemmas `LocalGL2.mem_lineStab_of_commute_mat` and `LocalGL2.exists_tamePair_of_line_stab`, the Clifford theorem with the stabilizer of the line.
- The class of an unramified pair is unramified dihedral, for each p: `LocalGL2.TamePair.isUnramDihedral_typeParam` for odd level and `LocalGL2.TamePair.isUnramDihedral_evenClass` for even level, in the new file `UnramDihedral`.
- New file `Langlands/Local/DyadicRamGlue.lean`: `localLanglandsGL2DyadicRamified_of_ramifiedAt` reduces `LocalLanglandsGL2DyadicRamified` to `LocalLanglandsGL2DyadicRamifiedAt`, one bijection for each ramified quadratic character kappa (`LocalGL2.IsRamQuadChar`). The bijections are glued by a choice of kappa in the stabilizer of a class (`LocalGL2.ramStab`, `LocalGL2.ramStabW`, `LocalGL2.ramGlueEquiv`, `LocalGL2.isClassEquiv_ramGlueEquiv`); each bijection keeps the stabilizer (`LocalGL2.ramStabW_apply`).
- New file `Langlands/Local/GaloisRamified.lean`: Clifford theory for any quadratic character of W_K at p = 2. An irreducible parameter fixed by a nontrivial quadratic character phi is sigma(L, xi) with W_L = ker phi (`LocalGL2.exists_tamePair_of_isTwist_self`). The admissibility of xi uses that sigma(x)/x is in U^1_L for L/K totally ramified (`LocalGL2.galConjUnits_div_mem_unitFilt_one`). For a ramified quadratic character kappa, `LocalGL2.mem_ramImprimitiveParams_iff` describes `LocalGL2.ramImprimitiveParams` by pairs, and `LocalGL2.TamePair.mk_param_eq_iff_of_restrictSubgroup_eq` gives the injectivity of P to sigma(P) on pairs with the same field, for each p.

### Changed

- `LocalGL2.rect_exists_R`, `LocalGL2.rectR_restrict`, `LocalGL2.rectR_comp_galConj` and `LocalGL2.rect_rectify_iff` take `IsTameQuadratic` in place of p ne 2. `LocalGL2.rectR` and `LocalGL2.rectR_le_ker` have no hypothesis: `rectR` is trivial on a field that is not tame. `LocalGL2.rectifier_holds` now follows from `LocalGL2.rectifierTame_holds`.
- `LocalGL2.TamePair.mk_param_eq_iff_of_isLevelZero` now follows from `LocalGL2.TamePair.mk_param_eq_iff_of_isTameQuadratic`.
- The reduction of strata has no hypothesis on p. `LocalGL2.exists_reduced_stratum` and `LocalGL2.exists_reduced_stratum_of_supercuspidal` test whether the characteristic polynomial of the stratum has a root modulo p, in place of the test on the discriminant. `LocalGL2.exists_conj_lower_mem` takes a root of the characteristic polynomial and conjugates by a unipotent element that moves a lift of an eigenvector, so it does not divide by 2. For p ne 2, the new lemma `LocalGL2.disc_not_sq_of_no_root` gives back the test on the discriminant.
- The exhaustion steps for a stratum with an unramified field take `IsTameQuadratic` in place of p ne 2: `LocalGL2.exists_evenType_of_rep`, `LocalGL2.exists_evenDatum_iso` and `LocalGL2.exists_tameDatum_iso_of_odd`. `LocalGL2.exists_evenDatum_of_maximal` and `LocalGL2.exists_datum_of_maximal_odd` have no hypothesis on p. They take a stratum whose characteristic polynomial has no root modulo p and use `LocalGL2.exists_field_of_maximal_root`. New lemma `LocalGL2.charPoly_transfer`.
- New file `Langlands/Local/IwahoriNotUnram.lean`: a representation that contains a ramified simple stratum of the Iwahori order is not isomorphic to its twist by the unramified quadratic character composed with det (`LocalGL2.not_iso_twist_unramQuadChar_of_iwahori`), so its class is not unramified dihedral (`LocalGL2.not_isUnramDihedral_of_iwahori`). There is no hypothesis on p. New lemmas `LocalGL2.two_mul_ord_root`, `LocalGL2.det_ord_of_iwahori`, `LocalGL2.exists_adapted_of_iwahori_root` and `LocalGL2.exists_field_of_iwahori_root`: the field of a root of the characteristic polynomial of such a stratum is totally ramified, for each p.
- New file `Langlands/Local/UnramExhaustion.lean`: each unramified dihedral supercuspidal class of positive level is the class of a cuspidal type datum or an even datum for a pair (L/K, xi) with L/K unramified (`LocalGL2.exists_unramPair_of_isUnramDihedral`, `LocalGL2.exists_unramPair_of_mem_posUnramDihedralClasses`). There is no hypothesis on p: a ramified stratum of the Iwahori order cannot occur, by `LocalGL2.not_isUnramDihedral_of_iwahori`.
- New file `Langlands/Local/DyadicUnramified.lean`: `localLanglandsGL2DyadicUnramified` proves `LocalLanglandsGL2DyadicUnramified`. For each p, `LocalGL2.exists_isClassEquiv_unramified` sends the class of pi_(xi mu_L) to sigma(L, xi) for the pairs (L/K, xi) with L/K unramified that are not of level zero. The class `LocalGL2.TamePair.unramClass` comes from a cuspidal type datum or an even datum. New theorem `localLanglandsGL2_of_dyadicRamified_primitive`: `LocalLanglandsGL2` follows from the ramified dihedral and the primitive parts.

## v0.5.6 (2026-12-03)

### Added

- Helper lemmas for the type theory when p = 2. A basis adapted to the Iwahori order gives a totally ramified extension (`LocalGL2.IsAdapted.isTotallyRamifiedExt_of_iwahori`), and a tamely and totally ramified quadratic extension has p ne 2 (`LocalGL2.IsTameQuadratic.two_ne_zero_of_isTotallyRamifiedExt`). `LocalGL2.disc_ne_zero_and_ord_le` and `LocalGL2.sub_mem_or_sub_galConj_mem` take `IsTameQuadratic` in place of p odd.

### Changed

- The statements on cuspidal types take a tamely ramified quadratic extension (`IsTameQuadratic`) for each pair, in place of p ne 2. This applies to `LocalGL2.TypeRepInjective`, `LocalGL2.TypeRepIndependent`, `LocalGL2.TypeCharUnitsAgree`, `LocalGL2.TypeIntertwiningIso`, `LocalGL2.TypeIntertwiningConj`, `LocalGL2.TypeIntertwiningNormalizerIso`, `LocalGL2.TypeNormalizerRamifiedField` and `LocalGL2.TypeNormalizerSameBasisIso`. `LocalGL2.TypeRepContragredient` has no hypothesis on p. The proofs stay the same. For the Iwahori order, the proof gets p ne 2 from the tame hypothesis, because the extension is totally ramified. So the results on types now hold for the unramified pairs when p = 2.
- `LocalGL2.nonempty_tameDatum_of_isMinimal`, `LocalGL2.covered_of_isMinimal` and `LocalGL2.covered_of_odd_level` take `IsTameQuadratic` in place of p ne 2. The separability of L/K comes from the pair, because `TamePair` carries it. So a minimal unramified pair of odd level has a datum and is covered also when p = 2.
- The determinant normalization of even level types takes `IsTameQuadratic` in place of p ne 2. This applies to `LocalGL2.exists_evenType_detNormal`, `LocalGL2.evenType_equiv_of_detNormal`, `LocalGL2.cIndRep_iso_of_detNormal` and `LocalGL2.typeChar_eq_mul_detChar`. The proofs need only that p is prime to the exponent of E^x / F^x U^1_E (`LocalGL2.coprime_ringChar`) and the descent of `TypeCharAgree`, and both hold for a tame extension.
- The field of an even datum is unramified, for each p (`LocalGL2.EvenDatum.isUnramifiedExt`). The proof uses that a minimal element over a ramified extension has odd level. `LocalGL2.IsMinimalElt.odd_of_ramIdx_eq_two` moves from `StratumCompare` to `GL2TameTypes` for this. So the lemmas on even data and on their classes need no hypothesis on p: `LocalGL2.EvenDatum.rep_iso_of_eq_basis`, `LocalGL2.EvenDatum.rep_iso`, `LocalGL2.EvenDatum.rep_iso_of_iso`, `LocalGL2.TamePair.mk_eq_evenClass_iff`, `LocalGL2.TamePair.hasCentralChar_of_mk_eq_evenClass`, `LocalGL2.TamePair.evenClass_twist`, `LocalGL2.TamePair.evenClass_inv`, `LocalGL2.TamePair.evenClass_ne_levelZeroClass`, `LocalGL2.EvenDatum.eq_comp_of_equiv`, `LocalGL2.EvenDatum.exists_eq_comp_of_iso_of_eq_basis` and `LocalGL2.TamePair.iso_of_rep_iso`.
- The existence of even data takes `IsTameQuadratic` in place of p ne 2: `LocalGL2.IsMinimal.isUnramifiedExt_of_even`, `LocalGL2.exists_evenPairRep`, `LocalGL2.EvenDatum.nonempty_of_isMinimal`, `LocalGL2.EvenDatum.nonempty_of_twistChar` and `LocalGL2.TamePair.nonempty_evenDatum`. The separability of the field is an instance argument or comes from the pair. For a ramified pair, `nonempty_evenDatum` gets p ne 2 from the tame hypothesis. So `LocalGL2.not_iso_tameDatum_of_mk_eq_evenParam` and `LocalGL2.evenParam_eq_iff` take `IsTameQuadratic` for each pair, and the even level class of an unramified pair exists and determines the pair also when p = 2.
- The results on the pairs of level zero need no hypothesis on p. The proof that a smooth character phi of K^x with phi o N_{L/K} trivial on U^1_L is trivial on U^1_K used square roots in U^1_K. It now uses `LocalGL2.trivial_unitFilt_one_of_comp_normUnits`, which moves with its lemmas from `LocalLanglandsGL2Dyadic` to `LevelZeroUncovered`. This applies to `LocalGL2.levelZeroTwistRep_iso`, `LocalGL2.TamePair.levelZeroSCRep_iso`, `LocalGL2.TamePair.levelZeroClass_eq_of_iso`, `LocalGL2.TamePair.levelZeroClass_twist`, `LocalGL2.TamePair.levelZeroClass_inv`, `LocalGL2.TamePair.levelZeroClass_eq_iff`, `LocalGL2.exists_isLevelZero_iso`, `LocalGL2.uncoveredConstruction_withLevelZero` and `LocalGL2.uncoveredInjective_withLevelZero`.

### Removed

- `LocalGL2.trivial_one_of_comp_normUnits`, which needed p ne 2. Use `LocalGL2.trivial_unitFilt_one_of_comp_normUnits`.
- The copies `LocalGL2.levelZeroTwistRep_iso'`, `LocalGL2.TamePair.levelZeroSCRep_iso'`, `LocalGL2.TamePair.levelZeroClass_eq_of_iso'`, `LocalGL2.TamePair.levelZeroClass_twist'` and `LocalGL2.TamePair.levelZeroClass_inv'` in `LocalLanglandsGL2Dyadic`. The versions with no prime have no hypothesis on p now.

## v0.5.5 (2026-12-03)

### Added

- The minimal elements and the compatible characters no longer need p odd when E/F is unramified (`LocalGL2.IsMinimalElt.sub_galConj_not_mem`, `LocalGL2.IsCompatible.exists_norm_eq_one`, `LocalGL2.IsCompatible.isMinimal`). The proofs used 1/2. They now use an integer beta of E whose trace tau is a unit: alpha - tr(alpha beta)/tau = (alpha - sigma(alpha)) sigma(beta)/tau.
- The rectifier lemmas `LocalGL2.rectChar_comp_galConj`, `LocalGL2.rectChar_inv` and `LocalGL2.rectChar_comp_unitsMap` take `IsTameQuadratic` in place of p odd. If E/F is unramified, the rectifier factors through the norm and has order 2, so the lemmas hold also for p = 2.
- The exponent of E^x / F^x U^1_E is now `LocalGL2.cycExp`: it is |k_E^x| if E/F is unramified and 2 if E/F is ramified. Before, the proofs used 2 |k_E^x|, which is even. Now `LocalGL2.coprime_ringChar` takes `IsTameQuadratic`, so p is prime to the exponent also when p = 2 and E/F is unramified. `LocalGL2.pow_mem_fJOne` and `LocalGL2.exists_cyclic_generator` use the new exponent.
- The descent of `TypeCharAgree` now holds for p = 2 when E/F is unramified. `LocalGL2.unitsFilt_le_of_commutator_mem` takes `IsTameQuadratic`. For p = 2 the step from U^{2j}_A to U^j_A uses an integer beta of E such that beta - sigma(beta) is a unit (`LocalGL2.exists_sub_galConj_inv_mem`) and a commutator with the matrix of beta (`LocalGL2.unitsFilt_le_of_two_mul_le_of_sub_galConj`). It does not divide by 2.

## v0.5.4 (2026-12-02)

### Added

- Trace duality now holds for each tamely ramified quadratic extension, not only for p odd (`LocalGL2.mem_ordBall_of_forall_psi_trace`, `LocalGL2.exists_eq_psi_trace`). The proof uses an integer of E whose trace is a unit (`LocalGL2.exists_ord_trace_eq_zero`): for p = 2 and E/F unramified it is the unit u with residue class outside k_F, because squaring is onto k_F. So `IsAdmissible.exists_alpha` takes `IsTameQuadratic`, and `IsMinimal.alpha_not_mem`, `IsMinimal.exists_isSimpleStratum_unram` and `IsMinimal.isMinimalElt_unram` no longer assume p odd. This is a first step toward `LocalLanglandsGL2DyadicUnramified`.
- Split the dyadic dihedral hypothesis into an unramified part and a ramified part (`Langlands.localLanglandsGL2DyadicDihedral_of_unramified_ramified`). A class x is unramified dihedral if x (x) (kappa_u o det) = x for the unramified quadratic character kappa_u(x) = (-1)^ord(x), and a twist does not change this (`LocalGL2.isUnramDihedral_iff_of_isTwist`). The open hypotheses are now `LocalLanglandsGL2DyadicUnramified`, which covers the unramified pairs of positive level, `LocalLanglandsGL2DyadicRamified`, which covers the wild ramified pairs, and `LocalLanglandsGL2DyadicPrimitive`.
- Split the dyadic positive level hypothesis into a dihedral part and a primitive part (`Langlands.localLanglandsGL2DyadicPositiveLevel_of_dihedral_primitive`). A class x is dihedral if x (x) (chi o det) = x for a smooth quadratic character chi ne 1, and a parameter y is imprimitive if y (x) phi = y for a quadratic character phi ne 1 of W_K with open kernel. A twist does not change the dihedral property (`LocalGL2.isDihedral_iff_of_isTwist`), so a bijection on the dihedral classes and a bijection on the other classes glue (`LocalGL2.isClassEquiv_glueEquiv`). The open hypotheses are `LocalLanglandsGL2DyadicDihedral`, which covers the unramified pairs of positive level and the wild ramified pairs, and `LocalLanglandsGL2DyadicPrimitive`, which covers the exceptional supercuspidals of Kutzko.
- Prove the local Jacquet-Langlands correspondence JacquetLanglandsGL2 modulo five named classical results (`Langlands.jacquetLanglandsGL2_of_hypotheses`): the local character identity in both directions (`JLCharacterIdentityExists`), the character of a discrete series at regular elliptic elements (`DiscreteSeriesHasEllipticCharacter`), the determination of discrete series by their elliptic characters (`DiscreteSeriesEllipticDetermined`), the character theory of D^x (`QuaternionCharacterTheory`) and the matching of each regular elliptic element (`EllipticHasQuaternionMatch`). The bijection, its uniqueness and the independence of the representatives are proved.
- Prove that each regular elliptic g in GL_2(K) matches some d in D^x for the quaternion division algebra D over a nonarchimedean local field K, modulo the named hypothesis `LocalQuaternionSplitting` that each separable quadratic extension L of K splits D (`Langlands.exists_isMatching_of_isRegularElliptic`). Over any field, g with irreducible characteristic polynomial matches d exactly when the minimal polynomial of d is that polynomial (`Langlands.isMatching_iff_minpoly_eq`), and g matches some d exactly when K[X]/(charpoly g) embeds in D (`Langlands.exists_isMatching_iff_nonempty_algHom`). A quadratic extension L with L tensor D isomorphic to M_2(L) embeds in D (`Langlands.Quaternion.nonempty_algHom_of_algEquiv`).
- Replace the matching hypothesis of the Jacquet-Langlands reduction by the splitting of quaternion algebras: `LocalQuaternionSplitting` implies `EllipticHasQuaternionMatch` (`Langlands.ellipticHasQuaternionMatch_of_localQuaternionSplitting`), and `Langlands.jacquetLanglandsGL2_of_splitting` proves JacquetLanglandsGL2 from hypotheses 1 to 4 and `LocalQuaternionSplitting`.
- Shrink the dyadic hypothesis of LocalLanglandsGL2 to the supercuspidals that are not of level zero (`Langlands.localLanglandsGL2_of_dyadicPositiveLevel`). For all p, a character phi of K^x with phi o N_{L/K} trivial on U^1_L is trivial on U^1_K when L/K is unramified (`LocalGL2.trivial_unitFilt_one_of_comp_normUnits`), so the classes pi_xi of the pairs of level zero need no 2 ne 0. They match the tame parameters by pi_{xi mu_L} to sigma(L, xi) with mu(x) = i^ord(x) (`LocalGL2.exists_isSupercuspidalEquiv_of_isPositiveLevelEquiv`). The open hypothesis `LocalLanglandsGL2DyadicPositiveLevel` asks, for 2 = 0, for a bijection between the classes that are not of level zero.
- Prove the local Langlands correspondence for GL(2) in the explicit form of the statement LocalLanglandsGL2 for each nonarchimedean local field K with 2 ne 0 in the residue field (`Langlands.localLanglandsGL2_of_two_ne_zero`): rec is a Langlands map, rec of a subrepresentation of Ind(chi_1, chi_2) is phi_1 + phi_2 with N ne 0 exactly when chi_1 = chi_2 |.|, and pi is supercuspidal exactly when rec(pi) is irreducible. So LocalLanglandsGL2 is equivalent to its dyadic case `LocalLanglandsGL2Dyadic` (`Langlands.localLanglandsGL2_iff_dyadic`), and it is proved modulo this one named hypothesis (`Langlands.localLanglandsGL2_of_dyadic`).
- Compute the quadratic Gauss sums over a finite field F of odd characteristic (`Langlands.sum_addChar_mul_sq`, `Langlands.sum_addChar_mul_sq_eq`, `Langlands.sum_addChar_sq_sq`): for a nontrivial additive character psi and a ne 0, the sum of psi(a x^2) is sgn(a) times the sum of psi(x^2), and the square of the latter is sgn(-1) q. So the Weil index of a x^2 over F is sgn(a) times the one of x^2, and its square is sgn(-1). Fintzen and Kaletha (arXiv:2611.31396) use these facts over the residue field.
- Prove HeisenbergWeilFinite (`Langlands.heisenbergWeilFinite`), Target T step 2: over F_q with q odd, the Heisenberg representation extends to a representation of Sp(W), the Weil representation. The parabolic subgroup P of a Lagrangian acts on the Schrodinger model, its unipotent radical is a p-group with one fixed point on Sp(W)/P, so [Sp(W) : P] is prime to q^n, and the projective action lifts by the transfer (`ProjectiveLift.exists_rep`).
- Prove that a projective action lifts to a linear one when it lifts on a subgroup of index prime to the dimension (`Langlands.ProjectiveLift.exists_rep`): for an irreducible representation rho of H and an action of G on H with an intertwiner for each g, a representation of a subgroup P of index prime to dim rho by intertwiners gives a representation of G by intertwiners. The proof uses Schur's lemma and the transfer to P.
- Prove the first facts about the pointwise character value `SmoothRep.IsCharacterValue` used by JacquetLanglandsGL2. It is kept by an isomorphism (`IsCharacterValue.of_iso`). For a finite dimensional smooth representation the kernel is open (`isOpen_ker`), and when each open subgroup contains a compact open subgroup the character value is the trace and is unique (`isCharacterValue_iff_trace`, `IsCharacterValue.unique`).
- Prove that each element d of a division algebra D of dimension 4 whose minimal polynomial has degree 2 matches the companion matrix g of that polynomial in GL_2(K) (`Langlands.exists_isMatching`): left multiplication by d on D has characteristic polynomial the square of the one of g (`Quaternion.charpoly_lmul_eq_minpoly_sq`). When the polynomial is separable, g is regular elliptic. When D is central, each d not in K has degree 2 (`Quaternion.natDegree_minpoly_eq_two`), so each such d matches some g (`Langlands.exists_isMatching_of_isCentral`). This is the matching of elements used by the statement JacquetLanglandsGL2.
- Prove the residue field step of Lemma 2.5.1 of Fintzen and Kaletha (arXiv:2611.31396) in the unramified case (`Langlands.quadraticChar_neg_sq_eq`): let L / F be a quadratic extension of finite fields of odd characteristic with q = |F|, and let a ne 0 in L with a^q = -a. Then -a^2 is in F and sgn_F(-a^2) = sgn_L(a) = -sgn_F(-1). An element c of L with c^q = c is in F (`Langlands.mem_range_algebraMap_of_pow_card`).
- Add the fidelity checks F2, F3 and F4 for LocalLanglandsGL2Odd (`Langlands.Fidelity.LocalLanglandsGL2Odd`). The statement follows from LocalLanglandsGL 2 (`localLanglandsGL2Odd_of_localLanglandsGL`), and rec_1 in a witness is the class field theory map (`rec_one_eq_recFamily`). Its hypotheses hold together for Q_3 (`exists_hypotheses_localLanglandsGL2Odd`), and the hypothesis 2 ne 0 fails for Q_2 (`residue_two_eq_zero_padic_two`).
- Regroup the Selberg trace formula by the conjugacy classes of Gamma (`TraceFormula.trace_heckeOp_eq_sum_conjClasses_of_torsionFree`): tr R(f) is the sum over the classes [gamma] and over x in Gamma_gamma\G/K of f(x^-1 gamma x), where Gamma_gamma is the centralizer. This comes from the pre-trace formula by conjugacy classes for any free action with finitely many orbits (`TraceFormula.trace_kerOp_eq_sum_conjClasses`).
- Prove the Selberg trace formula for a discrete torsion free cocompact subgroup Gamma of a topological group G with a compact open subgroup K (`TraceFormula.trace_heckeOp_of_torsionFree`, corpus T7-02): for a bi-K-invariant f with compact support, the trace of R(f) on the functions on the finite set Gamma\G/K is the sum over x in Gamma\G/K and gamma in Gamma of f(x^-1 gamma x).
- Prove the trace formula for a finite group (`TraceFormula.trace_rightConv_eq_sum_conjClasses`, corpus T7-01): for a subgroup Gamma of a finite group G, the trace of R(f) on the functions on Gamma\G is the sum over the conjugacy classes of Gamma of |Gamma_gamma|^-1 times the sum over x in G of f(x^-1 gamma x). It comes from a pre-trace formula for an invariant kernel on a set with finitely many orbits (`TraceFormula.trace_kerOp`, `TraceFormula.trace_kerOp_of_free`).
- Prove the theorem of Stone and von Neumann over a finite field of odd characteristic (`Langlands.HeisenbergWeil.stoneVonNeumann`, parts 1 and 3 of `HeisenbergWeilFinite`): the Schrödinger model induced from a Lagrangian is the unique Heisenberg representation with a given nontrivial central character, and its dimension d satisfies d^2 = |W|.
- State Target T step 2 (spec 04.12), the finite core of the construction of Fintzen and Kaletha (`Langlands.HeisenbergWeilFinite`): over F_q with q odd, the Heisenberg representation with a nontrivial central character exists, has dimension q^n and is unique, and it extends to the symplectic group (the Weil representation).
- For p odd, prove that the classes pi_xi of the pairs of level zero separate the isomorphism classes of pairs (`LocalGL2.TamePair.levelZeroClass_eq_iff`, BH 20.2 at level zero), and that they contain no representation of a cuspidal type datum (`LocalGL2.TamePair.not_iso_rep_of_isLevelZero`, BH 15.8): the first have a nonzero vector fixed by U^1_M meet SL_2(K), and the second have none. With it, UncoveredInjective reduces to the pairs that are not covered and not of level zero (`LocalGL2.uncoveredInjective_withLevelZero`).
- Construct the supercuspidal representations of the level zero pairs (`LocalGL2.levelZeroPairRep`, BH 19.1) from the cuspidal representations of GL_2(k_K), and prove that they are irreducible and supercuspidal with central character xi restricted to K^x. For p odd, define the class pi_xi of each pair of level zero (`LocalGL2.TamePair.levelZeroClass`) and prove that it does not depend on the choices and satisfies the twist and contragredient rules (`levelZeroClass_twist`, `levelZeroClass_inv`). With it, UncoveredConstruction reduces to the pairs that are not of level zero (`LocalGL2.uncoveredConstruction_withLevelZero`).
- Prove that an irreducible cuspidal representation of GL_2(k_K), inflated along the reduction map (`LocalGL2.redGL`) and extended to K^x GL_2(O_K) by a compatible central character (`LocalGL2.levelZeroRep`), induces an irreducible supercuspidal representation of GL_2(K) (`LocalGL2.isIrreducible_isSupercuspidal_cIndRep_levelZeroRep`).
- Pin the statement LocalLanglandsGL2Odd in `Langlands/Statements/LocalLanglandsGL2Odd.lean`, with a line in `manifests/statements.sha256`. The definition moves there from `Langlands.Local.GL2Reduction`, with the same name and type. `lake comparator` now also checks the top theorem `localLanglandsGL2_odd` of milestone S5.
- Classify the cuspidal representations of GL_2 over a finite field up to isomorphism (`FiniteGL2.cuspidalRep_equiv_iff`): rho_theta and rho_theta' are isomorphic exactly when theta' is theta or its Frobenius conjugate. Prove the twist rule (`cuspidalRep_twist`) and the dual (`cuspidalRep_dual`), and compute the character on the elliptic elements (`character_cuspidalRep_ellip`).
- Prove that the conditions of IsLanglandsFamily for n = 2 do not fix rec_2 (fidelity check F3 of spec 06.3): twisting rec_2 by a smooth character eta with eta^2 = 1 on the irreducible images, the images of the supercuspidals, gives a family with the same conditions (`Fidelity.isLanglandsFamily_twistFamily`), different from rec_2 as soon as some irreducible rho is not isomorphic to its twist (`Fidelity.exists_ne_isLanglandsFamily`). The proof uses that in dimension 2 the dual of an irreducible Weil-Deligne representation is irreducible (`Fidelity.isIrreducible_of_dual`).
- Add the action of GL_2(k_K) on the K_1-fixed vectors of a smooth representation of GL_2(K) (`LocalGL2.levelZeroFixedRep`), and prove Frobenius reciprocity at level zero (`LocalGL2.cIndRep_levelZeroRep_iso`).
- Prove Frobenius reciprocity for compact induction (`cIndRep_iso_of_hom`): an irreducible representation that contains an irreducibly inducing type is the compact induction. For GL(2), prove that the intertwining of a level zero type on K^x GL_2(O) is the group itself (`LocalGL2.mem_of_intertwinesRep_levelZero`), so its compact induction is irreducible and supercuspidal (`LocalGL2.isIrreducible_isSupercuspidal_cIndRep_levelZero`).
- Reduce LocalLanglandsGL2Odd to UncoveredParametrization alone (`localLanglandsGL2_odd_of_uncovered`): the other inputs of `localLanglandsGL2_odd_of_four` are now proved.
- Construct the Heisenberg representation for a polarization of a commutator pairing (`Heisenberg.indRep`), and prove that it is irreducible and finite dimensional (`IsHeisenbergDatum.isIrreducible_indRep`, `IsHeisenbergDatum.finiteDimensional_indSpace`). Each representation on which the center acts through the same character has a nonzero map to it (`IsHeisenbergDatum.exists_intertwiningMap_ne_zero`). Also prove that a character extends from B to C when it kills the commutators of C (`Heisenberg.exists_extend`).
- Construct the cuspidal representations of GL_2 over a finite field (`FiniteGL2.cuspidalRep`) in the Kirillov model, for a regular character of the quadratic extension, and prove that they are cuspidal, irreducible, of dimension q - 1, with central character the restriction of the character (`cuspidalRep_cuspidal`, `cuspidalRep_isIrreducible`, `finrank_cuspidalRep`, `cuspidalRep_scalar`).
- Add compact induction of finite-dimensional representations (`SmoothRep.cIndRep`) and prove the irreducibility criterion (`isIrreducible_cIndRep`, BH 11.4) and the supercuspidality of admissible compact inductions (`isSupercuspidal_cIndRep_of_isAdmissible`). For GL(2), a finite-dimensional irreducible type with intertwining J induces an irreducible supercuspidal representation (`LocalGL2.isIrreducible_isSupercuspidal_cIndRep`).
- Extend an irreducible finite-dimensional representation of a normal subgroup N across a cyclic quotient G/N (`CyclicExt.exists_extend`): if an invertible operator Y intertwines the representation with its conjugate by a generator y, there is an extension sending y to a multiple of Y. Add the Schur lemma for any group (`CyclicExt.eq_smul_one_of_commute`) and irreducibility from a restriction (`CyclicExt.isIrreducible_of_restrict`).
- Prove GaloisTameParametrization (`galoisTameParametrization_holds`): for p odd, each irreducible two-dimensional Weil-Deligne representation is some sigma(L, xi), and sigma(L, xi) determines L, from TameInertiaProcyclic, OpenIndexTwoQuad and WildArtinUnits.
- Prove WildArtinUnits (`wildArtinUnits_holds`): the local Artin map sends the image of W_L meet P_K onto the principal units U1_L, by the pro-p property of the wild inertia group, the tame characters and Hensel's lemma.
- `Langlands.Local.EvenLevelHeisenberg` and `Langlands.Local.EvenLevelDegree`: the Heisenberg datum of even level. The commutator pairing of the type character has a polarization by Zorn, which gives the Heisenberg representation of $J^1$ over $\theta$ (BH 15.6). Its dimension is $[J^1 : C]$, and $[J^1 : H^1]$ is a power of the residue characteristic.
- Prove exhaustion for the cuspidal representations of GL_2 over a finite field (`FiniteGL2.exists_equiv_cuspidalRep`): every irreducible representation of GL_2(k) with no nonzero vector fixed by the upper unipotent matrices is isomorphic to rho_theta for some regular character theta of l^x. The proof compares characters on triangulable elements (`finrank_mul_char_eq_of_isTriang`) and pairs them with a class function that vanishes on the elliptic elements, so it needs no list of conjugacy classes and no hypothesis on the characteristic.
- Prove ArtinTransferCompat for a finite Galois extension (`artinTransferCompat_holds`): the transfer `W_F^ab → W_L^ab` corresponds to the inclusion `F^x → L^x`. The proof restricts to the normal closure over `F` of each finite abelian extension of `L`, where it is the finite transfer compatibility. With it ArtinCompat holds (`artinCompat_holds`), and `det_tameParam` holds without hypothesis (`det_tameParam_holds`).
- `Langlands.Local.StratumCompare` and `Langlands.Local.CIndRepMackey`: two minimal strata whose characters $\psi_\alpha$ and $\psi_{\alpha'}$ intertwine have the same order and the same level, for any parity (`LocalGL2.IntertwinesPsi.A_eq_and_level_eq`). An isomorphism between twists of compactly induced representations gives a nonzero intertwiner (`exists_intertwining_of_iso_cInd`, `exists_intertwining_of_iso_cIndRep`).
- `Langlands.Local.EvenLevelExtension`, `Langlands.Local.EvenLevelTypes` and `Langlands.Local.EvenLevelPairs`: the simple types of even level (BH 15.6 and 19.3). For a minimal element $\alpha$ of even level $n \ge 2$ and a compatible character $\xi$, there is an irreducible representation of $J_\alpha$ that is $\theta$-scalar on $H^1$ and acts by $\xi$ on $E^\times$ (`LocalGL2.exists_evenType`). Only $J_\alpha$ intertwines it, so it induces to an irreducible supercuspidal representation (`LocalGL2.exists_evenType_supercuspidal`, `LocalGL2.exists_evenPairRep`).
- Prove the transfer compatibility of the finite local Artin maps (`TransferFinite.transfer_localArtin`): for `K ⊆ K' ⊆ L'` with `L'/K` Galois and `L'/K'` abelian, the transfer `Gal(L'/K) → Gal(L'/K')^ab` sends `art_K(a)` to `art_K'(a)`. This is the finite Galois form of ArtinTransferCompat.
- `Langlands.Local.EvenLevelUnique` and `Langlands.Local.EvenLevelNormal`: the uniqueness of even level types (BH 15.6 and 19.3). Two types of even level with the same character on $H^1$ differ by a character of $J_\alpha/J^1$ that is trivial on $K^\times$. A type is normalized by a condition on its determinant on $E^\times$, and the normalized type is unique up to isomorphism (`LocalGL2.evenType_equiv_of_detNormal`).
- `Langlands.Local.EvenLevelGroups`: the groups $J^1 \supseteq H^1$ of the even level cuspidal types, the homomorphism $g \mapsto g^{-1}\alpha g - \alpha$ with kernel $H^1$, the invariance of the type character under $J_\alpha$, and the commutator pairing on $U^m_{\mathfrak{A}}$ with its radical.
- `Langlands.Local.EvenDatum`, `Langlands.Local.EvenDatumBasis`, `Langlands.Local.EvenDatumRebase` and `Langlands.Local.EvenDatumTransport`: the data of even level and their representations (BH 15.6, 15.7 and 19.3). The representation $\pi_D$ of an even datum is irreducible and supercuspidal, with central character $\xi|_{K^\times}$, and it does not depend on the choices up to isomorphism (`LocalGL2.EvenDatum.rep_iso`, `LocalGL2.EvenDatum.rep_iso_of_iso`).
- `Langlands.Local.EvenLevelCyclic`: the quotient $J_\alpha / F^\times J^1$ is finite and cyclic, with an explicit generator. This is the input for extending the Heisenberg representation from $J^1$ to $J_\alpha$ (BH 15.6 and 19.3).
- `Langlands.Local.EvenDatumInv`, `Langlands.Local.EvenLevelClass` and `Langlands.Local.EvenDatumFixed`: the class of a pair of even level (BH 19.3 and 20.2). The contragredient of $\pi_D$ is the representation of the inverse datum, the map `withLevelZero (evenParam x₀)` satisfies `UncoveredConstruction` (`LocalGL2.uncoveredConstruction_evenParam`), and the classes of even level are not classes of level zero.
- Prove TameInertiaProcyclic (`tameInertiaProcyclic_holds`): the tame inertia group is procyclic, by the tame characters of the finite normal extensions and the compactness of the inertia group.
- `Langlands.Local.EvenDatumTame` and `Langlands.Local.EvenDatumInjective`: injectivity on the pairs that are not covered (BH 15.7 and 20.2). The representation of an even datum is not the representation of a tame datum, and `withLevelZero (evenParam x₀)` satisfies `UncoveredInjective` (`LocalGL2.uncoveredInjective_evenParam`).
- Prove that each irreducible smooth representation of GL(2) is admissible (`SmoothRep.isAdmissible_of_isIrreducible`, Jacquet), and with it CompactCoeffAdmissible (`compactCoeffAdmissible_holds`). The proof uses the Schur lemma in countable dimension, an embedding in a principal series when the Jacquet module is not zero, and the compactly supported coefficients when it is zero.
- Prove that the vectors of $V^{K_1}$ of a supercuspidal representation form a cuspidal representation of $GL_2(k_K)$.
- Prove Rectifier for odd residue characteristic (`rectifier_holds`): the rectifier is i^(ord N) on unramified pairs and a character R_L or its inverse, chosen by a well-order on xi / xi o sigma, on ramified pairs.
- Prove the exhaustion at level zero: an irreducible supercuspidal representation with $V^{K_1} \ne 0$ is the representation of a pair of level zero.
- Prove SupercuspidalZetaLaurent (`supercuspidalZetaLaurent_holds`) and with it SupercuspidalLFactor (`supercuspidalLFactor_holds`): the zeta integrals of a supercuspidal representation of GL(2) are Laurent polynomials in q^-s, by the vanishing of the Jacquet module. Reduce LocalLanglandsGL2Odd to ArtinCompat, TameParametrizationGL2, GaloisTameParametrization and Rectifier (`localLanglandsGL2_odd_of_four`).
- Prove that a twist of a nonzero admissible representation of $GL_2(F)$ has level zero or contains a split stratum or a simple stratum of a reduced shape.
- `Langlands.Local.CIndRepConj`: compact induction of a conjugate representation. If $\Lambda'$ on $g J g^{-1}$ is the conjugate of $\Lambda$ on $J$, then the two compact inductions are isomorphic (`SmoothRep.cIndRep_conj_iso`).
- Prove that an admissible representation of $GL_2(F)$ that contains a split stratum is not cuspidal, so a supercuspidal representation never reaches the split case.
- Prove ArtinConjCompat (`artinConjCompat_holds`) and ArtinNormCompat for separable L (`artinNormCompat_holds`) from the finite Artin maps of the port, and reduce ArtinCompat to ArtinTransferCompat (`artinCompat_of_transfer`).
- Prove the exhaustion step at odd level: an irreducible admissible representation of $GL_2(K)$ that contains $\psi_\alpha$ for a minimal element $\alpha$ of odd level is the representation of a cuspidal type datum.
- Prove OpenIndexTwoQuad (`openIndexTwoQuad_holds`): each open subgroup of index 2 of W_K is the Weil group of a quadratic separable extension, by the local existence theorem and the reciprocity map.
- Prove that a representation that contains a stratum contains a refined stratum on $U^{[n/2]+1}_{\mathfrak{A}}$, and build the quadratic field of a nonsplit stratum: an element $\gamma$ of $L$ minimal of level $n$ and an adapted basis in which $\gamma$ has the matrix of the stratum.
- Prove PSStZetaGood (`psStZetaGood_holds`) with the good vector v_M - q v_(M+1), and with it PSLFactorSteinberg (`psLFactorSteinberg_holds`), NonSupercuspidalInputs (`nonSupercuspidalInputs_holds`) and NonSupercuspidalLLC for a local Artin map (`nonSupercuspidalLLC_holds`).
- Prove the exhaustion for the strata that give tame data: an irreducible admissible representation of $GL_2(K)$ that contains a nonsplit stratum of odd level on the maximal order, or a ramified stratum on the Iwahori order, is the representation of a cuspidal type datum.
- Reduce PSStZetaGood to PSStGoodVector, the existence of one nonzero good vector (`psStZetaGood_of_goodVector`), and prove the stability of the good subspace and the Tate cancellation of the pole of L(s, chi_2).
- Prove the exhaustion at even level: an irreducible admissible representation of $GL_2(K)$ that contains $\psi_\alpha$ for a minimal element $\alpha$ of even level is the representation of an even datum.
- `Langlands.Local.CyclicExtensionUnique`: two extensions of an irreducible representation of $N$ to $G$, with $G / N$ cyclic, differ by a character of $G / N$ (`CyclicExt.exists_eq_smul_of_restrict_eq`, `CyclicExt.exists_iso_twist`).
- Prove `UncoveredParametrization`: the pairs of level zero and of even level give the supercuspidal representations of $GL_2(K)$ that are not representations of tame data. Prove `localLanglandsGL2_odd`: the local Langlands correspondence for $GL_2$ with $2 \ne 0$ in the residue field, with no hypothesis.
- Prove PSZetaCoeffSpan (`psZetaCoeffSpan_holds`) and PSLFactorIrreducible (`psLFactorIrreducible_holds`), and reduce NonSupercuspidalInputs to PSStZetaGood.
- Prove PSZetaRealize (`psZetaRealize_holds`).
- Reduce PSLFactorSteinberg to PSZetaCoeffSpan, PSZetaRealize and PSStZetaGood (`psLFactorSteinberg_of`).

## v0.5.3 (2026-11-29)

### Added

- Prove `PSZetaGenerates` with a test vector on the big cell (`PSZetaProps`).

## v0.5.2 (2026-11-28)

### Added

- Prove `WildInertiaProP` and reduce the Galois tame parametrization to four inputs (`WeilGroupOpen`).
- Reduce `PSLFactorIrreducible` to three zeta integral Props (`PSLFactorInduced`).
- Prove `TypeNormalizerRamifiedField`, `TypeNormalizerSameBasisIso` and so `TypeRepInjective` (`TypeNormalizerProps`).
- Prove `PSLFactorDetChar` and reduce `NonSupercuspidalInputs` to two L-factor Props (`PSLFactor`).
- Reduce `TypeRepInjective` to two Props and prove the field step for the maximal order (`TypeNormalizerIso`).
- Prove that intertwining type characters have the same chain order and level (`TypeIntertwining`).
- Reduce `TypeRepInjective` to the single Prop `TypeIntertwiningIso` and prove the Mackey step (`TypeInjective`).
- Prove `PSContragredientIso` with the invariant pairing on the principal series (`PSContragredient`).
- Prove `TypeRepIndependent` with no input (`TypeCharAgree`).
- Reduce `TypeRepIndependent` to the single Prop `TypeCharUnitsAgree` and prove it for data with the same psi and chi (`TypeIndependent`).
- Prove `SmoothDualExtends` and `PSSupercuspidalJacquet`, so the non-supercuspidal inputs depend on four Props (`PSInputPropsProof`).
- Prove three Weil group facts and reduce the Galois tame parametrization to five inputs (`WeilGroupFacts`).
- Prove `TypeRepContragredient`, Bushnell and Henniart 19.4 (`TypeContragredient`).
- Reduce the Galois side of the tame parametrization to seven named facts on the Weil group (`GaloisTameParam`).
- Five of the eight principal-series inputs are proved, and the other three are reduced to six smaller named inputs.
- The L-factor of a supercuspidal representation of GL(2) is 1, from one named input on zeta integrals.
- Compact induction of a character whose intertwining is J is admissible (BH 11.4), so CIndSupercuspidal is proved with no input.
- The supercuspidality of an admissible c-Ind of a cuspidal type, its admissibility from one named input, and an additive character of level one.
- The tame parametrization for GL(2), p odd, from cuspidal types and five named inputs.
- The classification of reducible 2-dimensional Weil-Deligne representations, and the non-supercuspidal part of the local Langlands correspondence for GL(2) from eight named inputs.
- The reduction of the local Langlands correspondence for GL(2), p odd, to six named inputs: the Artin map compatibilities, the two tame parametrizations, the rectifier, the supercuspidal L-factor and the non-supercuspidal part.
- The intertwining of a cuspidal type is J_alpha (BH 15.1), with the normalizer step proved.
- The intertwining of a simple stratum: the adjoint map, the exactness of BH 13.4, and the intertwining of psi_alpha and of a cuspidal type inside the normalizer.
- The groups E^x U^m_A are compact modulo the centre, so the compact induction of a cuspidal type is irreducible when its intertwining is J_alpha.
- The irreducibility criterion for compact induction (BH 11.4): c-Ind_J^G Lambda is irreducible when the intertwining of Lambda is J.
- The adapted basis of an unramified quadratic E, trace duality for p odd, and the simple stratum of a minimal pair.
- Cuspidal types of GL(2, F): the groups E^x U^m_A, the type characters of a simple stratum, compact induction and the main step of the irreducibility criterion.

## v0.5.1 (2026-11-27)

### Added

- Chain orders of M_2(F), their radicals, unit filtrations and normalizers, adapted embeddings of a quadratic E, and simple strata.
- The tame parameter sigma(L, xi) for a quadratic L: irreducibility, conjugacy and twist behaviour, determinant and injectivity for fixed L.
- Induction from W_L to W_K for a quadratic extension L/K: the index of W_L, the induced representation of dimension 2, the Mackey criterion, its determinant, twists, and Frobenius reciprocity.
- Minimal admissible pairs for GL(2): the ramification of a quadratic extension, each admissible pair is a twist of a minimal pair, and a minimal ramified pair has odd level.
- Admissible pairs of Bushnell and Henniart for GL(2): admissible characters of tame quadratic extensions, Hilbert 90, regularity, twists, levels, and the equivalence of pairs.

## v0.5.0 (2026-11-27)

### Added

- Strong approximation for SL(2) over Q at level K0(N), so the decomposition of GL2(A) and the uniqueness of the adelic lift hold with no hypothesis.
- Certified instances for lab experiment E5: the curves 11a1, 14a1, 15a1, 17a1 and 37a1 are semistable, and they are modular under ModularitySemistableQ or the hypotheses of the FLT bridge.
- The adelic dictionary for GL(2) over Q: the adelic lift of a modular form on Gamma0(N), its invariance and injectivity, and the decomposition of GL2(A), proved-mod strong approximation for SL(2).
- Pseudo-characters of dimension 2, and EichlerShimuraDeligne for each weight k >= 2 by congruences to weight 2, proved-mod the weight 2 case and four published theorems.

## v0.4.1 (2026-11-27)

### Added

- The Sturm bound for modular forms and cusp forms of weight k for Gamma0(N), and for any arithmetic group with period 1, in Langlands/Modular/Sturm.lean.

## v0.4.0 (2026-11-27)

### Changed

- This release closes milestone S3, Groups and smooth representations. It has no other change since v0.3.0.

## v0.3.0 (2026-11-27)

### Changed

- This release closes milestone S2, Global CFT and Tate's thesis. It has no other change since v0.2.0.

## v0.2.0 (2026-11-27)

### Fixed

- BreuilMezardTypes.lean: rename SmoothRep.IsIrreducible.of_iso to SmoothRep.Iso.isIrreducible. The old name is also declared in Smooth/Classification.lean, and the main build failed on the duplicate.

### Changed

- The docstrings of RamanujanGL, FunctorialityGL and ReciprocityGL now state the facts found by the F5 round trip. The statements are not changed.

### Added

- The stability of the oldspace under T_n for n prime to the level, the commutation of T_n with the inclusions and the level raising maps, and the newspace as the joint kernel of the trace maps, in Langlands/Modular/OldSpace.lean.
- The weight 2 case of EichlerShimuraDeligne from the Eichler-Shimura theorem of anthropics/fermats-last-theorem, proved-mod four named hypotheses, in Langlands/Bridge/AnthropicES.lean.
- T_n on cusp forms for Gamma0(N) with commutativity and the coefficient formula, the level raising maps B_d with their q-expansions, and the oldspace, in Langlands/Modular/HeckeTn.lean.
- Multiplicativity of the coefficients of a normalized Hecke eigenform, T_n on coefficient sequences and linearity of T_p, in Langlands/Modular/HeckeMul.lean.
- The bridge from WeierstrassCurve.modularity_of_semistableModel of anthropics/fermats-last-theorem to ModularitySemistableQ, proved-mod two named hypotheses, in Langlands/Bridge/AnthropicFLT.lean.
- The Hecke operators T_p and U_p on modular and cusp forms for Gamma0(N), with the q-expansion formula, commutativity and the recursion for eigenform coefficients, in Langlands/Modular/Hecke.lean.
- Fidelity checks F2 to F4 for RamanujanGL, FunctorialityGL and ReciprocityGL in Langlands/Fidelity/GlobalGL.lean.

## v0.1.49 (2026-11-27)

### Added

- Add Langlands/Statements/BreuilMezardFull.lean: the Breuil-Mezard statement BreuilMezardGL2QpFull with real deformation rings, potentially semistable lifts and type multiplicities, and its first fidelity checks. Quote the notes in formalization.yaml that contain a colon, so that the file is valid YAML.

## v0.1.48 (2026-11-27)

### Added

- Say in the docstring of LocalLanglandsGLFull that the epsilon factor is chosen with the family and is not fixed in dimension 2 or more, after the round trip check F5.

## v0.1.47 (2026-11-27)

### Added

- Add Langlands/Fidelity/LocalLanglandsFull.lean: the fidelity checks F2, F3 and F4 for LocalLanglandsGLFull, with LocalLanglandsGLFull 1 and the non-uniqueness of the epsilon factor in dimension 2.

- Add Langlands/Padic/LogTeich.lean and Langlands/Padic/Semistable2.lean: the logarithm of Teichmuller elements, phi(t) = p t, B_st with its Galois action, Frobenius and monodromy, and the semistable and potentially semistable representations.

## v0.1.46 (2026-11-27)

### Added

- Add Langlands/Local/BreuilMezardSym.lean: the irreducibility of the Serre weights Sym^a for a < p, and the type multiplicities over a general field with Brauer-Nesbitt.

## v0.1.45 (2026-11-27)

### Added

- Add Langlands/Local/LanglandsFamilyPairsEps.lean: the epsilon factor of pairs for GL_1 x GL_1, the link of the Tate epsilon condition to the concrete epsilon factor, additivity on direct sums, and the uniqueness of the zeta generator.

## v0.1.44 (2026-11-27)

### Added

- Add Langlands/Groups/LGroup.lean: pinned automorphisms of Chevalley groups, the L-group of a quasi-split group with adjoint dual group, and the L-group of the unitary group U(n).

## v0.1.43 (2026-11-27)

### Added

- Add Langlands/Local/BreuilMezardLattices.lean: the Brauer-Nesbitt theorem for the Serre weight multiplicities, the trivial representation, and the coefficient fields for the Breuil-Mezard statement.

## v0.1.42 (2026-11-27)

### Added

- Add Langlands/Local/LanglandsFamilyPairs.lean: tensor products of Weil-Deligne representations, Whittaker models, the Rankin-Selberg zeta integrals, the L-factors and epsilon factors of pairs, IsLanglandsFamilyPairs and LocalLanglandsGLFull.

## v0.1.41 (2026-11-27)

### Added

- Add Langlands/Groups/SplitReductive.lean: split tori of root data, the adjoint Chevalley group with its torus and root subgroups, GL_n checked against its root datum, and the L-group of a torus.

## v0.1.40 (2026-11-27)

### Added

- Add Langlands/Local/BreuilMezardTypes.lean: inertial types, Henniart types by their defining property, Jordan-Holder multiplicities of reductions of lattices, sigma(lambda, tau) and n_ab(lambda, tau).

- Add Langlands/Padic/Semistable.lean: epsilon is not one, the behaviour of log[epsilon] under ring maps, the Galois action and the Frobenius, and the Kummer cocycle on the tilt.

## v0.1.39 (2026-11-27)

### Added

- Add Langlands/Groups/ChevalleySteinberg.lean: the root space decomposition of the Geck algebra, the commutation of root elements and the simplest Chevalley commutator formula.

## v0.1.38 (2026-11-27)

### Added

- Add Langlands/Padic/DeRhamNonzero.lean and Langlands/Padic/Crystalline.lean: B_dR of O_Cp is not zero, A_cris with its Frobenius and Galois action, t = log[ε], B_cris, IsCrystallineQp and the monodromy operator on B_st.

## v0.1.37 (2026-11-27)

### Added

- Prove Langlands.heckeFunctionalEquation, Hecke's theorem for each Hecke character of each number field.

## v0.1.36 (2026-11-27)

### Added

- Add Langlands/Groups/ChevalleyRoots.lean: root elements for all roots, coroot elements, the torus action and the adjoint root datum of a root system.

- Add Langlands/Deformation/Framed.lean: framed deformation functors, universal framed deformation rings, the quotients by sets of points and the multiplicity of the special fiber.

## v0.1.35 (2026-11-27)

### Added

- Add Langlands.Tate.heckeFunctionalEquation_of_unramified_general, the Hecke functional equation for each character unramified at the finite places, with any shifts and signs.

## v0.1.34 (2026-11-27)

### Added

- Hecke's functional equation for each Hecke character of a number field with one shift at all infinite places.

- The Hilbert-Samuel polynomial of a noetherian local ring, its degree dim R, and the existence of the multiplicity e(R) >= 1.

- The Q_p-algebra structure on B_dR, the Galois action on the ring of integers of C_p, and de Rham representations of the absolute Galois group of Q_p.

- Hecke's functional equation for ramified characters of a general number field with one shift and one sign, and for every character of a field with one infinite place.

## v0.1.33 (2026-11-27)

### Added

- The elementary adjoint Chevalley group in characteristic zero from the Geck construction, with root elements, Weyl elements and the adjoint torus.

- The functoriality of B_dR^+ and B_dR, the group action on them, de Rham representations and the Hodge-Tate filtration.

- The Hilbert-Samuel function and multiplicity of a noetherian local ring, with the artinian and discrete valuation cases.

- Hecke's functional equation for unramified characters of a general number field with one shift and any signs at the complex places.

## v0.1.32 (2026-11-27)

### Added

- The theta series with a periodic coefficient over a general number field, its transformation law with Gauss sums, and its unfolding.

- Prove Hecke's functional equation for the unramified Hecke characters of a general number field with a parallel shift and complex weights of one sign.

- Prove the functional equation of the completed partial Hecke sum of a fractional ideal of a number field with the partial sum of the dual ideal.

- Prove that the weighted theta series of a fractional ideal and its dual form a functional equation pair, and that the completed partial Hecke sum is entire.

## v0.1.31 (2026-11-27)

### Added

- Prove the unfolding of the weighted theta series of a number field over the units, with its absolute convergence.

- Prove the Mellin formula of the weighted theta series of a number field in the coordinates of the norm and the units.

- State Serre's weight in the wild case and the full strong form of Serre's conjecture.

- Prove the weighted theta formula for a fractional ideal of a number field and its dual ideal.

## v0.1.30 (2026-11-27)

### Added

- Prove the theta transformation formula with a weight on the mixed space of a number field.

- State the local Langlands correspondence for a general torus, the strong form of Serre's conjecture in the tame case, and a shape of the Breuil-Mezard conjecture.

## v0.1.29 (2026-11-27)

### Added

- The Hecke functional equation for every Hecke character of an imaginary quadratic field, in `Langlands.Tate.HeckeWeightUnramified`.

- The Hecke functional equation for the ramified Hecke characters of an imaginary quadratic field with any infinite type, in `Langlands.Tate.HeckeWeightFE`.

## v0.1.28 (2026-11-27)

### Added

- The epsilon factor conditions of the local Langlands family for GL(1), with existence and uniqueness for n = 1, in `Langlands.Local.LanglandsFamilyEps`.

- The Gauss sums of the periodic coefficient of a Hecke character, with the vanishing, the evaluation and the norm, in `Langlands.Tate.PeriodicGauss`.

- The Cartan decomposition of GL(2) and the proof that a Jacquet cuspidal representation is supercuspidal, in `Langlands.Smooth.CuspidalCoefficients`.

## v0.1.27 (2026-11-27)

### Added

- The weighted functional equation for the lattices of an imaginary quadratic field and the periodic coefficient of a Hecke character, in `Langlands.Tate.RayClassHeckeWeightFE`.

- Jacquet's lemma for GL(2) and the classification of the irreducible admissible representations that are not cuspidal, in `Langlands.Smooth.JacquetFinite`.

- The classification of the irreducible representations of GL(2) that are not cuspidal, with a finite dimensional Jacquet module, in `Langlands.Smooth.Classification`.

- The weighted theta series and the functional equation of the weighted Epstein zeta function of a lattice in C, in `Langlands.Tate.RayClassHeckeWeight`.

- The length 2 of the principal series of GL(2) when chi_1 = chi_2 |.|, with an irreducible Steinberg subspace, in `Langlands.Smooth.LengthTwo`.

- The Hecke functional equation for each Hecke character of an imaginary quadratic field with parameter n = 0 at infinity, in `Langlands.Tate.RayClassHecke`.

- The irreducibility of the twisted Steinberg representation and the length 2 of the reducible principal series, in `Langlands.Smooth.Steinberg`.

## v0.1.26 (2026-11-27)

### Added

- The irreducibility criterion for the principal series of GL(2) in both directions, in `Langlands.Smooth.ReducibleQuotient`.

- The identity |tau(chi)|^2 = N(f) for the Gauss sum of a primitive ray class character, and its independence of J, in `Langlands.Tate.RayClassGaussNorm`.

- The reducible principal series of GL(2) with a line of chi o det, and the twisted Steinberg quotient, in `Langlands.Smooth.ReducibleCase`.

- The evaluation of the ray class Gauss coefficient by the Gauss sum when (beta) f J d is prime to f, in `Langlands.Tate.RayClassGaussEval`.

- Tate's local functional equation for an unramified character on all locally constant functions with compact support, in `Langlands.Local.GL1EpsilonUnramifiedFull`.

- The vanishing of the ray class Gauss coefficient when (beta) f J d is not prime to f, in `Langlands.Tate.RayClassGaussVanish`.

## v0.1.25 (2026-11-26)

### Added

- Tate's local functional equation for a ramified character on all locally constant functions with compact support, and the nonvanishing of the Gauss integral, in `Langlands.Local.GL1EpsilonRamified`.

- The G1b shapes `Langlands.Shapes.LocalLanglands` and `Langlands.Shapes.Functoriality`, with the missing notions as fields of interface structures.

- Smooth: the irreducibility criterion for the principal series of GL2.

- Local: the decomposition of Schwartz-Bruhat functions into balls and the linearity of the zeta integral.

## v0.1.24 (2026-11-26)

### Added

- Tate: the vanishing of the coefficient sum and the twist of the ray class Gauss sum.

- Frobenius reciprocity for the principal series of GL2, the Jacquet modules of its subrepresentations, and the reduction of the irreducibility criterion to two statements.

- Tate's local functional equation for GL(1) with the epsilon factor, for the standard test functions in the unramified and the ramified case.

- The partial L-series of a ray class character of an imaginary quadratic field as shifted Epstein zeta functions, with their functional equation and the dual side in Gauss sums.

## v0.1.23 (2026-11-26)

### Added

- The Jacquet module of the principal series of GL2 has dimension 2, with its exact sequence of torus representations.

- The local Langlands correspondence for GL(1) with the standard L-factors, from Tate's local computation of the zeta integral.

- Shifted and twisted Epstein zeta functions of a lattice, with their functional equation, and the periodicity of a ray class character modulo the conductor.

## v0.1.22 (2026-11-26)

### Added

- Langlands.Smooth.Bruhat: the Bruhat decomposition of GL_2, Jacquet's lemma, and the exactness of the Jacquet functor for a unipotent group that is a union of compact open subgroups, with the case of GL_2.

- Langlands.Tate.HeckeRamified: the conductor as a product over the ramified places, characters of ray class type, their identification with characters of the ray class group, and the Euler product and Dirichlet series of their L-functions.

## v0.1.21 (2026-11-26)

### Changed

- Langlands.Tate.DedekindFE and Langlands.Tate.LocalRamified: two proofs no longer depend on behaviour of the elaborator that changes in v4.36.0.

### Added

- Langlands.Local.GL1: Schur's lemma for commutative groups, the bijection rec_1 for GL_1 through the local Artin map with its central character, twist and dual conditions, the m = 0 case, and the reduction of LocalLanglandsGL 1 to the GL_1 L-factor condition GL1LFactor.

- Langlands.Smooth.PrincipalSeries: the modulus character of the Borel subgroup of GL_2, the normalized principal series, the Iwasawa decomposition, the admissibility of the principal series, the surjection from its Jacquet module onto the inducing character and the right exactness of the Jacquet functor.

## v0.1.20 (2026-11-26)

### Added

- Langlands.Tate.LocalRamified: the finite Gauss sum at a ramified place, the bound |τ|² = q^a, the vanishing of the local factor and the local epsilon factor of a ramified character.

## v0.1.19 (2026-11-26)

### Added

- `Langlands/Smooth/Induction.lean`: the first part of tier T5. The file proves that the smooth vectors form the largest smooth subrepresentation, and that a subrepresentation of an admissible representation is admissible. It defines smooth induction and proves Frobenius reciprocity, and it defines the Jacquet module and proves its universal property. It gives the Borel subgroup, the unipotent radical and the torus of GL_2(K), and the principal series as an induced representation.

## v0.1.18 (2026-11-26)

### Added

- `Langlands/Tate/HeckeClassTwist.lean`: the theorem of Hecke for chi |.|^s_0, with chi of class group type and s_0 any complex number. The file proves a general shift lemma for twists by a power of the norm, and it shows that these twists are exactly the Hecke characters that are unramified at each finite place with infinite components |.|_w^s_0. It also proves that the idele norm is continuous and defines the Hecke character x -> |x|^s for each number field.

- `Langlands/Groups/RootDatum.lean`: the first part of tier T2. The file defines the dual root datum as the flip of Mathlib and proves that it is involutive and functorial. It gives the root data of GL_n, SL_2, PGL_2 and split tori, and it proves that GL_n is self-dual, that the dual of SL_2 is PGL_2, and that the dual of a torus is the torus of the dual lattice. It defines the combinatorial L-group datum of a quasi-split group: a based root datum with an action that keeps the base.

## v0.1.17 (2026-11-26)

### Added

- `Langlands/Tate/HeckeUnramified.lean`: the theorem of Hecke for the Hecke characters of class group type. These characters are unramified at each finite place and trivial at each infinite place. The file shows that such a character chi comes from a character psi of the class group, that its conductor is (1) and its archimedean parameters are 0, and that Lambda(s, chi) = 2^(r_2) |d_K|^(-s/2) Lambda(s, psi). The conclusion of `HeckeFunctionalEquationAt K` follows from the functional equation of the class group L-function.

## v0.1.16 (2026-11-26)

### Added

- `Langlands/Tate/ClassCharacter.lean`: the L-functions of class group characters. The file proves the Dirichlet series identity for Re u > 1, the functional equation xi(1 - u, psi) = psi([d]) xi(u, psi^-1), and for psi other than 1 the entire continuation and the functional equation at all u.

## v0.1.15 (2026-11-26)

### Added

- `Langlands/Tate/HeckeNormPower.lean`: the theorem of Hecke for the Hecke characters x -> |x|^s_0 of each number field K. These characters are unramified everywhere, their archimedean parameters are n = 0 and t = s_0, and their conductor is (1). Their completed L-function is Lambda_K(s + s_0), so the conclusion of `HeckeFunctionalEquationAt K` holds with sigma = Re s_0, W = |d_K|^(sigma - s_0) and poles at -s_0 and 1 - s_0. This is the full polar case of the theorem.

## v0.1.14 (2026-11-26)

### Added

- `Langlands/Tate/HeckeOne.lean`: the data of `HeckeFunctionalEquationAt` for the trivial Hecke character. Its archimedean parameters are 0, the archimedean factor for these parameters is 2^(r_2) Gamma_K(s), and the local factor at a finite place v is (1 - N(v)^(-s))^(-1).

- `Langlands/Tate/DedekindEuler.lean`: the Euler product of the Dedekind zeta function. For Re s > 1, zeta_K(s) is the product over the primes p of (1 - N(p)^(-s))^(-1). So the finite L-function of the trivial Hecke character is zeta_K.

- `Langlands/Tate/HeckeTrivial.lean`: the theorem of Hecke for the trivial Hecke character of each number field K. The completed function xi_K has simple poles at 0 and 1. The completed L-function Lambda(s) = 2^(r_2) |d_K|^(-s/2) xi_K(s) satisfies Lambda(s) = |d_K|^(1/2 - s) Lambda'(1 - s), with root number 1. So the conclusion of `HeckeFunctionalEquationAt K` holds for the trivial character.

## v0.1.13 (2026-11-26)

### Added

- `Langlands/Tate/DedekindFE.lean`: the functional equation of the Dedekind zeta function of each number field K. The completed function xi_K(u) is |d_K|^(u/2) Gamma_K(u) zeta_K(u) for Re u > 1, it is holomorphic outside u = 0 and u = 1, and xi_K(1 - u) = xi_K(u). This is the case of the trivial character of the theorem of Hecke.

- `Langlands/Tate/UnitClass.lean`: the integral ideals I with a I principal are the ideals in the class of the inverse of a, and a generator of a I has the norm N(a) N(I). So the Mellin transform of the unit theta function is a multiple of the partial zeta function of the class of the inverse of a.

## v0.1.12 (2026-11-26)

### Added

- `Langlands/Tate/UnitMellin.lean`: the change of variables of Mathlib's `expMapBasis` in the integral of the Gamma factor of a number field, and the Mellin transform of one theta term integrated over all unit coordinates c in R^r. This is the second step of the proof of Hecke of the functional equation of the Dedekind zeta function.
- `Langlands/Tate/UnitUnfold.lean`: the unfolding of the unit theta function over the units of O_K, and the Mellin transform of the unit theta function as a Dirichlet series over the integral ideals I with a I principal. This is the third step of the proof of Hecke of the functional equation of the Dedekind zeta function.

## v0.1.11 (2026-11-26)

### Added

- `Langlands/Tate/UnitTheta.lean`: the theta function of a fractional ideal averaged over the units with an integral over [0, 1)^r, its transformation formula with the dual ideal, its decay at infinity, and the pair of the two functions as a `WeakFEPair`. This is the first step of the proof of Hecke of the functional equation of the Dedekind zeta function of each number field.

## v0.1.10 (2026-11-26)

### Added

- `Langlands/Tate/QuadraticDedekind.lean`: the Dedekind zeta function of an imaginary quadratic field as the class zeta function at 2u, with its holomorphic continuation to C minus {0, 1} and its functional equation under u to 1 - u. The file proves that each unit of the field is a root of unity and counts the generators of a principal ideal J I.

## v0.1.9 (2026-11-26)

### Added

- `Langlands/Tate/IdealZeta.lean`: the trace form zeta function of a nonzero fractional ideal of a number field, its continuation, its residue at s = n and its functional equation with the dual ideal for the trace form. The file also proves that two lattices with the same theta function and the same covolume have the same completed Epstein zeta function.
- `Langlands/Tate/ImaginaryQuadratic.lean`: the class zeta function of an imaginary quadratic field, a sum over the ideal classes, with its Dirichlet series and its functional equation under s to 2 - s. The file proves that each term depends only on the ideal class, with the identity theorem for holomorphic functions.

### Fixed

- `manifests/statements.sha256` has the hash of each of the 21 files of `Langlands/Statements/`. Before, it did not list 13 of them, and the hash of `Galois.lean` was the hash before the change of #49. Row Q4 of the trust report reads this file.

## v0.1.8 (2026-11-26)

### Added

- `Langlands/Tate/EpsteinZeta.lean`: the Epstein zeta function of a full lattice in a real inner product space, its meromorphic continuation, the functional equation that relates the lattice to its dual lattice, and the residue at s = n. The file also proves that the dual of the dual lattice is the lattice and that the dual lattice has the inverse covolume.

## v0.1.7 (2026-11-26)

### Added

- `Langlands/Statements/GSp4.lean`: `LocalLanglandsGSp4`, the theorem of Gan and Takeda, with GSp(4) as a matrix group, its L-parameters into GSp(4, C) and the size of each discrete L-packet.
- `Langlands/Statements/NumberFieldGL.lean` and `Reciprocity.lean`: the algebraic and regular algebraic cusp forms of Clozel through the Capelli operator, l-adic Galois representations of a number field, and the statements `ReciprocityGL` (open, weak form), `AutomorphicToGalois` and `GlobalJacquetLanglandsGL2`.
- `Langlands/Tate/GlobalLattice.lean`, `DedekindTheta.lean` and `DedekindMellin.lean`: the lattice of a fractional ideal with its covolume and its dual, the theta transformation formula for a number field, the Gamma factor of a number field and the Mellin transform of one term of the theta function.

### Fixed

- `Langlands/Statements/Galois.lean`: the docstring of `ArtinConjecture` now says correctly how the poles of the completed L-function and of L(s, rho) are related.

## v0.1.6 (2026-11-26)

### Added

- `Langlands/Tate/NonArchimedeanCharacter.lean`, `NonArchimedeanGauss.lean` and `NonArchimedeanLocalEquation.lean`: the invariance of the multiplicative measure at a finite place, the vanishing of the zeta integral of a ramified character on the integers, Gauss sums with the absolute value q^(-a/2), and the local functional equation of Tate's thesis at a finite place for an unramified and for a ramified character, with an explicit epsilon factor.
- `Langlands/Statements/FunctionField.lean`: `ReciprocityFunctionFieldGL`, the theorem of L. Lafforgue for GL(n) over a global function field, with the places, the adele ring, cusp eigenforms, Hecke operators and l-adic Galois representations of a function field.

## v0.1.5 (2026-11-26)

### Added

- `Langlands/Tate/NonArchimedean*.lean`: the Haar measure on the completion at a finite place, the local zeta integral, and its value at an unramified place, which is the local factor of the Hecke L-function. The Fourier transform of the characteristic function of the integers for an additive character with a given conductor.
- `Langlands/Tate/Poisson*.lean`: the Poisson summation formula on a full lattice of a real inner product space, with the covolume and the dual lattice, and the theta transformation formula.
- `Langlands/Statements/Smooth.lean`, `WeilDeligne.lean` and `GodementJacquet.lean`: smooth representations, Weil-Deligne representations and the standard L-factor of a representation of GL(n).
- `Langlands/Statements/LocalLanglands.lean`: `LocalLanglandsGL`, `LocalLanglandsGL2`, `LocalLanglandsSL2` and `JacquetLanglandsGL2`.
- `Langlands/Statements/Automorphic.lean` and `GlobalGL.lean`: cusp forms on GL(n) over the adeles, Hecke operators, Satake parameters, and `RamanujanGL`, `FunctorialityGL`, `SymPowerFunctoriality` and `BaseChangeCyclic`.
- `Langlands/Statements/HasseWeil.lean`, `FundamentalLemma.lean` and `PadicGalois.lean`: `HasseWeil`, `FundamentalLemma` and `FontaineMazurGL2Q`, and the vocabulary for the conjecture of Breuil and Mezard.

## v0.1.4 (2026-11-26)

### Added

- `Langlands/Bridge/NYLLGlobal.lean`: the proofs `Bridge.globalReciprocity` of `GlobalReciprocity` and `Bridge.globalExistence` of `GlobalExistence`, from the port of global class field theory. The Artin map is the geometric global norm residue map of the port.
- `Langlands/Tate/`: the archimedean local theory of Tate's thesis. It has the local zeta integrals at the real and the complex places, the Gamma factors, the Fourier transforms of the standard test functions, the local root numbers and the local functional equations, and the products over the infinite places of a number field.
- `docs/cross-check.md`: the comparison of three project statements with riemann-lean, and the reason why the cross-check package is not built.
- `scripts/L4LPackage.lean`: lean4lean on all the modules of the package in one environment.

### Changed

- The job lean4lean of the workflow trust runs `scripts/L4LPackage.lean`. The old command loaded one environment for each module in parallel, and the runner did not have sufficient memory.
- `Comparator/Challenge.lean` and `comparator.json` pin `Bridge.globalReciprocity`, `Bridge.globalExistence`, `Bridge.kroneckerWeber` and `heckeFunctionalEquationAt_rat`.

## v0.1.3 (2026-11-26)

### Added

- `Langlands/Hecke/Rational.lean`: the proof `heckeFunctionalEquationAt_rat` of Hecke's theorem for Q. A Hecke character of Q is a primitive Dirichlet character times a power of the idele norm. Its completed L-function is the completed Dirichlet L-function at a shifted point, and the functional equation, the root number and the poles come from Mathlib.

### Changed

- `Langlands/Statements/Hecke.lean`: the new statement `HeckeFunctionalEquationAt K` is Hecke's theorem for one number field. `HeckeFunctionalEquation` is now this statement for all number fields. The content of the statement is the same.

- `Langlands/Ported/NYLL`: the port of global class field theory from n-yamaguchi-0729/ClassFieldTheory. The port adds 114 files to the 692 files of the local theory. It has finite abelian global reciprocity, the existence theorem, the Artin map from the idele class group to the abelianized absolute Galois group, and the theorem of Kronecker and Weber. The changes for the Mathlib of the project pin are in `manifests/ported.yaml`.
- `Langlands/Bridge/NYLLGlobal.lean`: the proof `Bridge.kroneckerWeber` of the statement `KroneckerWeber`.

- `Langlands/Statements/Galois.lean`: Galois representations of modular forms with a character, Frobenius elements, inertia and complex conjugation in the absolute Galois group of Q, and the Artin L-function with the factors at the ramified primes. The statements are `EichlerShimuraDeligne`, `SerreModularityWeak`, `ArtinConjecture` and `ArtinOdd2Q`.
- `Langlands/Statements/Maass.lean`: the hyperbolic Laplacian, square integrable eigenfunctions on congruence quotients, Maass cusp forms with a character and the normalized Hecke operators. The statements are `SelbergEigenvalue` and `RamanujanMaass`.
- `Langlands/Fidelity/Galois.lean` and `Langlands/Fidelity/Maass.lean`: the fidelity checks of these statements. A Frobenius element and a complex conjugation exist, the Artin L-function of the trivial representation is the Euler product of the Dedekind zeta function, and the constant function shows that the conditions in `SelbergEigenvalue` and `RamanujanMaass` are necessary.

## v0.1.2 (2026-11-25)

### Added

- `Langlands/Statements/Hecke.lean`: Hecke characters of a number field, their conductor, the finite L-function as an Euler product, the archimedean Gamma factors and the completed L-function. The statement `HeckeFunctionalEquation` gives the meromorphic continuation and the functional equation of the completed L-function. The statement `ArchimedeanParametersExist` gives the archimedean parameters. Neither statement is proved yet.
- `Langlands/Statements/TorusInduced.lean` and `Langlands/Torus/Induced.lean`: the statement `LocalLanglandsTorusInduced` and its proof `localLanglandsTorusInduced`. For a finite extension L of K, the characters of the units of L correspond to the classes in the first cohomology of the Weil group of K with values in the coinduced module. The relation uses a local Artin map of L and Shapiro's isomorphism.
- `Langlands/WeilGroup/Embedding.lean`: the Weil group is Hausdorff, and `weilEquiv` is an isomorphism of topological groups from the Weil group of L to its image in the Weil group of K.

- `Langlands/WeilGroup/Restrict.lean`: for a finite extension L of K in the algebraic closure, the subgroup of the Weil group of K that fixes L is open, of finite index, and normal when L is normal over K. The map `weilHom` from the Weil group of L to the Weil group of K is injective and continuous, with this subgroup as its image. It multiplies the degree by the residue degree of L over K.

- `comparator.json`, `Comparator/Challenge.lean` and `Comparator/Solution.lean`: the challenge for `lake comparator`, with the pinned statements of `localReciprocityGL1`, `Bridge.localExistence` and `localLanglandsTorusSplit`. The trust workflow has a new job that runs `lake comparator --paranoid`. This is row Q4 of the trust report.

- `Langlands/Reciprocity/GL1.lean`: the proof `localReciprocityGL1` of the statement `LocalReciprocityGL1`. For each nonarchimedean local field there is exactly one local Artin map from the units of the field to the abelianized Weil group.
- `Langlands/Reciprocity/Exists.lean`: the existence `exists_isLocalArtinMap`. The map is the inverse of the injection `toGaloisAb` composed with the absolute local Artin map of the port. The image of the units is the image of the inertia subgroup, and the map is continuous in both directions.
- `Langlands/Reciprocity/Unique.lean`: the uniqueness `isLocalArtinMap_unique`, through the uniqueness of coherent families of finite Artin maps in the port.

- `Langlands/Cohomology/Shapiro.lean`: continuous one-cocycles, coboundaries and the first continuous cohomology group. Shapiro's lemma `Shapiro.shapiro` gives an isomorphism from the first cohomology of a coinduced module from an open subgroup H to the group of continuous homomorphisms on H.

- `Langlands/WeilGroup/Degree.lean`: the residue field of the algebraic closure is algebraically closed, and the Frobenius has infinite order. The degree map `WeilGroup.degree` from the Weil group to the integers has the inertia subgroup as its kernel, and it is surjective and locally constant. A geometric Frobenius has degree one.
- `Langlands/WeilGroup/Inertia.lean`: the checks F2 and F3 for the topology of the Weil group. The inertia subgroup is compact (`isCompact_inertia`). In the subspace topology from the absolute Galois group, the inertia subgroup is not open (`not_isOpen_inertia_induced`).

## v0.1.1 (2026-11-25)

### Added

- `Langlands/Statements/Torus.lean`: the statement `LocalLanglandsTorusSplit n`, the local Langlands correspondence for the split torus of rank n. The bijection is fixed: it is the composite with a local Artin map.
- `Langlands/Torus/Split.lean`: the proof `localLanglandsTorusSplit`, and `WeilGroup.Ab.lift`, which factors a continuous homomorphism to a commutative Hausdorff group through the abelianization of the Weil group.
- `Langlands/WeilGroup/Dense.lean`: the ring `integers K` is local, so each element of the absolute Galois group fixes its maximal ideal. The absolute Galois group is compact, also in characteristic p. The map to the Galois group of the residue field is continuous, surjective and open. The Weil group is dense in the absolute Galois group (`denseRange_toGalois`).
- `Langlands/WeilGroup/Ab.lean`: the map `toGaloisAb` from the abelianization of the Weil group to the abelianization of the absolute Galois group is continuous and injective, and `mem_range_toGaloisAb` gives its range. The topological abelianization of the Weil group is Hausdorff.

### Added

- `Langlands/Ported/NYLL/`: 341 more files from n-yamaguchi-0729/ClassFieldTheory at commit fc644f4. The port now has all the theorems of `ClassFieldTheory/Theorems/LocalClassFieldTheory`: local existence, the coherent family of local Artin maps, its uniqueness, the normalization at a uniformizer and profinite local reciprocity. The entry `nyll` of `manifests/ported.yaml` lists the changes for the Mathlib of the project pin.
- `Langlands/Bridge/NYLL.lean`: `localExistence` proves the statement `Langlands.LocalExistence`. The lemma `exists_intermediateField_of_finiteAbelianExtension` moves a finite abelian extension from the separable closure to the algebraic closure and keeps the norm group.

## v0.1.0 (2026-11-25)

### Changed

- This release closes milestone S0. It has the same Lean content as v0.0.2. The statements of S0 are in Langlands/Statements, and the bridges and the fidelity checks of S0 are complete.

## v0.0.2 (2026-11-25)

### Added

- `Langlands/Statements/Modularity.lean`: the statements `ModularityEllipticQ`, `ModularitySemistableQ`, `HasseWeilEllipticQ`, `RamanujanPeterssonHolomorphic` and `SatoTate`, with the structure `IsNormalizedEigenform` and the predicate `HasCMOverQ`. The coefficients of an elliptic curve come from `WeierstrassCurve.LFunction` in Mathlib, and the coefficients of a cusp form come from its $q$-expansion.

- `Langlands/Fidelity/ClassField.lean`: the positive instances `localExistence_top` and `kroneckerWeber_bot`, and the lemma `normGroup_bot`.
- `Langlands/Fidelity/Modularity.lean`: the total mass of the Sato-Tate measure, the CM curve $y^2 = x^3 - x$ and the curve $X_0(11)$ without CM.
- `Langlands/Ported/FormalConjectures/Wikipedia.lean`: the statements of modularity, Sato-Tate, Ramanujan-Petersson for $\tau$ and Hasse-Weil from formal-conjectures at commit 9097e2f, as `def ... : Prop`.
- `Langlands/Bridge/FormalConjectures.lean`: `HasseWeilEllipticQ` implies the Hasse-Weil statement of formal-conjectures over $\mathbb{Q}$. The statement `modularity_conjecture` of formal-conjectures is false as stated, because it reads the coefficients in the parameter $q_N$ and not in $q_1$ (`not_modularity_conjecture`).
- `manifests/ported.yaml`: the record of each ported source.
- `Langlands/Ported/NYLL/`: the port of finite abelian local reciprocity from n-yamaguchi-0729/ClassFieldTheory at commit fc644f4. These are the 327 files of the import closure of `ClassFieldTheory.finiteAbelianLocalReciprocity`, with the Mathlib names of v4.35.0. The entry `nyll` of `manifests/ported.yaml` lists the changes.
- `Langlands/Bridge/NYLL.lean`: `finiteAbelianLocalReciprocity` for a finite abelian extension in an algebraic closure, with the kernel given by `Langlands.normGroup`. This is the first theorem of the project with a full proof.
- `Langlands/Fidelity/ClassField.lean`: the checks F2 and F3 for the class field statements. `LocalReciprocityGL1` implies finite abelian local reciprocity (F2). Without the condition at a uniformizer the local reciprocity map is never unique, and this proof uses no hypothesis (F3). A map is a geometric Artin map if and only if its composite with inversion is an arithmetic Artin map (F3).
- `Langlands/Fidelity/Modularity.lean`: `ModularityEllipticQ` implies `ModularitySemistableQ` (F2), and `SatoTate` contradicts the variant with the uniform measure (F3).
- `Langlands/Fidelity/ClassField.lean` and `Langlands/Fidelity/Modularity.lean`: the positive instances `isArtinMap_bot` for `GlobalReciprocity` and `satoTate_full` for `SatoTate`.
- `Langlands/Bridge/FormalConjectures.lean`: the bridge `satoTate_conjecture_of_satoTate` from `SatoTate` to the Sato-Tate statement of formal-conjectures, with the hypotheses `ApAgree` and `HasseBound`, and the bridge `ramanujan_petersson_of_ramanujanPeterssonHolomorphic` from `RamanujanPeterssonHolomorphic` to the statement for $\tau$, with the hypothesis `DeltaIsEigenform`.
- `manifests/statements.sha256`: the hashes of the three files of `Langlands/Statements/`. The workflow `check` now compares them (check F7 of spec 06.3).

### Changed

- `formalization.yaml` uses the key `BLGHT11` for the paper of Barnet-Lamb, Geraghty, Harris and Taylor.
- `formalization.yaml` lists the sources of the modularity statements, the copied statements of formal-conjectures, the classification and the status of each main result.

## v0.0.1 (2026-11-25)

### Added

- The package `Langlands` on Lean v4.35.0 and Mathlib v4.35.0.
- The workflows `build`, `check`, `trust` and `scorecard`, and the scripts `Export.lean`, `Decls.lean`, `axioms.py`, `scan.sh` and `style.py`.
- `Langlands/Statements/Basic.lean`: the Weil group `WeilGroup K` of a nonarchimedean local field as a subgroup of the absolute Galois group, its topology, the inertia subgroup, `IsGeometricFrobenius`, the abelianization `WeilGroup.Ab` and the restriction to a finite abelian extension. The file has no `sorry`.
- `Langlands/Statements/ClassField.lean`: the statements `LocalReciprocityGL1`, `LocalExistence`, `GlobalReciprocity`, `GlobalExistence` and `KroneckerWeber`, with the structures `IsLocalArtinMap` and `IsArtinMap` in the geometric normalization.
