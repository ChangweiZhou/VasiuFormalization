# CMMainTheorem (Shimura 5.4 with level): lemma list

Target: `VasiuICM.CanonicalShimuraModel.CMMainTheorem` (CMMainTheoremStatement.lean).
Already proved: `stage_isCanonicalModel_of_cmMainTheorem` (CMStageReciprocity.lean), so this
theorem is the only open input of M1's canonical-model step.

Order of work (each a Lean statement in RequestProject/Vasiu/CM*.lean):

CM-1 Lattices are ideals (no CFT).  File CMIdealLattice.lean.
  1a `hodgeVecR_mulVec_J`  : φ_J(J x) = i·φ_J(x).
  1b `hodgeVec_action`     : φ_J(action(e) x) = embedding(e)·φ_J(x).
  1c `orbitEquiv v₀`       : E ≃ₗ[ℚ] ℚ², e ↦ action(e) v₀ (v₀ ≠ 0).
  1d `latticeIdeal G v₀`   : 𝔞_G = {e : action(e)v₀ ∈ q_G ℤ²}, a ℤ-lattice in E, with
                             φ_J(q_G ℤ²) = φ_J(v₀)·ι(𝔞_G); torsion points likewise.
CM-2 Idelic action on lattices.  File CMIdelicLattice.lean.
  2a 𝔞_{h(s)G} = s⁻¹·𝔞_G locally at every ℓ (ℓ-adic completion), from the definition of
     `adelicAction` (reflex norm) and `rationalAdelicLatticeBasisChange`.
  2b reduction: the statement for (G, s) follows from the statement for ideals 𝔞 ⊂ E and
     the idele s; torsion points t ∈ E/𝔞 ↦ s⁻¹t ∈ E/s⁻¹𝔞.
CM-3 The j part (first main theorem).  Bridge file Bridge/PaperLibShimura.lean.
  3a port of PaperLib ShimuraReciprocity's private lemma with the Artin isomorphism named
     (Apache 2.0): Art(g) j(q) = j(g⁻¹·q) for proper classes of discriminant -n.
  3b transport to proper ideals of an order O ⊂ E and to ideles: j(𝔞)^σ = j(s⁻¹𝔞).
  3c consequence: ∃ c ≠ 0, σ g₂(𝔞) = c⁴ g₂(s⁻¹𝔞), σ g₃(𝔞) = c⁶ g₃(s⁻¹𝔞).
  `#print axioms` on every ported theorem before use (PaperLib has a private axiom elsewhere).
CM-4 The torsion part (second main theorem).  File CMTorsionReciprocity.lean.
  4a algebraic model: E_𝔞 : y² = 4x³ − g₂x − g₃ over a number field L; analytic iso
     ℂ/𝔞 ≅ E_𝔞(ℂ) via (℘, ℘') (Mathlib Weierstrass + TauCeti period pairs).
  4b good reduction at almost all primes (PaperLib PotentialGoodCM) and injectivity of
     reduction on prime-to-p torsion.
  4c Frobenius lift: for a degree-one prime 𝔓 of L over 𝔭 ⊂ O_E with good reduction, the
     isogeny E_𝔞 → E_{𝔭⁻¹𝔞} induced by ℂ/𝔞 → ℂ/𝔭⁻¹𝔞 reduces to Frobenius (PaperLib
     DeuringReduction / VeluReduction).
  4d Chebotarev (TauCeti `infinite_frobeniusPrimeSet`, any Galois L/K) to pick 𝔓 with
     Frob = σ|L, then the root-of-unity ambiguity killed by 4b.
  4e idele bookkeeping: from σ|L = Frob_𝔓 and s ↦ 𝔭 to the statement for general s.
CM-5 Assemble `CMMainTheorem`.

Nobody has formalized CM-4 (the torsion half); TauCeti main (Lean 4.38-rc2) has only the
first half of it (σ acts on division values through a multiplication matrix).

## Progress (Dec 26 00:15 UTC, Lean 4.37 / Mathlib b19a33db / TauCeti 8da081f3)
- CM-1 done (CMIdealLattice.lean), CM-2a done (CMIdelicLattice.lean), CM-2b done (CMLatticeIdeal.lean):
  lattice of G = phi_J(v0)*iota(a_G), a_G = {e | G^-1 h(1⊗e) v0 ∈ Ẑ²}; lattice of h(s)G uses s^-1(1⊗e).
  All compiled on 4.37, #print axioms standard.
- PaperLib (formal-papers a83cc06f, Apache-2.0, same Lean/Mathlib/TauCeti pins): 33-module closure compiled
  locally on 4.37 with 0 errors; #print axioms standard for the 12 theorems CM-3/CM-4 would use.
- CM-3 route: PaperLib's public complexMultiplication_ringClassField_parametric hides e (∃ e);
  its private lemma uses e from TauCeti ringClassArtinEquiv. TauCeti has
  ringClassArtinEquiv_ringClassIdeleQuotient (ring-class Artin = idele-class Artin on C_K) and
  finiteIdeleArtinMap = (absolute Artin ∘ class of finite idele)^-1 (geometric). So CM-3 = bridge copy
  exposing ψ + idele→Pic bookkeeping + inverse/normalisation check.
- Next: add formal-papers as a lake dependency (after the current full build finishes), bridge file
  RequestProject/Bridge/PaperLibShimura.lean.

## Correction (Dec 26 00:25 UTC): PaperLib's j-part leaves the sign open
Reading the private lemma exists_shimuraReciprocity_embeddedRingClassField: with ψ = ringClassArtinEquiv,
Kronecker's congruence Φ_p(X,Y) ≡ (X^p−Y)(X−Y^p) is symmetric, so the proof only gets
act g y = g*y OR act g y = g⁻¹*y, and sign_rigidity_abelian picks one uniformly WITHOUT deciding which
(cases hpos / hneg). So PaperLib proves: ψ(g) j(q) = j(g^ε q) for a fixed unknown ε = ±1.
The correct sign (Frob_p j(a) = j(p⁻¹ a), geometric/arithmetic bookkeeping) needs the reduction of the
isogeny E_a → E_{p⁻¹a} to Frobenius (Deuring), which is the CM-4 machinery anyway.
Revised route: prove CM-4 (torsion with level) via reduction mod good primes (Silverman ATAEC II.8 /
Shimura 5.4 proof), which implies the j-part with the correct sign; use PaperLib pieces
(exists_finiteExtension_goodReduction_of_cm, exists_reduced_endomorphism_of_goodReduction,
exists_reduced_cm_curve, isUnramified_divisionField_of_goodReduction, reductionHom_mapAlong_eq,
modPGaloisRepEnd_frobenius_poly) and TauCeti Chebotarev / ringClassArtinEquiv_ringClassIdeleQuotient.
PaperLib's ±-statement stays useful as a consistency check (it determines ε once one prime is known).

## Progress (Dec 26 01:00 UTC) and the refined CM-4 route
Done (Lean 4.37, standard axioms): CM-1, CM-2a, CM-2b, CM-5a (Bridge/TauCetiLatticeClassification:
exists_scale_of_map_j_eq), CM-4a (Bridge/TauCetiCMLattice: isIntegral_j_latticePair), CM-4b
(exists_numberField_model_latticePair: lattice homothetic to one with g2, g3 in Q(j), Q(j) a number field).
Name clashes repo-FLT-port vs TauCeti resolved by renaming the repo copies (weierstrassCurveFLT, intCusp).

Remaining CM-4, with TauCeti/PaperLib reuse found:
 4c algebraic torsion: for the model W/F (F = Q(j)(E)), points weierstrassPoint(z), Nz ∈ Λ, have
    coordinates in F^sep ⊂ ℂ. Reuse: TauCeti Analysis/.../Torsion/Basic (complex torsion = (1/N)Λ/Λ),
    TauCeti GaloisCohomology/DivisionField (divisionField, xCoord_mem_divisionField,
    natCard_torsionBy_of_divisionField_le), an F-embedding F^sep → ℂ (IsAlgClosed.lift).
 4d good reduction away from finitely many primes and unramified division fields:
    TauCeti TateModule/TorsionCriterion (hasGoodReduction_iff_isUnramified_divisionField),
    PaperLib exists_finiteExtension_goodReduction_of_cm, VeluPointMap.isUnramified_divisionField_of_goodReduction,
    reductionHom_mapAlong_eq (reduction injective on prime-to-p torsion).
 4e the Frobenius congruence (the crux, nobody has it): at a degree-one prime 𝔓 | p of good reduction,
    the analytic isogeny E_𝔞 → E_{𝔭⁻¹𝔞} (TauCeti NumberField/.../Ideal/Isogeny: idealIsogeny, its kernel
    weierstrassPoint_mem_ker_idealIsogeny_iff) reduces to the p-power Frobenius (TauCeti
    Isogeny/Frobenius/Reduction: Frobenius acts as (x,y) ↦ (x^q, y^q)). Needs: algebraicity of the
    analytic isogeny (Vélu, PaperLib VeluPointMap / VeluReduction), and the degree/inseparability argument.
 4f Chebotarev: TauCeti Density/Chebotarev (infinite_frobeniusPrimeSet) to realise σ|_{F(E[N])} as Frob_𝔓,
    and TauCeti ringClassArtinEquiv_ringClassIdeleQuotient + finiteIdeleArtinMap for the idele bookkeeping.
 4g root-of-unity ambiguity (the c in the theorem) fixed by comparing on E[N] for N ≥ 3.

## CM-4d done; CM-4e route through TauCeti's CM/isogeny library (Dec 26 01:10 UTC)
- 4d done: Bridge/TauCetiGoodReduction.lean, finite_not_exists_hasGoodReduction (any elliptic curve
  over a number field F has, after a change of variables over F_u, good reduction at 𝒪[F_u] for all
  but finitely many u). Standard axioms.
- 4e (Deuring's argument), pieces TauCeti already has:
  * TauCeti.CMAction R W (faithful R →+* Isogeny.Hom W W), CMAction.map (base change),
    CMAction.surjective_of_isOrdinary (on an ordinary curve over a finite field an integrally
    closed CM ring is all of End): Isogeny/Hom/ComplexMultiplication.lean.
  * Frobenius as (x,y) ↦ (x^q,y^q): Isogeny/Frobenius/Reduction.lean; Frobenius char. poly on torsion:
    TateModule/Isogeny.lean (map_map_eq_of_isArithFrobeniusLift).
  * pullbackDifferential of CM endomorphisms (example ℤ[i]); Isogeny/InvariantDifferential.lean.
  Missing (to build): (i) algebraicity over F of the analytic CM endomorphisms of E_Λ (a CMAction of
  the order of Λ on the model over F(j, E)); (ii) reduction of a CMAction mod 𝔓 at good reduction;
  (iii) p split in O ⇒ reduction ordinary; (iv) Frob_𝔓 = reduction of [π] with π ∈ O (via (iii)
  and surjective_of_isOrdinary); (v) π ∈ 𝔓 ∩ O from the differential (Frobenius kills ω);
  (vi) reduction injective on prime-to-p torsion ⇒ σ_𝔓 acts on E[N] as [π].

## CM-4e(i) refined (Dec 26, ~02:30 UTC)
Done: (i-a) Bridge/TauCetiAnalyticCM.lean: analyticCMAction (multiplier ring acts on E_Λ over ℂ by
TauCeti endomorphisms; points P(z) ↦ P(αz)). Bridge/TauCetiDifferentialCoeff.lean: diffCoeffRingHom
End W →+* F, injective in char 0. Both standard axioms, Lean 4.37.
Next, descent ℂ → number field F ⊇ K(g₂,g₃), with Qbar := algebraicClosure F ℂ:
 (i-b1) rational interpolation: r ∈ L(X), r(a) ∈ K for infinitely many a ∈ K ⇒ r ∈ K(X)
        (2d+1 points; K-solution of the homogeneous system; N'D − ND' has 2d+1 roots).
 (i-b2) x∘[α] = xRatFunc (TauCeti XRatFunc, xCoord_pointMap_ofIsogeny_some) takes torsion x-values
        (algebraic by 4c) to torsion x-values ⇒ xRatFunc ∈ Qbar(X).
 (i-b3) y∘[α] = y·s(x), s² ∈ Qbar(x), Qbar alg. closed ⇒ s ∈ Qbar(x).
 (i-b4) descend ℂ → Qbar by BaseChange/Descent existsUnique_map_eq_of_fieldPullback_mem_range.
 (i-b5) Galois descent Qbar → F (Isogeny/Descent existsUnique_map_eq_iff_galoisFixed): σ-conjugate
        has diffCoeff σ(c); c = diffCoeff[α] is a root of α's min. poly, so c ∈ {α, ᾱ} ⊆ F; injectivity
        of diffCoeff ⇒ fixed.
- (Dec 26 ~03:50 UTC) (i-b1)–(i-b4) DONE: RationalInterpolation, TauCetiAnalyticCMAlgebraic
  (exists_xRatFunc_model), TauCetiIsogenyY (fieldPullback_genericY_eq), TauCetiAnalyticCMDescent
  (existsUnique_descent_scalarIsogeny: descent ℂ → A for A ∋ g₂,g₃ closed under integral elements).
  Changed (i-b5): skip Galois descent. As in Silverman ATAEC II.8 it suffices to have E and End(E)
  over SOME number field L ⊇ K(j): take L := ℚ(g₂, g₃, coefficients of N', D', c) (finitely many
  algebraic numbers), descend ℂ → L by the same range criterion (refactor the descent lemma to take
  the model N', D', c over B as hypotheses). For the whole order O = ℤ[α₀] descend α₀ only; the image
  of End_L in End_ℂ is a subring containing [α₀].

## CM work parked (Dec 26 ~04:05 UTC; user chose roadmap step 5 first)
M1 stays conditional on exactly one stated hypothesis, `CMMainTheorem`
(`stage_isCanonicalModel_of_cmMainTheorem`, standard axioms, Lean 4.37).
Proved for CM (all on Lean 4.37 / Mathlib b19a33d / TauCeti 8da081f, standard axioms):
- groups 1, 2 (CMIdealLattice, CMIdelicLattice, CMLatticeIdeal), 4a–4d, 5a (bridges);
- 4e(i): Bridge/TauCetiAnalyticCM (analyticCMAction over ℂ), TauCetiDifferentialCoeff
  (diffCoeffRingHom, injective in char 0), RationalInterpolation, TauCetiAnalyticCMAlgebraic
  (exists_xRatFunc_model), TauCetiIsogenyY (fieldPullback_genericY_eq), TauCetiAnalyticCMDescent
  (existsUnique_descent_of_model, existsUnique_descent_scalarIsogeny), TauCetiCMNumberField
  (exists_numberField_descent: [a] is defined over a number field B ⊇ F₀ containing g₂, g₃).
Exact next lemma when CM resumes: the whole order at once over one number field
(CMAction O W_B): descend a generator α₀ of O = ℤ[α₀] with exists_numberField_descent, show base change
End_B → End_ℂ is an injective ring hom whose image contains analyticEnd(α₀), hence analyticEnd(O).
Then (ii) reduction of the CMAction at good primes (4d), (iii) p split ⇒ ordinary, (iv) Frob = [π]
via TauCeti CMAction.surjective_of_isOrdinary, (v) π ∈ 𝔓 via the differential, (vi) torsion.

## CM resumed (Dec 26 ~18:30 UTC, after step 5)
- DONE 4e(i) whole order: Bridge/TauCetiCMOrderNumberField.lean (commit 990f974):
  finite_leftOrder (O = leftOrder Λ is a finite ℤ-module, via α ↦ αω₁ into Λ),
  exists_numberField_descent_finset, exists_numberField_cmAction: for algebraic g₂, g₃ and any number
  field F₀ ⊆ ℂ there is a number field B ⊇ F₀ ∋ g₂, g₃ and a CMAction of O on latticeCurveOver L B
  whose base change to ℂ is analyticEndRingHom. Standard axioms, Lean 4.37.
- Non-maximal orders (point raised Dec 26 18:28 UTC): TauCeti CMAction.surjective_of_isOrdinary needs an
  integrally closed CM ring, and the lattices latticePair P.J G have arbitrary multiplier rings.
  DECISION: route 1. Prove the Frobenius congruence for O_E-lattices first; for a general lattice 𝔞
  use the analytic isogeny λ : ℂ/𝔞 → ℂ/𝔞O_E (z ↦ z), of degree [𝔞O_E : 𝔞] (divides a power of the
  conductor), descended to B; for p prime to that degree λ and its dual λ̂ commute with Frob_𝔓 on
  prime-to-p torsion, so σ acts on E_𝔞[N] as on E_{𝔞O_E}[N] through λ (N prime to deg λ) and through
  λ̂ ∘ (·) for the rest. Not route 2 (commutant of O in End(Ẽ)), which needs Deuring's lifting for
  orders and p ∤ conductor bookkeeping inside End(Ẽ).
- (ii) design: reduction of the CM action mod 𝔓 with point compatibility. TauCeti has no reduction
  of isogenies. PaperLib VeluReduction.exists_reduced_endomorphism_of_goodReduction (local field K,
  good reduction, φ² − bφ + c = 0, c prime to p) gives φ_k over a finite extension of 𝓀[K] but its
  public statement hides point compatibility. Its proof builds φ_k = (reduced variable change) ∘
  (reduced Vélu isogeny) and has velu_pointMap_reduction (red(ψ_V Q) = ψ_Vres(red Q) for red Q ∉ Φ_res).
  Plan: add formal-papers (a83cc06f, Apache-2.0) as a lake dependency behind one bridge file
  Bridge/PaperLibVelu.lean; port the proof with the extra conclusion
  ∀ Q, red(φ Q) = φ_k(red Q) on points over finite extensions; #print axioms on everything used.
  Use it for a generator α₀ of O_E with N(α₀) prime to p (replace α₀ by α₀ + n), so the whole reduced
  O_E-action is a ring hom ℤ[α₀] → End(Ẽ_k), compatible with points.
- then (iii) p split in E ⇒ Ẽ ordinary (an O_E-action on a supersingular curve over 𝔽̄_p forces p
  non-split: End ⊗ ℚ is the quaternion algebra ramified at p, E embeds only if p is not split);
  (iv) surjective_of_isOrdinary ⇒ base-changed p-Frobenius π_p = reduced [π], π ∈ O_E, ππ̄ = p;
  (v) π ∈ 𝔭 := 𝔓 ∩ O_E: π_p kills the invariant differential (Isogeny/Frobenius/Differential), and
  diffCoeff commutes with reduction, diffCoeff[π] = π;
  (vi) σ_𝔓 acts on prime-to-p torsion as [π]: reduction injective on prime-to-p torsion
  (PaperLib reductionHom_mapAlong_eq / TauCeti), σ_𝔓 reduces to the p-power map (TauCeti
  Isogeny/Frobenius/Reduction), compatibility of (ii).
- (Dec 26 18:45 UTC) CORRECTION to (iv)-(vi): Frob_𝔓 as an endomorphism [π] only covers σ fixing B
  (σ|_B = 1). CMMainTheorem quantifies over all σ ∈ Aut(ℂ/E); agreement of ρ∘Art with x ↦ x⁻¹ on an
  open subgroup leaves a character of the finite group Gal(B/E)^ab with values in A_{E,f}^×/E^×,
  which can be a nontrivial torsion class, so it does not close the argument.
  NEW (iv)-(vi), Shimura 5.4 / Silverman ATAEC II.5 form, done once: σ = a Frobenius at a prime 𝔓 of B
  over a degree-one prime 𝔭 of E (p split, unramified, good reduction for E and σE, p prime to the
  degrees used). F : Ẽ → Ẽ^(p) the p-power Frobenius; Ẽ^(p) = reduction of σE.
   (a) Hom(E, σE) → Hom(Ẽ, Ẽ^(p)) is injective; Ẽ ordinary, O = O_E.
   (b) pick 0 ≠ μ ∈ Hom(σE, E) of degree prime to p; μ̃∘F ∈ End(Ẽ) = O_E (surjective_of_isOrdinary),
       so μ̃∘F = [α]~; comparing kernels on prime-to-p torsion (reduction injective there), [α]
       kills ker μ∘…, so [α] = μ∘λ for some λ ∈ Hom(E, σE) with λ̃ = F.
   (c) deg λ = p and λ kills the differential mod 𝔓, so λ corresponds to E_𝔞 → E_{𝔭⁻¹𝔞}; this gives
       σE_𝔞 ≅ E_{𝔭⁻¹𝔞} (the j part with its sign) and σ = λ on prime-to-p torsion in one step.
  The [π] case is the special case σE = E. Consequence for (ii): reduction with point compatibility is
  needed for prime-to-p isogenies between two curves (μ, and [α] for α prime to p), not only for
  endomorphisms; λ itself (degree p) is obtained from the factorisation, never reduced directly.
- (Dec 26 19:40 UTC) DONE (ii) local core: formal-papers added as lake dependency (a83cc06f);
  Bridge/PaperLibVeluIsogeny.lean (port of PaperLib VeluReduction, Apache-2.0, generalised to two
  curves): exists_reduced_isogeny — ψ : W → W' of degree N prime to p over a local field K, both
  minimal with good reduction; over an unramified tower K ⊆ L ⊆ L' there is ψ_res between the
  reductions with red(ψ Q) = ψ_res(red Q) for every point Q over L' killed by some n prime to p.
  Standard axioms (commit 666d48c). File needs respectTransparency true / useBackward false.
- Refined (iii) without quaternion algebras: diffCoeff : End(Ẽ) → k is a ring hom (Bridge
  diffCoeffRingHom, check char p), inseparable ⇔ diffCoeff = 0. If Ẽ supersingular, every
  endomorphism of p-power degree has trivial kernel on k̄-points, hence is inseparable. With
  p = 𝔭𝔭̄ split and (α) = 𝔭^h: ι~(α), ι~(ᾱ) inseparable, so α, ᾱ ∈ ker(diffCoeff ∘ ι~), a prime of
  O_E, which then contains 𝔭^h + 𝔭̄^h = (1). Contradiction ⇒ Ẽ ordinary.
- (ii-c) next: reduced CM action as a ring hom ι~ : O_E → End(Ẽ_k). O_E = ℤ[α₀] with N(α₀) prime to
  p; reduce ι(α₀) with exists_reduced_isogeny over K₁ = K(E[ℓ]) (unramified, ℓ ≠ p prime with
  ℓ² > deg); f(α₀) = 0 ⇒ f(ψ₀) kills E[ℓ](k̄) by point compatibility ⇒ f(ψ₀) = 0 (kernel size ≤ deg).
- (Dec 26 ~20:30 UTC) DONE (ii-c) exists_reduced_endomorphism_compat (Bridge/PaperLibVeluIsogeny.lean,
  commit c95987e): the reduced quadratic endomorphism satisfies the same relation and is compatible
  on prime-to-p torsion. DONE (iii) Bridge/TauCetiCMOrdinary.lean: isOrdinary_of_quadratic_endomorphism
  (any field of char p; ψ² − bψ + c = 0, b² − 4c < 0, X² − bX + c with distinct roots mod p ⇒ ordinary),
  by the separable shift ψ − s of degree divisible by p (as suggested on Dec 26 19:24 UTC). Standard axioms.
- (Dec 26 ~20:45 UTC) PLAN for (iv)-(vi) in the λ : E → σE form (all point-level, prime-to-p torsion):
  setting: B ⊂ ℂ number field, Galois over E, E = E_𝔞 and its normalized O_E-action over B, 𝔭 a
  degree-one prime of E (p split, unramified in B, good reduction of E and σE, p ∤ 6·disc), 𝔓 | 𝔭,
  N prime to p, M = completion of B(E[N]) at a prime over 𝔓 — unramified over K₀ = E_𝔭 ≅ ℚ_p;
  σ := TauCeti frobeniusAlgEquiv of M/K₀ (residue action x ↦ x^p), extended to Aut(ℂ/E).
  (a) red_{σE}(σ P) = F(red_E P), F the relative p-Frobenius Ẽ → Ẽ^(p) = (σE)~ (coordinates ^p;
      TauCeti NumberTheory/LocalField/ResidueCorrespondence frobeniusAlgEquiv,
      residueField_toAlgEquiv_frobeniusAlgEquiv; Isogeny/Frobenius/Torsion, RelativeFrobenius).
  (b) μ ∈ Hom(σE, E) of degree d prime to p (σE ≅ ℂ/𝔟; m ∈ 𝔞𝔟⁻¹ generating an ideal prime to p;
      needs descent of a two-curve isogeny ℂ → B, generalising TauCetiAnalyticCMDescent);
      μ̃ by exists_reduced_isogeny; μ̃∘F = ι~(α) (surjective_of_isOrdinary, O_E maximal).
  (c) ker μ̂ ⊆ ker[ᾱ] on torsion: for R ∈ σẼ[d], R = F(R₀), ᾱ̃ μ̃ F R₀ = ᾱ̃ α̃ R₀ = [N α] R₀ = [pd] R₀ = 0;
      lift by injectivity of reduction on prime-to-p torsion. Hence (char 0, analytically)
      [α] = μ ∘ λ for λ ∈ Hom(E, σE) (λ = mult. by α/m between ℂ/𝔞 and ℂ/𝔟), descended to B.
  (d) μ̃(red λP − F red P) = 0 ⇒ red λP = F red P for P of order prime to pd; a second μ' of degree
      d' coprime to d gives λ' = λ (agree on infinitely many points), so red λP = F red P on all
      prime-to-p torsion; with (a) and injectivity: σ P = λ P on prime-to-p torsion.
  (e) deg λ = N(α)/d = p; ker λ ⊂ E[p] reduces to 0 (λ̃ = F on points), so ker λ = E[𝔮] with
      𝔮 = 𝔓 ∩ O_E, i.e. σE ≅ E_{𝔭⁻¹𝔞} by z ↦ z and σ = (z ↦ z) on prime-to-p torsion.
  (f) Chebotarev (TauCeti Density/Chebotarev) to reach every σ|_{B(E[N])}; idele bookkeeping
      (TauCeti ringClassArtinEquiv_ringClassIdeleQuotient, finiteIdeleArtinMap); route 1 for
      non-maximal orders; constants c (roots of unity) fixed on E[N], N ≥ 3.
- (Dec 26 ~21:00 UTC) CORRECTION to (e): compatibility is only for prime-to-p torsion, so do not use
  red λP on ker λ ⊂ E[p]. Instead: ι~(α) = μ̃∘F is inseparable ⇒ diffCoeff(ι~ α) = 0 ⇒ α ∈ 𝔭 := 𝔓 ∩ O_E;
  N(α) = p·d, (α) = 𝔭·𝔡, 𝔭̄ ∤ (α); deg λ = p, ker λ = p-part of ker[α] = E[𝔭] ⇒ σE_𝔞 ≅ E_{𝔭⁻¹𝔞}.
  NEW LEMMA (v') needed explicitly: diffCoeff commutes with reduction, diffCoeff(ι~ α) =
  residue(diffCoeff ι(α)) = α mod 𝔓 (Vélu isogenies are normalised, the reduced variable change has
  u reduced). exists_reduced_endomorphism_compat only gives that diffCoeff ψ̃ is a root of
  X² − bX + c mod p; without (v') 𝔭 and 𝔭̄ (the sign) could be swapped.

## 2026-12-26 20:05 UTC: (v') done (diffCoeff commutes with reduction)
- DONE (standard axioms, Lean 4.37): `TauCetiBridge.sq_eq_one_of_veluIsogeny` (Vélu pullback constant c, c² = 1);
  `PaperLibVelu.exists_reduced_endomorphism_compat` now takes `h2k : (2 : 𝓀[K]) ≠ 0` and also gives
  `∃ u : 𝒪[L'], diffCoeff ψ' ^ 2 = u ^ 2 ∧ diffCoeff ψ_res ^ 2 = residue(u) ^ 2` (u = the integral variable change's u);
  `PaperLibVelu.exists_integral_root_residue`: roots a ∈ L', r ∈ 𝓀 of X² − bX + c with a² = u², r² = ū², 2b unit mod p ⇒ a integral and r = residue a.
- SIGN/TRACE CONDITION on α₀ (coordinator 19:56): the sign is fixed ONLY when both c = N(α₀) and b = Tr(α₀) are prime to p (p ≠ 2). Replace α₀ by α₀ + n to get this (b changes by 2n; for p ≥ 5 at most 3 residues of n excluded; p = 3 also works: need n with N(α₀+n) ≢ 0 and b+2n ≢ 0 mod 3, at most 2 bad n). Then diffCoeff(ι~(α₀)) = α₀ mod 𝔓, so the reduced action is right on all of O_E = ℤ[α₀] and 𝔭 := ker(diffCoeff ∘ ι~) = 𝔓 ∩ O_E (no swap with 𝔭̄).
- NEXT LEMMA: CM-level corollary: for the order action ι over the number field B and a prime 𝔓 of good reduction above split p, the reduced action ι~ : O →+* End(Ẽ) with diffCoeff(ι~ α) = α mod 𝔓 for all α ∈ O (combine exists_reduced_endomorphism_compat for α₀ + exists_integral_root_residue + diffCoeffRingHom on ℤ[α₀]). Needs the local–global step (completion of B at 𝔓 as a nonarchimedean local field, minimal model).

## 2026-12-26 20:07 UTC: PAUSED by the user
- Stopped after (v'), commit 5951829 on step0/lean-4.37-tauceti; full build of that head was started and stopped, not merged (main still 9ce9a41).
- Exact next lemma: number-field version of the reduced action at a good prime 𝔓 over split p: ι~ : O →+* End(Ẽ) with diffCoeff(ι~ α) = α mod 𝔓, via adicCompletion (TauCeti isNonarchimedeanLocalField_adicCompletion), a variable change to good reduction, exists_reduced_endomorphism_compat for α₀, exists_integral_root_residue.
- α₀ must have both N(α₀) and Tr(α₀) prime to p (replace α₀ by α₀ + n), else 𝔭 and 𝔭̄ can swap.

## 2026-12-30 02:10 UTC: resumed; reduced action at a good prime DONE
- main fast-forwarded to 69a845e after a green full build (38,149 jobs).
- New file RequestProject/Bridge/CMReducedActionLocal.lean (standard axioms): conjVC (conjugation by a variable change, a ring hom End W →+* End (C•W), keeps diffCoeff), diffCoeff_map, diffCoeff_quadratic, isElliptic_integralModel_of_hasGoodReduction,
  exists_reduced_endomorphism_diffCoeff (local field K, good reduction after C, 2,b,c units mod p) and
  exists_reduced_endomorphism_diffCoeff_numberField (F number field, place v, φ over F): ψ_res quadratic, and diffCoeff ψ_res = residue of the image of diffCoeff φ.
- NEXT: (b)-(d) the λ : E → σE step. First: two-curve analytic descent (Hom(E_𝔞, E_𝔟) over a common number field B, compatible with ℂ), then μ ∈ Hom(σE, E) of degree prime to p, μ̃∘F ∈ End(Ẽ) = image of O_E (surjective_of_isOrdinary), factor [α] = μ∘λ.

## 2026-12-30 03:00 UTC: two-curve descent and (a) DONE
- TauCetiAnalyticIsogenyDescent.lean: fieldPullback_genericY_eq₂, weierstrassP_mul_eq_div₂, exists_xRatFunc_model₂, pullbackConst_mem (c² = 1/lc(x∘φ) ∈ A), existsUnique_descent_scalarIsogeny₂ (ℂ/Λ → ℂ/Λ' descends to A ⊇ g₂,g₃ of both, A closed under integral elements). Standard axioms.
- CMFrobeniusReduction.lean: pointMap_relativeFrobeniusIsogeny (p-power on coordinates), reductionHom_mapAlong_eq_relativeFrobenius = CM-4e (a): if σ̄ = x ↦ x^p then red(σP) = F_rel(red P), (σW)~ = W̃^(p). Standard axioms.
- NEXT: (b) for a σ-conjugate: need "σ applied to a lattice curve over B is a lattice curve" i.e. σE_𝔞 ≅ ℂ/𝔟 for some lattice 𝔟 with CM by the same order (σ maps the CM curve to a CM curve, j(σE) algebraic, uniformization of an elliptic curve over ℂ: TauCeti's lattice classification? see TauCetiLatticeClassification.lean); then μ via existsUnique_descent_scalarIsogeny₂, μ̃ via exists_reduced_isogeny, μ̃∘F_rel ∈ image of O_E (surjective_of_isOrdinary).

## 2026-12-30 04:10 UTC: (b) existence DONE
- CMConjugateLattice.lean (standard axioms; uses PaperLib ComplexTorus.exists_mul_weierstrassPoint_eq = every algebraic endomorphism of E_Λ/ℂ lifts to a scalar):
  exists_multiplier, multiplier_quadratic, exists_ratio, exists_mul_subset (two CM lattices with the same CM field are commensurable),
  exists_map_eq (σE_Λ = E_M by uniformization), exists_mul_subset_of_map_eq: ∃ a ≠ 0, a Λ_M ⊆ Λ, i.e. a nonzero isogeny μ : σE → E.
- DESIGN CHOICE (mine): no class-group argument for "deg μ prime to p". σE runs over the finitely many conjugates of E over E (one μ_i each); the final Chebotarev step only needs a density-one set of p, so exclude the finitely many p | deg μ_i (like p | 6·disc, bad reduction).
- NEXT: (b) reduction side: descend μ to the number field (existsUnique_descent_scalarIsogeny₂), reduce with exists_reduced_isogeny (p ∤ deg μ), μ̃ ∘ F_rel ∈ End(Ẽ); Ẽ ordinary ⇒ End(Ẽ) ⊗ ℚ = E so μ̃ ∘ F_rel = ι~(α) for α ∈ O_E (needs surjectivity of O_E → End(Ẽ) for ordinary Ẽ, TauCeti CMAction.surjective_of_isOrdinary with integrally closed O_E).

## 2026-12-30 04:30 UTC: coordinator audit of (b)-(d) accepted
- Quantifier order: fix σ (via its restriction to a Galois field containing B(E[N]) and the fields of σE, μ), fix one nonzero μ : σE → E with d = deg μ, THEN choose p by Chebotarev excluding p | d. State (b)-(e) with hypothesis p ∤ d; the Chebotarev σ must agree with the fixed σ on the field of definition of σE and μ.
- (d) simplification: no second μ'. For P of order prime to p pick Q of order prime to p with P = [d]Q; δ(Q) = red λQ − F red Q is additive and lies in ker μ̃ ⊂ ker[d], so δ(P) = [d]δ(Q) = 0. Needs the N·d-torsion (or d·ord P) rational over the completed field.
- OBSTACLE found: each reduction lemma (exists_reduced_isogeny, exists_reduced_endomorphism_compat) produces its OWN unramified tower L ⊂ L' (division field, then an existential L' for the integral variable change). Combining μ̃, ι~(α₀) and F on one residue curve needs a common field. Options: (i) rational-kernel versions of the reduction lemmas over a given K (kernel and reduced kernel rational, variable change integral) proving everything over K itself; (ii) compare reductions on points only. (i) is cleaner; it is a refactor of the Vélu chain (~PaperLibVeluIsogeny stages 1-2).

## 2026-12-30 05:15 UTC: (b) residue side + simplified (c)-(d) plan (no algebraic λ needed)
- DONE (standard axioms): CMReductionTower.compat_baseChange; CMActionOfGenerator.exists_cmAction (power basis θ of 𝓞 E, ψ with θ's relation ⇒ CMAction (𝓞 E) W, ι θ = ψ), exists_cmAction_surjective (finite field, simple root mod p ⇒ ordinary, ι onto End).
- SIMPLIFICATION of (c)-(e): no algebraic λ. With β ∈ 𝓞 E defined by μ̃∘F_rel = ι~(β):
  red(μ(σP)) = μ̃(F red P) = ι~(β) red P = red([β]P) ⇒ μ(σP) = [β]P on prime-to-p torsion (injectivity of reduction).
  Analytically (E = ℂ/Λ via ξ, σE = ℂ/Λ' via ξ', μ = mult by a): for P = ξ(z) of order prime to p·d, write P = [d]Q (coordinator's trick), σQ ∈ μ⁻¹([β]Q) = ξ'(a⁻¹βz_Q + a⁻¹Λ), d a⁻¹Λ ⊆ Λ' ⇒ σP = ξ'(a⁻¹β z). So σ∘ξ = ξ'∘(a⁻¹β) on prime-to-p torsion; λ := mult by a⁻¹β (a⁻¹βΛ ⊆ Λ' from σ0 = 0). Then (e): deg λ = p, kernel = 𝔭-part.
- COMMON FIELD plan (points from the base K only, K ⊇ all needed torsion): (1) exists_reduced_endomorphism_compat for φ = ι(θ) on W over K (W minimal good; take C = 1 by choosing the model) → L ⊂ L'; (2) exists_reduced_isogeny for μ⁄L' : (W.map σ)⁄L' → W⁄L' → L2 ⊂ L2'; (3) (a) at level K: red_K(σP) = F(red_K P); (4) transport ψ', ψ_res, F to L2' with compat_baseChange / reductionHom_mapAlong_eq / pointMap_map (points from K); (5) surjectivity at 𝓀[L2']: μ̃∘F = ι~(β); (6) compat of ι(β) from the generator (subring argument on K-points); (7) injectivity of reduction on prime-to-p torsion at L2' (PaperLibVeluIsogeny.reductionHom_inj_on_torsion is private: make a public copy).
- 2026-12-30 (after restart): CMCommonField.lean has intEll/reduction instances for unramified base change, up/compat_up, up2/compat_up2/lift2/pointMap_lift2, frobRed + frobRed_compat (Frobenius as Hom of reductions). NEXT: glue theorem exists_mu_sigma_eq_local (towers K→L→L' from φ, L'→M→M' from μ⁄L'; S = lift4 of K-torsion; then injectivity).
- 2026-12-30 02:45 UTC DONE: SigmaLocal.exists_mu_sigma_eq_local (CMSigmaLocal.lean), standard axioms. Hyps: W minimal good over local K, σ : K ≃+* K valuation-preserving, σbar = Frob_p, φ quadratic (b,c), PowerBasis of 𝓞E with gen root, r split root mod p with 2r-b ≠ 0, c prime to p, 2 ≠ 0, μ : Isogeny (σW) W of degree prime to p. Concl: ∃ a e : ℤ, ∀ Q n, n prime to p, nQ = 0 → μ(σQ) = aQ + eφQ.
  NEXT: global/analytic step: from number field F ⊂ ℂ, E = ℂ/Λ with CM, σ ∈ Aut(ℂ) fixing E, prime 𝔓 of F (good, unramified, split p ∤ deg μ·c·2), Frobenius σ_𝔓 ... derive σ on prime-to-p torsion = ξ'∘(a⁻¹β)∘ξ⁻¹. Need: completion embedding of F-torsion points (all torsion rational over F after enlarging), local σ from decomposition group.
- 2026-12-30 02:40 UTC: exists_mu_sigma_eq_local strengthened per audit (needs hbk : b ≠ 0 mod p): conclusion now ∃ a e, a²+abe+ce² = p·deg μ ∧ (∀ a0 : 𝒪[K], a0 = diffCoeff φ → a + e·res(a0) = 0 in 𝓀[K]) ∧ ∀ prime-to-p torsion Q, μ(σQ) = aQ + eφQ. Helpers: CMKillsOmega.lean (Kills, frobRed degree p, diffCoeff of transported reductions), degree_lin. CMAnalyticSigma.sigma_eq_of_mu (478183e): lattice step σ = m⁻¹β on prime-to-p torsion, m⁻¹βΛ ⊆ Λ'.
  NOTE: one local field only sees finitely many torsion points; β per level lies in the finite set {N(β) = p·d}, so a single β serves all levels (pigeonhole over levels k!). NEXT: (e) lattice/ideal step: Λ'' := (m⁻¹β)⁻¹Λ' ⊇ Λ, index p, O_E-stable ⇒ Λ'' = 𝔮⁻¹Λ with 𝔮 ∈ {𝔭, 𝔭̄}; β ∈ 𝔭 and p ∤ d ⇒ 𝔮 = 𝔭.
- 2026-12-30 02:45 UTC DONE (e) lattice side: LatticePrime.lattice_eq_inv_prime (CMLatticePrime.lean, 0a3b63f): with θΛ ⊆ Λ, β = a+eθ, p | a+er, N(β) = pd (p∤d), r simple root, mΛ' ⊆ Λ, dΛ ⊆ mΛ', γΛ ⊆ Λ', γ injective on prime-to-p torsion (γ = m⁻¹β): γz ∈ Λ' ↔ pz ∈ Λ ∧ (θ−r)z ∈ Λ. No ideal theory (explicit inverses mod p).
  NEXT: global glue. Setup: number field F ⊂ ℂ (embedding), W/F with W⁄ℂ ≅ ℂ/Λ (g₂, g₃ up to c), φ ∈ End(W) with multiplier θ, all n-torsion F-rational; place v of F over p with good reduction, unramified; σ ∈ Aut(F) preserving v with σbar = Frob; μ : σW → W over F. Then completion K = F_v, apply exists_mu_sigma_eq_local, transport points F → K (injective), analytic dictionary for ℂ points; feed sigma_eq_of_mu needs ALL prime-to-p torsion ⇒ do level by level and pigeonhole β.
- 2026-12-30 02:50 UTC GLOBAL GLUE PLAN (TauCeti has all big pieces):
  * Decomposition group: TauCeti NumberTheory/NumberField/LocalGlobal/DecompositionGroup.lean `decompositionHom v w σ : F_w ≃ₐ[E_v] F_w` (decompositionHom_algebraMap, valued_decompositionHom), Frobenius.lean `decompositionHom_eq_frobeniusAlgEquiv` (IsArithFrobAt (𝓞E) σ w ⇒ local Frobenius; residue action x ↦ x^{#𝓀[E_v]}, = x^p for degree-one 𝔭).
  * Descent of analytic CM maps to a NUMBER FIELD F ⊂ ℂ: AnalyticCM.existsUnique_descent_of_model takes model polys N', D' over F and diffCoeff ∈ F (no integral-closure hypothesis); get them over Ā first (exists_xRatFunc_model), then F ⊇ their finitely many coefficients. Same for μ via TauCetiAnalyticIsogenyDescent (check for an _of_model version; else extract).
  * Good reduction at w: TauCeti TateModule/TorsionCriterion.lean (NOS finite level: potential good + E[N] unramified, N ≥ 3 prime to p ⇒ good) and MinimalModel/PotentialGoodReduction.lean hasPotentialGoodReduction_of_isInteger_j. CM j is an algebraic integer (check SingularModuli.lean).
  * Minimality: local theorem needs W⁄F_w minimal; either assume in global lemma and pick model per prime, or extend local theorem with a variable change C (conjVC as in CMReducedActionLocal).
  * Statement of the global lemma (CMSigmaGlobal): E ⊂ F number fields, F/E Galois, v | p degree one, w | v unramified, σ ∈ Gal(F/E) IsArithFrobAt at w; W/F (minimal good at w), φ ∈ End_F(W) quadratic (b,c) generating 𝓞E, μ : σW → W over F, deg prime to p; ⇒ ∃ a e, N = p deg μ ∧ (β ∈ 𝔭) ∧ ∀ Q ∈ W(F)[n], n prime to p: μ(σQ) = aQ + eφQ. Proof: K := F_w, σ_K := decompositionHom, transport points along F → F_w (injective), curves (W.map σ)⁄K = (W⁄K).map σ_K by decompositionHom_algebraMap.
  * Then analytic: F ⊂ ℂ, W = latticeCurveOver L F, torsion F-points P_z = (℘ z, ℘' z); σ̃ ∈ Aut(ℂ) extending σ (exists, ℂ alg. closed); feed sigma_eq_of_mu at level N (needs a level-N version: hs for nd-torsion gives conclusion for n-torsion) and lattice_eq_inv_prime.
  * Then levels and Chebotarev: per level N the constant c lies in a finite set (units of 𝓞E) and the sets decrease ⇒ one c for all levels.
- 2026-12-30 02:58 UTC DONE global: SigmaGlobal.exists_mu_sigma_eq_global (CMSigmaGlobal.lean, 3c39c7f), standard axioms. F/E number fields, w|v, F_w/E_v Galois unramified, #𝓀[E_v] = p, σ IsArithFrobAt (𝓞E) at w, W/F with W⁄F_w and (W⁄F_w).map σ_w minimal good (instances, still to discharge), φ quadratic, μ : σW → W over F with p ∤ deg μ, integer conditions (p ∤ c, p ≠ 2, p ∤ b, p | r²−br+c, p ∤ 2r−b). Conclusion: ∃ a e, N = p deg μ ∧ (residue cond. at F_w) ∧ ∀ Q ∈ W(F), n Q = 0 (p ∤ n) → μ(σQ) = aQ + eφQ. Helper CMDecompositionFrob.lean (σ_w, valuation, σbar = x^q). Level form of the analytic step: AnalyticSigma.sigma_eq_of_mu_level (a246e1a).
  NEXT: (1) analytic dictionary: F ⊂ ℂ number field containing g₂, g₃, torsion values; W = latticeCurveOver L F; torsion F-points P_z; σ̃ ∈ Aut(ℂ) extending σ (σ̃ ∘ j = j ∘ σ); μ, φ descended to F (existsUnique_descent_of_model). (2) minimality instances at w (σ-conjugate minimal: integralModel_map). 
- 2026-12-30 03:05 UTC DONE: number-field descent (CMNumberFieldDescent.lean: exists_finset_descent_scalarIsogeny(₂), needs g₂, g₃ algebraic: rescale lattices in assembly), F-points over complex torsion (CMTorsionPoints), σ on complex points sC : ℂ/Λ → ℂ/Λ' with mulMap_sC_eq (CMSigmaComplex), F-identity ⇒ complex identity (CMSigmaTransfer.complex_identity, d30dff4). 
  NEXT: CMFrobeniusLevel: one Frobenius, level N: combine exists_mu_sigma_eq_global (W = latticeCurveOver L F, μ := castHom₂ of descended μ, φ descended), complex_identity, mulMap_sC_eq, sigma_eq_of_mu_level, lattice_eq_inv_prime. Remaining hypotheses to supply in assembly: F ⊂ ℂ number field Galois with σ(F) = F, containing g₂,g₃ (rescaled), descent sets, torsion coords of level N·d, E ⊆ F; NumberField/Algebra E F instances on IntermediateFields; minimality instances at w.
- 2026-12-30 03:10 UTC DONE: FrobeniusLevel.frobenius_level (CMFrobeniusLevel.lean, 9e215ef), standard axioms: at one arithmetic Frobenius σ_F (restriction of σ ∈ Aut ℂ) at w | v (deg one, char p), level N (p ∤ N, d | N, d = deg μ): ∃ a e, N(β) = pd, p | a+er, σ(z mod Λ) = γz mod Λ' on level N, and γz ∈ Λ' ↔ pz ∈ Λ ∧ (θ−r)z ∈ Λ (γ = m⁻¹β).
  Hypotheses still to discharge in assembly (TODO lemmas):
  (H1) diffCoeff (scalarIsogeny a) = a (analytic, z ↦ az pulls back dz to a dz) — ties r (residue of diffCoeff φ at w) to θ mod 𝔓.
  (H2) dΛ ⊆ mΛ' with d = deg(scalarIsogeny m) (degree = index [Λ : mΛ']); hφq quadratic for descended φ (from map injective).
  (H3) minimality/good reduction of latticeCurveOver L F at w and its σ_w-conjugate (NOS + j integral, or choose model per prime; needs C-variable change version).
  (H4) hWσ from hcurve + hσ (coefficients).
  (H5) F: number field Galois/stable under σ, containing E, g₂, g₃ (rescaled lattice), descent sets, level-Nd torsion coordinates.
  Then: Chebotarev to realise any σ|_F as an arithmetic Frobenius, independence of c across levels, idele bookkeeping (s ↔ π_𝔭), non-maximal orders, assembly of CMMainTheorem.
- 2026-12-30 03:15 UTC coordinator points kept explicit: (1) p must avoid 6·disc, bad reduction, ramification, deg μ and primes where trace b or norm c of θ vanish mod p (b ≠ 0 also pins diffCoeff = θ vs θ̄); (2) final σ arbitrary ⇒ constant c for all levels via finiteness/pigeonhole over nested levels N | N'; (3) arithmetic vs geometric Frobenius must match CMMainTheorem (γ⁻¹Λ' = 𝔭⁻¹Λ for arithmetic Frobenius). Full build of 9e215ef+docs started 03:11 UTC; merge main after it passes and premises H1-H4 are in.
- 2026-12-30 03:23 UTC DONE: (H1) ScalarDiffCoeff.pullbackDifferential_scalarIsogeny / diffCoeff_scalarIsogeny (z ↦ az pulls ω' to aω; e3e2d95). (H2) FrobeniusPremises: degree_scalarIsogeny (= [Λ' : aΛ]), mul_degree_mem (dΛ' ⊆ aΛ), eq_zero_of_diffCoeff_eq_zero (char 0), quadratic_of_map, algebraMap_diffCoeff; frobenius_level' drops hφq, hdΛ and states the residue condition on tθ ∈ F with tθ = θ (ec923ed). Full build of de7e83a passed (38,193 jobs); main = de7e83a.
  Remaining hypotheses of frobenius_level': hWσ (from hcurve, hσ), 4 minimality/good-reduction instances at w for W and its σ_w-conjugate, IsGalois/IsUnramified of completions, hfr (Chebotarev), p conditions (hc, h2p, hb, hr, hd, hμdeg, hNp, hdN), tθ ∈ F with integral residue r, htor (torsion coordinates of level N·d in F), descents μd, φd (CMNumberFieldDescent).
  NEXT: (H4) hWσ from hcurve+hσ; then (H3) good reduction instances (choose F containing a field of good reduction; IsMinimal vs integral j); then levels/pigeonhole, Chebotarev, idele bookkeeping.
- 2026-12-30 03:28 UTC DONE (d2f7ade): FrobeniusPremises.latticeCurveOver_map_of_map (hWσ from hcurve+hσ), hasGoodReduction_map / isElliptic_integralModel_map (valuation-preserving automorphism keeps good reduction); frobenius_level' now drops hφq, hdΛ, hWσ and the two σ_w-conjugate instances. Full build of e3e2d95 passed (38,195 jobs), main = e3e2d95.
  Remaining hypotheses of frobenius_level': good reduction instances of W⁄K at w (TODO: from integral a₄,a₆ and unit Δ = g₂³−27g₃² at w), IsGalois/IsUnramified of completions, hfr, p conditions, tθ ∈ F with integral residue r, htor, descents μd, φd.
  Chebotarev available in TauCeti: NumberTheory/Chebotarev (hasNaturalDensity_frobeniusPrimeSet C = |C|/|G|, exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk, hasNaturalDensity_setOf_exists_inertiaDeg_eq, SplitsCompletely). Plan: density of {v : Frob class of σF, deg-one over ℚ, outside finite bad set} > 0 ⇒ nonempty.
- 2026-12-30 03:43 UTC DONE: FrobeniusExists.frobenius_exists (CMFrobeniusExists.lean), standard axioms. Hypotheses: F ⊆ ℂ number field Galois over ℚ containing g₂,g₃ of L,L'; σ ∈ Aut ℂ, σF ∈ Gal(F/E) its restriction, hcurve; quadratic data (E',pb,b,c, hdisc, hθgen, b ≠ 0), m,θ with hm,hθ,hθq; descents μd, φd; t0 ∈ E with t0 = θ; level N ≠ 0, deg μ | N, htor. Conclusion: ∃ prime p ∤ 2bc(b²−4c)·deg μ·N, ∃ r a e: p | r²−br+c, a²+abe+ce² = p·deg μ, p | a+er, σ = m⁻¹(a+eθ) on level N, and m⁻¹(a+eθ)z ∈ Λ' ↔ pz ∈ Λ ∧ (θ−r)z ∈ Λ.
  Helper file CMChebotarevFrob.lean: card_eq_and_isArithFrobAt, exists_isArithFrobAt (Chebotarev over ℚ), finite_setOf_absNorm_mem, exists_natCast_eq_of_pow_eq, valuation transfer, isUnramified_adicCompletion_of_rat.
  NEXT: levels/constant c (pigeonhole over nested N), then idele bookkeeping: relate m⁻¹(a+eθ) to s ∈ 𝔸_K^× with Art(s) = σ|K^ab and the ideal 𝔭 (γ⁻¹Λ' = 𝔭⁻¹Λ ⇔ 𝔭⁻¹ = (p, θ−r) ⊂ O_K, the prime of K below w), non-maximal orders, assembly.
- 2026-12-30 03:50 UTC DONE: LevelConstant.exists_forall_level (CMLevelConstant.lean, 3e65377): finite nonempty sets C N, C N' ⊆ C N for N | N' ⇒ one x in all.
## CM-4e plan (idele bookkeeping), written 2026-12-30 03:50 UTC
 Given σ (τ), s with finiteArtinMap s = τ|E^ab (geometric), G, level N:
 (i) ray class field K_N: TauCeti FiniteExistence.exists_comp_finiteIdeleArtinMap_eq_of_isOpen_ker (or ker_decompositionRestrict_comp_finiteIdeleArtinMap, TotallyPositiveNorm.lean) for H = E^× U_N (U_N = units ≡ 1 mod N), open, finite index.
 (ii) take M ⊆ ℂ Galois over ℚ containing E, K_N (image under j), g₂,g₃ (rescaled), descent sets, level N·d torsion coords; σF := τ|M ∈ Gal(M/E).
 (iii) frobenius_exists at M gives prime v of E (deg one, w|v, Frob_w = τ|M, p ∤ 2bc·disc·d·N) and the lattice/torsion relation with 𝔭 = (p, θ−r).
 (iv) local-global (FiniteLocal.finiteIdeleArtinMap_unitsOfAdicCompletion_eq_of_mk_eq_geometricArtinMap): Art_geom(π_v) = Frob_v⁻¹ on K_N, so s·π_v ∈ ker(Art|K_N) = E^× U_N: s = π_v⁻¹ k u.
 (v) CM-2b: lattice of h(s)G = φ(v₀) ι(𝔞'), 𝔞' from s⁻¹; compute 𝔞' = k⁻¹·𝔭⁻¹-twist of 𝔞_G (u acts trivially since u ∈ Ô^× preserves 𝔞 and is ≡ 1 mod N on torsion); match with Λ' = γ 𝔭⁻¹Λ ⇒ c = (γ k)^{±1}·(scaling of L' to latticePair); torsion reps r' of s G v.
 (vi) C N := {c | conditions at level N}; finite (c determined up to units of O, finite) ⇒ LevelConstant ⇒ CMMainTheorem for maximal orders; then non-maximal orders (route 1).
- 2026-12-30 03:55 UTC full build of 2d8c753+docs passed (38,227 jobs); main fast-forwarded to it. Branch head 3e65377 (+docs) adds CMLevelConstant.
  EXACT NEXT LEMMA (CM-4e (i)): in a new Bridge/CMRayClass.lean, define U_N ⊆ (FiniteAdeleRing (𝓞 E) E)ˣ (units ≡ 1 mod N at every v) and the quotient character θ_N : 𝔸_{E,f}^× → 𝔸^×/(E^× U_N); prove ker open (U_N open) and θ_N(E^×) = 1, then apply TauCeti FiniteExistence.exists_comp_finiteIdeleArtinMap_eq_of_isOpen_ker to get μ_N on G_E^ab with μ_N ∘ Art = θ_N.
- 2026-12-30 03:58 UTC REVISED (i): TauCeti already has ray class fields: ClassFields/RayClassField.lean `rayClassField 𝔪 : IntermediateField K Kˢ`, `rayClassArtinEquiv : RayClassGroup 𝔪 ≃* Gal(rayClassField 𝔪/K)`, norm group = ray subgroup U_𝔪 (`range_ideleClassNormMap_rayClassField`), Modulus API in NumberField/Global/RayClass/Modulus.lean (congruenceSubgroup, unitsCongruenceSubgroup), AdmissibleModulus/Reciprocity.lean `rayClassArtinMap`. So no new construction is needed.
  EXACT NEXT LEMMA: Bridge/CMRayClass.lean: for 𝔪 = N·O_E (finite modulus), relate `finiteArtinMap E s` restricted to rayClassField 𝔪 with `rayClassArtinEquiv` of the ray class of s (idele → ray class group), and at an unramified degree-one prime v ∤ N: restriction of finiteArtinMap(π_v) = Frob_v⁻¹ (geometric) via FiniteLocal.finiteIdeleArtinMap_unitsOfAdicCompletion_eq_of_mk_eq_geometricArtinMap. Then s·π_v ∈ E^× U_𝔪 when τ|rayClassField = Frob_w|... .
- 2026-12-30 03:48 UTC sign bookkeeping found: TauCeti `finiteIdeleArtinMap K a = (absoluteGlobalArtinMap K [ofFiniteIdele a])⁻¹` (geometric), and `rayClassArtinMap_rayClassQuotient : rayClassArtinMap 𝔪 h (rayClassQuotient 𝔪 c) = ideleClassArtinMap K L c` (arithmetic), splitting law `isArithFrobAt_rayClassArtinMap_idealClass` (class of prime 𝔭 ↦ arithmetic Frobenius above 𝔭), `ker_rayClassArtinMap`, `rayClassQuotient_primeIdeleClass` (uniformizer idele ↦ class of 𝔭).
  EXACT NEXT LEMMA (Bridge/CMRayClass.lean): restrict_finiteArtinMap: for L = rayClassField 𝔪 (𝔪 = N·∞-free), the image of finiteArtinMap E s in Gal(L/E) is (rayClassArtinMap 𝔪 h (rayClassQuotient 𝔪 [s]))⁻¹. Corollary: if τ|L = Frob above 𝔭 (degree one, 𝔭 ∤ N) and finiteArtinMap s = τ|E^ab, then rayClassQuotient [s] = (class of 𝔭)⁻¹ = rayClassQuotient [π_𝔭]⁻¹ (injectivity of rayClassArtinEquiv), i.e. s·π_𝔭 ∈ ker(rayClassQuotient) = E^×·U_𝔪 (idele-level). Then CM-4e (v).
- 2026-12-30 03:50 UTC DONE (3d608eb): RayClass.restrictNormalHom_eq_inv_ideleClassArtinMap (CMRayClass.lean): g representing finiteIdeleArtinMap K a restricts on finite abelian L/K to (ideleClassArtinMap K L [a])⁻¹.
  EXACT NEXT LEMMA: in CMRayClass.lean, for L = rayClassField 𝔪 (IsAbelianGalois, admissible by isAdmissibleModulus_rayClassField) and a prime 𝔭 ∤ 𝔪 with Q | 𝔭 in L at which ι⁻¹(restrict g) is IsArithFrobAt: rayClassQuotient 𝔪 [a] = (idealClass 𝔪 𝔭)⁻¹, via isArithFrobAt_rayClassArtinMap_idealClass, uniqueness of Frobenius for unramified Q (IsArithFrobAt.mul_inv_mem_inertia + trivial inertia) and injectivity of rayClassArtinMap for the ray class field (ker_rayClassArtinMap / rayClassArtinEquiv).
- 2026-12-30 03:56 UTC DONE: RayClass.rayClassQuotient_eq_inv_idealClass (CMRayClass.lean): for L/K abelian with injective rayClassArtinMap 𝔪 h (L = ray class field: rayClassArtinEquiv), g representing finiteIdeleArtinMap a, restriction of g Frobenius at unramified Q | I (I prime to 𝔪) ⇒ rayClassQuotient 𝔪 [a] = (idealClass 𝔪 I)⁻¹.
  EXACT NEXT LEMMA: idele-level form: from rayClassQuotient 𝔪 [s] = (idealClass 𝔪 𝔭)⁻¹ and rayClassQuotient_primeIdeleClass / rayClassQuotient_ofAdicCompletion_of_isUniformizer (π_𝔭 ↦ class of 𝔭), get [s·π_𝔭] ∈ ker rayClassQuotient = image of U_𝔪 (ker_rayClassQuotient), i.e. s·π_𝔭 = k·u, k ∈ E^×, u ∈ U_𝔪 (finite ideles, congruent 1 mod 𝔪). Then CM-4e (v) on lattices via CMLatticeIdeal.
- 2026-12-30 03:57 UTC DONE: RayClass.mul_ofAdicCompletion_mem_raySubgroup: rayClassQuotient c = (rayClassMk I)⁻¹, π uniformizer at v = I ⇒ c·[π_v] ∈ raySubgroup 𝔪 (then mem_raySubgroup_iff: = class of an idele in ideleCongruenceSubgroup 𝔪).
  EXACT NEXT LEMMA: connect idealClass 𝔪 (integral prime ideal) with rayClassMk 𝔪 (as idealsPrimeTo) (look for idealClass_apply in NumberField/Global/RayClass/Basic.lean), then the lattice step CM-4e (v): for x ∈ ideleCongruenceSubgroup 𝔪 (𝔪 = N), its finite part u ∈ Ô^× with u ≡ 1 mod N acts trivially on 𝔞_G and on (N⁻¹𝔞_G)/𝔞_G in CMLatticeIdeal's description; k ∈ E^× scales.
## CM-4e (v) detailed plan, 2026-12-30 04:00 UTC (next session starts here)
 Objects: CMLatticeIdeal.mem_latticePair_adelicAction_iff_ideal (lattice of h(s)G = φ(v₀)ι(𝔞'), 𝔞' = {e | G⁻¹h(s⁻¹(1⊗e))v₀ ∈ Ẑ²}), adelicOrbit on FiniteAdeles ⊗[ℚ] E; ray-class side on FiniteAdeleRing (𝓞E) E via TauCetiBridge.finiteAdeleTensorHom (need: bijective; search TauCeti RingTheory/DedekindDomain/FiniteAdeleRing/Extension for an equiv `finiteAdeleTensorEquiv`).
 Steps:
  (v1) finiteAdeleTensorHom bijective ⇒ units equiv; transport s, π_v, k (diagonal E^×), u.
  (v2) O := {e ∈ E | e·𝔞_G ⊆ 𝔞_G} (order of 𝔞_G). Maximal case O = 𝓞E first: for u ∈ Ô_E^× (finite idele units) 𝔞'(u) = 𝔞_G; for u ≡ 1 mod N, torsion reps: IsLatticeRep (h(u)G) v r ↔ IsLatticeRep G v r for v ∈ N⁻¹ℤ²... (u ≡ 1 mod N·(index)).
  (v3) k ∈ E^×: 𝔞'(k) = k⁻¹𝔞_G? (s⁻¹ convention) — lattice scales by embedding(k)^{∓1}, torsion rep r' = action(k^{∓1}) r; ℘ scales: ℘_{cΛ}(cz) = c⁻²℘_Λ(z).
  (v4) π_v uniformizer at v = (p, θ−r): 𝔞'(π_v⁻¹ or π_v) = 𝔭^{∓1}𝔞_G, matching frobenius_exists' "m⁻¹βz ∈ Λ' ↔ pz ∈ Λ ∧ (θ−r)z ∈ Λ" (Λ' = γ𝔭⁻¹Λ).
  (v5) For each level N define C N := {c ≠ 0 | g₂,g₃ relation ∧ ℘,℘' relation for reps of level N}; nonempty by (iii)+(iv)+(v2-4); finite (c^12 Δ relation and c determined up to units of O: c ∈ μ(O)·c₀); decreasing; LevelConstant.exists_forall_level ⇒ CMMainTheorem (maximal orders). Then non-maximal: reduce via isogeny 𝔞_G ⊂ O_E𝔞_G or redo with Ô^× of O.
- 2026-12-30 04:05 UTC (v1) detail: TauCeti NumberField/Global/Adeles/FiniteBaseChange.lean has finiteAdeleBaseChangeHom : 𝔸ᶠ_K ⊗[K] L →ₐ 𝔸ᶠ_L, bijective (finiteAdeleBaseChangeHom_bijective), but for 𝔸ᶠ_K = FiniteAdeleRing (𝓞 K) K. Our finiteAdeleTensorHom uses FiniteAdeleRing ℤ ℚ. No ℤ ↔ 𝓞ℚ comparison exists in TauCeti. EXACT NEXT LEMMA (v1a): finiteAdeleExtension ℤ ℚ (𝓞 ℚ) ℚ is bijective (HeightOneSpectrum ℤ ≃ HeightOneSpectrum (𝓞ℚ) via under, adicCompletionExtension an iso at each place since unramified of degree 1); then (v1b) finiteAdeleTensorHom E = finiteAdeleBaseChangeHom ∘ (Algebra.TensorProduct.congr (ext_ℤ→𝓞ℚ as ℚ-alg equiv) id) using finiteAdeleExtension_comp and tmul; hence bijective.
- 2026-12-30 04:10 UTC DONE (v1a, 8b6d6ac): RatAdeles.finiteAdeleExtension_int_ratInt_bijective (CMRatAdeles.lean), via local Algebra (𝓞ℚ) ℤ from Rat.ringOfIntegersEquiv and finiteAdeleExtension_comp/self.
  EXACT NEXT LEMMA (v1b): finiteAdeleTensorHom E = (finiteAdeleBaseChangeHom ℚ E as ring hom) ∘ (Algebra.TensorProduct.map (ext_ℤ→𝓞ℚ as ℚ-alg hom) id), checked on a ⊗ x by finiteAdeleExtension_comp ℤ ℚ (𝓞ℚ) ℚ (𝓞E) E and finiteAdeleBaseChangeHom_tmul; hence finiteAdeleTensorHom bijective (TensorProduct.congr of a bijection is bijective).
- 2026-12-30 04:03 UTC DONE (v1b): RatAdeles.finiteAdeleTensorHom_bijective (CMRatAdeles.lean): 𝔸_f ⊗[ℚ] E ≅ 𝔸_{E,f}.
  EXACT NEXT LEMMA (v2): lattice invariance under integral units: for u ∈ (FiniteAdeles ⊗ E)ˣ whose image in 𝔸_{E,f} lies in the integral units (Ô_E^×) and 𝔞_G an 𝓞_E-module (θ𝔞 ⊆ 𝔞), the set 𝔞'(u) of CMLatticeIdeal.mem_latticePair_adelicAction_iff_ideal equals 𝔞_G; needs: h(u) preserves G Ẑ² when G Ẑ² is h(Ô_E)-stable (Ẑ-lattice with 𝓞_E action), via adelicOrbit_mul.
- 2026-12-30 04:05 UTC DONE (v2 abstract): CMLatticeUnits.lean: PreservesLattice P G t, adelicOrbit_inv_mem_iff, latticePair_adelicAction_lattice_eq (h(u)^{±1} preserve GẐ² ⇒ lattice of h(u)G = lattice of G).
  EXACT NEXT LEMMA (v2 concrete): for 𝔞_G an 𝓞_E-module and u ∈ (FiniteAdeles ⊗ E)ˣ whose image under finiteAdeleTensorHom lies in the integral units of 𝔸_{E,f} (true for u from ideleCongruenceSubgroup), PreservesLattice P G u. Route: integral elements of 𝔸_{E,f} = image of Ẑ ⊗ 𝓞_E (TauCeti integral semilocal decomposition in FiniteBaseChange.lean surjectivity proof, or FiniteAdeleRing integralAdeles API); h(1⊗o) preserves GẐ² for o ∈ 𝓞_E (o acts on Λ_G ∩ ℚ² and GẐ² = Ẑ·(GẐ²∩ℚ²)); Ẑ-scalars preserve.
- 2026-12-30 04:06 UTC obstacle for (v2 concrete): TauCeti FiniteBaseChange.lean exposes no integral version (𝒪-adeles of E = image of Ẑ ⊗ 𝓞_E); only private exists_semilocalHom_sum_tmul_eq. Options: (a) prove integralAdeles(E) = finiteAdeleBaseChangeHom '' (integralAdeles(ℚ) ⊗ 𝓞_E-span) using integral semilocal decomposition 𝒪_v ⊗ 𝓞_E ≃ ∏_{w|v} 𝒪_w (search TauCeti LocalGlobal/Semilocal); (b) work placewise: PreservesLattice is integrality at each ℓ, and h(u)_ℓ ∈ (𝓞_E ⊗ ℤ_ℓ)^× preserves (GẐ²)_ℓ when 𝔞_G is 𝓞_E-stable. Prefer (a).
- Full build of 2f309f3 started 04:06 UTC (probe/build11.log); fast-forward main when it passes.
- 2026-12-30 04:17 UTC PAUSED by the user. Full build of 2f309f3 passed (38,393 jobs, 0 errors); main fast-forwarded to 2f309f3. Branch step0/lean-4.37-tauceti = 2f309f3 + docs, nothing uncommitted.
  EXACT NEXT LEMMA on resume: (v2 concrete) integralAdeles(E) ⊆ finiteAdeleTensorHom '' (ℤ-span of integral ⊗ 𝓞_E) (copy/adapt TauCeti's private exists_semilocalHom_sum_tmul_eq), then PreservesLattice P G u for u from ideleCongruenceSubgroup when 𝔞_G is 𝓞_E-stable.

## 2026-12-30: CM-4e (v2–v5) and Step E completed — `CMMainTheorem` and M1 UNCONDITIONAL
- DONE on Lean `v4.37.0` (`mathlib` `b19a33db`, `TauCeti` `8da081f3`, `PaperLib` `a83cc06f`), standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), `0` `sorry`:
  1. `Bridge/CMQuadraticPowerBasis.lean` (`exists_powerBasis_quadratic`): every imaginary quadratic number field `E` (`finrank ℚ E = 2` with non-real embedding `ι : E →+* ℂ`) admits a degree-2 `ℤ`-power basis `pb : PowerBasis ℤ (𝓞 E)` with `pb.gen ^ 2 - b * pb.gen + c = 0`, `b ≠ 0`, `b ^ 2 - 4 * c < 0`.
  2. `Bridge/CMFrobeniusPlace.lean` (`frobenius_exists_with_place`, `v_asIdeal_eq_span`, `unitsOfAdicCompletion_mul_mem_integralAdeles_iff`, `rayClass_idele_decomposition`): exposes the Chebotarev places `w | v | p`, identifies `v.asIdeal = (p, pb.gen - r)`, proves the valuation equivalence for `π_v * y ∈ integralAdeles (𝓞 E) E`, and decomposes `a_s * π_v = k * u_fin` with `x_u ∈ ideleCongruenceSubgroup (Modulus.spanNat E N₁)`.
  3. `Vasiu/CMPrincipalLattice.lean` (`adelicOrbit_principal_mem_integral_iff`, `cmMainTheorem_principal`, `cmMainTheorem_scaledPrincipal`): proves the semilocal integral dictionary between `G₀⁻¹ (adelicOrbit P v₀ t) ∈ Ẑ²` and `finiteAdeleTensorHom P.E t ∈ integralAdeles (𝓞 P.E) P.E` using `adicCompletionIntegersSemilocalEquiv`, matches the Frobenius lattice and level-`N₁` torsion representatives, and applies `LevelConstant.exists_forall_level` to prove `CMMainTheorem` for `G₀` and every positive integer multiple `G₁ = f • G₀`.
  4. `Vasiu/CMMainTheorem.lean` (`cmMainTheorem`): reduces an arbitrary `G ∈ GL₂(𝔸_f)` (arbitrary multiplier order) to `G₁ = f • G₀ = G * M` (`M ∈ GL₂(𝔸_f) ∩ M₂(Ẑ)`), compares the quotient isogenies `(π.map σ) ∘ ι₀` and `π'` via `existsUnique_variableChangeIsogeny_comp_eq_of_ker_eq` and `pullbackDifferential_variableChangeIsogeny_comp_eq_smul` (`C.u = 1 ⇒ C = 1`), and establishes `CMMainTheorem` unconditionally.
  5. `Vasiu/ModularCanonicalModelComplete.lean` (`stage_isCanonicalModel`): discharges the single remaining hypothesis of `stage_isCanonicalModel_of_cmMainTheorem`, completing Milestone M1 alongside `modular_targetMSpine_independentGeneric`.
