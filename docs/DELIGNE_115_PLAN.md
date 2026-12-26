# Step 6, part 1: Deligne 1.15 and Va3 3.2.14 — lemma list (2026-12-26 06:05 UTC)

Sources. Va3 3.2.14 (arXiv math/0307098, read: va3.raw l.2003-2010): for f: Sh(G,X) ↪ Sh(G₁,X₁),
G, G₁ unramified at p, hyperspecial H ⊂ H₁, the morphism
  Sh_{H^p×H}(G,X) → Sh_{H₁^p×H₁}(G₁,X₁) ×_{E(G₁,X₁)} E(G,X)
is a closed embedding for suitable H₁^p; "entirely similar to [De1, 1.15], the Z_(p)-version,
starting from 3.3.1".
Deligne, Travaux de Shimura (Bourbaki 389, 1971) 1.15: the numdam PDF host is refused from this
machine; only a tool summary of the text was read (statement + proof outline), NOT the text itself:
  (1) for small levels the map is finite étale onto its image, so finite unramified; it suffices to
      prove injectivity for K₂ small;
  (2) the graph of the induced equivalence relation is a closed subscheme, decreasing in K₂; it
      stabilizes (Noetherian), so injectivity reduces to a group-theoretic assertion;
  (3) that assertion uses Lemma 1.15.2 (Chevalley: arithmetic subgroups of the centre's torus are
      congruence subgroups) and a left-translation argument.

## Lemma list (repo framework: AdelicDoubleQuotient, AlgebraicComplexUniformization,
## ModelGeometryBoundary.finiteMapFunctoriality)

| # | Lemma | Status / where |
|---|-------|----------------|
| L1 | For K₁ ⊂ G₁(A_f^p) compact open there is K₂ ⊂ G₂(A_f^p) with K₂ ∩ G₁ = K₁ (f closed immersion of groups) | PROVED: Va3/AwayPointsCompactOpenBasis.exists_level_comap_eq_of_isClosedImmersion (a5f378a) |
| L2 | Sh_{K₁}(G₁) → Sh_{K₂}(G₂)_{E₁} finite (pro-finiteness, Va3 §2.4) | repo boundary `finiteMapFunctoriality` (external, [De2 5.4]); not provable without Shimura varieties as schemes |
| L3 | the map is unramified for K small (neat levels; X₁ → X₂ immersion of hermitian domains) | NOT formalized anywhere (needs complex-analytic Shimura varieties); would be a stated input |
| L4 | finite + unramified + universally injective ⇒ closed immersion | Mathlib has all parts: FormallyUnramified.isOpenImmersion_diagonal, UniversallyInjective.iff_diagonal, IsClosedImmersion ↔ IsFinite ∧ Mono (Morphisms/Finite.lean:127). TO WRITE (short) |
| L5 | decreasing (in K₂) closed subsets of a Noetherian space stabilize | Mathlib NoetherianSpace (WellFounded closeds). TO WRITE (short) |
| L6a | infinite level: G₂(ℚ) ∩ G₁(A_f) = G₁(ℚ) for a closed immersion G₁ ⊂ G₂ (ℚ → A_f injective) | TO WRITE (repo AffineGroupHopf points; elementary) |
| L6b | Z_(p) version: G(Z_(p)) = G(ℚ) ∩ H, with H hyperspecial; 3.3.1 complex points = G(Z_(p))\(X × G(A_f^p))/Z(G)^p ([Mi3 4.11]) | 3.3.1 itself is NOT formalized (needs canonical models over ℂ); repo uniformization is at level H×H^p via AdelicDoubleQuotient |
| L6c | Lemma 1.15.2 (Chevalley: finite-index subgroups of arithmetic subgroups of a ℚ-torus are congruence) | NOT formalized; TauCeti has only descent steps toward Chevalley's theorem on n-th powers (FieldTheory/PowerDescent, Cyclotomic/PowerDescent), not the theorem. Must prove ourselves or state as input |
| L6d | finite-level injectivity for K₂ small (combine L5, L6a-c with the uniformization bijection and density of ℂ-points) | TO WRITE once L6c is available |
| L7 | descend the closed immersion from ℂ (or Ē) to E(G,X): fpqc descent of closed immersions | Stacks: StacksFrontier/AlgebraicGeometry/Descent/ClosedImmersionFpqcDescent.lean (to check generality, import via the Stacks bridge) |
| L8 | from the generic closed embedding to the repo's integral stabiliser condition `hgood` (IsGood): two automorphisms of U agreeing on the dense generic fibre agree (U reduced, separated) | TO WRITE; repo has genericDense machinery |
| L9 | 3.2.15: integral model = normalization of the Zariski closure; with G^der = G₁^der, E = E₁ [De1 3.8] | OPEN-2; E equality needs reflex fields of data (TauCeti ReflexField: E(G',X') ⊆ E(G,X) for a morphism, Basic.lean) — the equality for equal derived groups is NOT there |

## What is missing from every project checked (repo, Mathlib b19a33d, Stacks, TauCeti 8da081f, formal-papers)
- Shimura varieties as schemes over ℂ / E(G,X) (only the modular case exists, in the repo).
- GAGA / complex-analytic comparison (L3).
- Chevalley's congruence theorem for tori (L6c).
- Milne 4.11 / Va3 3.3.1 (L6b).
So 3.2.14 can be proved in Lean only relative to explicit inputs for L2, L3, L6b, L6c. Plan: write L4, L5,
L6a, L8 now (pure algebraic geometry / group theory), then a conditional 3.2.14 whose hypotheses are
exactly L2, L3, L6b, L6c, each stated as in the source.

## Progress 06:10 UTC (commit 17a78d9, standard axioms, pushed)
- L4 PROVED: Foundations/ClosedImmersionFiniteUnramifiedInjective
  (isClosedImmersion_of_isFinite_of_formallyUnramified_of_universallyInjective).
- L5 PROVED: Foundations/NoetherianClosedStabilization (exists_eq_iInf_of_monotone_closeds).
- L6a PROVED: Va3/RationalPointsOfClosedSubgroup (Hom.IsClosedImmersion.exists_pointsMap_eq_of_mapAlg):
  an A-point of H whose image in H(B) (A ↪ B) comes from G(B) comes from G(A); A=ℚ, B=𝔸_f gives
  G(ℚ) = H(ℚ) ∩ G(𝔸_f).
- L8 AVAILABLE in Mathlib: ext_of_isDominant_of_isSeparated (already used by the repo in
  GenericDominanceUniqueness, ExtensiblePairUniqueness).

## Caution on OPEN-1 (found while checking L8)
The repo's `hgood` (IsGood: a k ∈ K₂ moving one point of U into U acts on all of U as some ϕ(γ),
γ ∈ K₁) is NOT literally 3.2.14. 3.2.14 at finite level plus "orbits = fibres" gives only a γ that
depends on the point. Passing to all of U also needs: for neat K₂, an element of K₂ fixing a point
of Sh(G₂)(ℂ) at infinite level acts trivially (it lies in the closure of Z(ℚ)∩K₂). That fact uses
the complex uniformization, proper discontinuity of arithmetic groups on X and neatness; none of it
is formalized. Better plan: replace `hgood` by the paper-faithful input "U/K₁ → M₂/K₂ is an open
and closed immersion onto the image of U" (3.2.14 + 3.2.15 at finite level), since
`isQuotient_iU_p` already turns such data into the finite quotient. To do.

## Va3 3.3.2 (G(A_f^p) permutes the components of Sh_H(G,X)_ℂ transitively)
Paper (va3.raw l.2069-2073): from 3.3.1 and [De1, 2.5] if G^der simply connected, by passage to the
limit; in general via the [MS, 3.4] trick ([Mi4, 4.19]).
[De1, 2.5] (tool summary only, not the text): π₀ bijection; proof uses Deligne 2.2 for the quotient
torus T, STRONG APPROXIMATION for G^der simply connected, and the HASSE PRINCIPLE for G^der.
Checked: no general strong approximation in Mathlib, Stacks, TauCeti (only function-field /
additive versions: TauCeti FieldTheory/FunctionField/Consequences/StrongApproximation), formal-papers;
the repo has the GL2/SL2 case only (Vasiu/StandardModularFullLevelReduction,
StandardModularRationalHodgeStabilizer). No Hasse principle for simply connected groups anywhere.
So 3.3.2 in general can only be a stated input (with its source: [De1 2.5], [MS 3.4], [Mi4 4.19]);
the GL2 case is provable from what the repo has.

## Decision taken (reversible, reported): state L2, L3, L6b, L6c and 3.3.2 as explicit inputs, each
## worded as in its source, like CMMainTheorem for M1; prove everything else.

## Which steps rest only on the OUTLINE of Deligne 1.15 (not on his text; text not opened)
- L3 (unramified for small levels) and the reduction "finite + unramified ⇒ enough to prove
  injectivity" — outline step (1).
- L5's use (graph of the equivalence relation closed and decreasing; stabilization) — outline step (2).
- L6c (Lemma 1.15.2 = Chevalley's congruence theorem) and the left-translation argument — outline
  step (3); the exact statement of 1.15.2 is NOT known to me from the text.
- L1, L4, L6a, L8 are standard and do not depend on Deligne's wording.
If the user supplies the paper, recheck these four items against it.

## Conditional 3.2.14 (DONE, 1ab96e0, standard axioms)
Va3/Remark3214.lean `remark3214_of_deligneSteps`: Remark3214Statement B follows from, for each injective
finite map and compact open levels, a smaller target level at which the comparison morphism is
(a) finite [Va3 §2.4 pro-finiteness; L2], (b) unramified [De1 1.15 outline step (1); L3],
(c) injective on K-points for every field K [De1 1.15 outline steps (2)-(3); L5+L6]. Proof: (c) ⇒
universally injective (Mathlib tfae_universallyInjective, Stacks 01S4), then L4.
Still open: derive (c) from the double-coset injectivity (needs the uniformization to be
compatible with the boundary morphism, L6b, L6c, proper discontinuity), and (a),(b).

## Chevalley's congruence theorem for tori ([De1 1.15.2] per the outline) — lemma list
Classical target (Chevalley 1951): K number field, E ⊆ O_{K,S}^× (finitely generated), n ≥ 1 ⇒ there
is a nonzero ideal 𝔪 of O_K such that every e ∈ E with e ≡ 1 mod 𝔪 lies in E^n. Torus version: for a
ℚ-torus T, every finite-index subgroup of an arithmetic subgroup of T(ℚ) is a congruence subgroup.
| # | Lemma | Status |
|---|-------|--------|
| C1 | O_{K,S}^× finitely generated; E^n has finite index; E saturated in K^× (z^n ∈ E ⇒ z ∈ E) for E = O_{K,S}^× | Mathlib Dirichlet unit theorem (NumberField.Units); TauCeti SUnit (NumberField/Units/SUnit) — in pin |
| C2 | Hensel: v ∤ n, x a v-unit, x ≡ 1 mod v ⇒ x ∈ (K_v^×)^n | TauCeti pin: HeightOneSpectrum.exists_pow_eq_adicCompletion_iff (Frobenius/Kummer/LocalUnit) |
| C3 | Chebotarev density | TauCeti pin: NumberTheory/Chebotarev (density, ψ-asymptotic), no sorry |
| C4 | n = p prime: x ∉ K^{×p} ⇒ x ∉ (K_w^×)^p for some w outside any finite T | TauCeti NEWER (42c232351) Chebotarev/Density/LocalPowers.lean, NOT in pin 8da081f; its imports exist in the pin, but 2 lemmas it uses (exists_notMem_prime_absNorm_mem_frobeniusPrimeSet, forall_pow_ne_algebraMap_adicCompletion_of_apply_ne) are not in the pin → port 3 files or bump TauCeti |
| C5 | n = p^e: descent along K(μ_{p^E}) (Grunwald–Wang care; 16 = (1+i)^8) | TauCeti pin: FieldTheory/PowerDescent, Cyclotomic/PowerDescent (descent steps of Chevalley's proof) |
| C6 | Kummer: in L ⊇ μ_n, y ∉ L^{×n} ⇒ local non-n-th power at infinitely many places (cyclic Kummer + Chebotarev) | to write from Mathlib KummerExtension + C3 (C4 is the n = p case) |
| C7 | assemble Chevalley for E (finite set of classes in E/E^n, one place each; 𝔪 = product) | to write |
| C8 | torus version from C7 (T ↪ Res_{L/ℚ} G_m^d split over L; arithmetic subgroups commensurable) | to write; needs a ℚ-torus API — TauCeti TorusCommHopfAlgCat exists, splitting over a number field to check |
Estimate: C4 port + C6 + C7 ≈ 600–1200 lines; C8 depends on the torus API (unknown). Exact form of
1.15.2 unknown (outline only), so C7 is the safe target. Decision: do C7 after the GL2 check; C8 later.

## Answers (06:25 UTC)
1. Yes: in `remark3214_of_deligneSteps` (commit 1ab96e0, file RequestProject/Va3/Remark3214.lean)
   injectivity on K-points is a bare hypothesis, alongside finiteness and unramifiedness. So 3.2.14 is
   NOT yet "proved relative to stated inputs": L6d stays OPEN — injectivity for small K₂, to be
   derived from 3.3.1 (L6b, input) + Chevalley (L6c, being proved) + L5 + L6a (+ proper
   discontinuity of arithmetic groups on X, which Deligne's outline also needs and nobody has).
   The theorem only shows that finite + unramified + injective is enough (L4 + Stacks 01S4).
2. GL2 check: only a minimal non-vacuity check is done — `isGood_id` (commit 1b8af77,
   RequestProject/Conditional/Va3InducedLevel.lean): for the identity map every level is good, so the
   new IsGood is satisfiable. A real GL2 instance (the modular boundary satisfying the hypotheses of
   remark3214_of_deligneSteps / Remark3214Statement for some injective map, e.g. a CM torus T ↪ GL2)
   is still TO DO; back on the checklist.

## Chevalley for units: PROVED (e0d1687, RequestProject/Bridge/TauCetiChevalley.lean, standard axioms;
## Tau Ceti 8da081f Chebotarev etc. compiled here, axiom check covers them)
- exists_not_pow_adicCompletion (Kummer + Chebotarev, C3/C4/C6 for L ⊇ μ_N).
- chevalley_of_descentField (C1/C2/C7 from a "descent field" L ⊇ K, μ_N ⊂ L, n | N).
- descentFieldCyclotomic (p odd, L = K(μ_{p^e})), descentFieldTwo (p = 2: K(i), then
  K(i)(μ_{2^(k+e)}), k = torsionOrder K(i); handles Grunwald–Wang).
- chevalley: ∀ number field K, n ≠ 0, ∃ 𝔪 ≠ ⊥ in 𝓞 K, ∀ u ∈ (𝓞 K)ˣ, u ≡ 1 mod 𝔪 ⇒ u = y^n, y ∈ (𝓞 K)ˣ.
Next: C8 torus version (and S-units if needed). Then L6d.

## L6d progress (bab33b2, Va3/DoubleCosetInjectivity.lean, standard axioms)
`exists_relating_of_forall` (centre-free group-theoretic step): A group, Q ≤ A acting on X, A₁ ≤ A,
directed family 𝒦 of subgroups with ⨅ 𝒦 = K₁ ≤ A₁; if (x,g),(y,h) (g,h ∈ A₁) are K₂-equivalent for
all K₂ ∈ 𝒦 and one relating set {q ∈ Q : q•x = y, h ∈ q g K₂⁰} is finite, then they are
K₁-equivalent by some q ∈ Q ∩ A₁ (= G₁(ℚ) or G₁(ℤ_(p)) by L6a).
Centre: the relating set contains q₀·(Z(ℤ_(p)) ∩ K₂), so finiteness needs Z(ℤ_(p)) ∩ K₂ finite. For
centre G_m (GL2, GSp: Hodge type with SV5) Z(ℤ_(p)) ∩ K ⊆ {±1}, so the centre-free form suffices
there and Chevalley is not needed. For centres with infinite arithmetic subgroups (some abelian-type
data) the closure Z(G)^p of 3.3.1 and Chevalley's theorem for the centre torus are needed: OPEN.
Remaining for L6d: (1) the finiteness input (proper discontinuity of G(ℤ_(p)) ∩ gKg⁻¹ on X), stated
as an input; (2) a directed family 𝒦 of K₂ with ⨅ = K₁ (from L1: K₂ = K₁·V, V small open normal);
(3) passing from "for all K₂ ∈ 𝒦" to "for one K₂" uniformly in the pair, which in Deligne's outline
is the Noetherian stabilisation of the graphs (L5) on the scheme; this needs the boundary's
uniformization (CanonicalModelAlgebraicUniformization) to be compatible with
finiteMapFunctoriality, which the boundary does NOT state. That compatibility must be added as an
input (it is part of Deligne's functoriality [De2 5.4] on ℂ-points).
- cdb84de Va3/LevelPullbackFamily.lean: exists_comap_eq_not_mem, PullbackLevels, pullbackLevels_directed,
  iInf_pullbackLevels (levels K₂ ≤ K₀ with ϕ⁻¹K₂ = K₁ are directed with ⨅ = ϕ(K₁)). With
  exists_relating_of_forall this gives, for SV5-type centres and given the finiteness input:
  pairs equivalent at all small pullback levels are K₁-equivalent by an element of G₁(ℚ).
  Still open in L6d: the uniform choice of one K₂ (stabilisation on the scheme + compatibility of the
  boundary's uniformization with finiteMapFunctoriality — to be stated as an input), and the
  bookkeeping to the repo's AdelicDoubleQuotient types.
- 3.3.2 STATED (Va3/Lemma332.lean, Lemma332Statement C b): for a full model C and a geometric point
  b : Spec Ω → Spec Frac(O) (Ω algebraically closed, the role of ℂ), Γ acts transitively on the
  connected components of C.generic ×_{Frac O} Spec Ω. Input (De1 2.5: strong approximation + Hasse
  principle; MS 3.4 trick). GL2 case not yet proved (would need π₀ of the modular tower over Ω).
- 7ab0915 Va3/KernelPairStabilization.lean + Bridge/StacksReducedLift.lean (Stacks 0356):
  exists_level_identified_forall — Noetherian stabilisation (outline step (2)).
- next commit Va3/Remark3214Assembly.lean: exists_isClosedImmersion_of_tower — for an abstract tower
  f_i : X → Y_i (separated, finite, unramified, compatible, X×_S X Noetherian) with infinite-level
  injectivity on field points, some f_{i₀} is a closed immersion. This is De1 1.15 modulo:
  (a) finiteness/unramifiedness of the comparison maps (inputs L2, L3);
  (b) infinite-level injectivity on Ω-points for ALL fields Ω. For Ω = ℂ it follows from 3.3.1
      (input L6b) + DoubleCoset.exists_relating_of_forall + PullbackLevels + L6a + the finiteness
      (proper discontinuity) input; for other Ω an extra "ℂ-points suffice" step (L4') is needed —
      or state (b) for all Ω as the input.
  (c) the boundary (ModelGeometryBoundary) lacks the level-change maps between generic Shimura
      varieties and the compatibility of the uniformization with finiteMapFunctoriality, so the
      tower theorem cannot yet be instantiated at the boundary. Boundary extension = open item.

## 2026-12-26 ~07:05 UTC: L4' (C-points to all fields) PROVED
- Va3/ComplexPointsSuffice.lean: `universallyInjective_of_injective_points` (k field, sigma : k -> Omega alg. closed,
  f separated, X loc. finite type over k; injective on Omega-points over sigma => UniversallyInjective). Proof: closed point
  off the diagonal in Jacobson X x_Y X, residue field finite over k, embeds in Omega.
- `exists_isClosedImmersion_of_tower_of_points`: tower theorem with hypothesis (b) only on Omega-points over sigma
  (Omega = C, sigma = E(G,X) -> C). Covers hypothesis (b) of exists_isClosedImmersion_of_tower. Axioms standard.
- Next: boundary extension (level-change maps, uniformization compatibility), as inputs per [De2 5.4].

## 2026-12-26 ~08:00 UTC: 3.2.14 for the tower boundary PROVED from listed inputs (commit 82ae0f2)
- Va3/ShimuraTowerBoundary.lean: `ShimuraTowerBoundary S extends ModelGeometryBoundary S` (old structure unchanged).
  New INPUT fields ([De2 5.4], [De2 2.1-2.5]): hodgeDomain, hodgeDomainMap (+equivariance), levelChange (+over base),
  basePoint (+compat along E2 <= E1), uniformization (adelic double quotient = C-points over basePoint),
  uniformization_levelChange, uniformization_finiteMap. Also `adelicDoubleQuotientMapOfHom` (defined, proved well-defined).
- Va3/AdelicDoubleQuotientInjectivity.lean: `adelicDoubleQuotientMapOfHom_eq_of_forall` (L6d, centre-free): proved.
- Va3/Remark3214Levels.lean: `exists_levelFamily` (compact open K <= K0 with phi^-1 K = H1; directed; intersection = phi(H1)): proved,
  from van Dantzig + inducing, nothing assumed.
- Va3/Remark3214Tower.lean `exists_closedImmersion_remark3214Hom`, Va3/Remark3214Boundary.lean `remark3214_of_inputs`:
  3.2.14 (paper form: closed immersion after base change, K <= H2 compact open containing image of H1) from inputs
  (A) finite+unramified below K0 [Va3 2.4], (B) comparison maps compatible with level change below K0 [De2 5.4],
  (C) Sh_{H1} finite type, Sh_K separated, (D) X1 -> X2 injective, (E) proper discontinuity at K0 (centre-free).
  Axioms standard. L6d is now written; 3.2.14 is "proved relative to the stated inputs".
- Still open: connect to IsGood (6.2.3 dir. 1); nontrivial instance; Chevalley torus version for centres with infinite
  arithmetic groups (input (E) fails there).
