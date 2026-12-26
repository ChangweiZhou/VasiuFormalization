# Roadmap step 5 — working plan (started 2026-12-26 ~04:10 UTC)

Paper source: repo file arXiv-math0307098v1.gz (Va2.tex, 2003 v1); extracted to /home/claude/paper_va3/va3.raw
(machine-local). Line numbers below refer to that file.

## Paper text located
- 3.2.3 Definitions: l.1593–1630 (1) integral model = faithfully flat O-scheme + G(A_f^p)-continuous action +
  equivariant iso M_L ≅ Sh_H(G,X)_L; 2) smooth: ∃ H0, M/H2 → M/H1 finite étale between smooth finite-type;
  3) EP/EEP; 6) ICM = smooth integral model over O_(v) with EP.
- 6.2.3 Lemma: l.4705–4714. Two quadruples (G_i,X_i,H_i,v_i), G1^der = G2^der, same adjoint quadruple:
  Sh_p(G1,X1,H1) exists and has EP ⇔ Sh_p(G2,X2,H2) exists and has EP; plus components over O^sh agree.
- 2.4 maps of Shimura pairs: l.773–789 (group hom f : G → G1 taking X into X1; injective/finite/cover).

## Current Lean state (checked 2026-12-26)
- 3.2.3: best current form is `ICMGeometry.FullPrimeToPSourceConclusion` (Conditional/FullPrimeToPSourceConclusion)
  and `FullHeckeICM.FullPrimeToPICM`: action, equivariant generic iso, quotient system, smooth tower, limit.
  Drift: the generic object `generic` is a free scheme parameter, not Sh_H(G,X) of a datum; continuity of the
  action is not a separate clause (it is implicit in the quotient system).
- 6.2.3: `Va3Lemma623TransferTheorem` (CorrectedPreabelianTransferSourceData:85) states a one-directional
  GST 8.2.4-style conclusion, not the iff, and has no O^sh component clause.
- 2.4: `ModularCurveLiteralSemantics.MapsDatum` uses `HodgeMapRealization` but sets three directions to `False`
  (adjoint→cover, cover→target, adjoint→target). `DatumMapAllowed` and `allowed_of_mapsDatum`
  (StandardModularActualGenericBoundary) depend on this. Mathematically: adjoint→cover and adjoint→target
  have no Hodge-compatible map (weight argument: h_adj kills the weight G_m, h_cover and h_target do not);
  cover→target (g ↦ (g,1) into GL2 × Gm) IS a genuine map, so its exclusion is wrong.
- Legacy six items (old roadmap §3): `sourceComponent_smooth` field at Va3SourceIntegralComponentCore:653 and
  Va3GaloisComponentDescentCore:89 (asserts Smooth of an all-level component; consumers: the two modular
  instances in StandardModularVa3SourceIntegralComponent / StandardModularVa3GenericBoundaryComponent);
  `hcompact` in Va3ComponentNormalization:2412; the new interface `SourceFaithfulFiniteLevelTransferData`
  (Conditional/SourceFaithfulFiniteLevelTransfer) already avoids both.

## Order of work
1. 2.4: define MapsDatum uniformly by HodgeMapRealization; prove the two nonexistence theorems (weight
   argument); keep DatumMapAllowed as "directions the modular families carry" and prove
   allowed_of_mapsDatum for adjoint→* from the theorems; cover→target needs the section map in the families.
2. 3.2.3: a single source-faithful predicate whose generic object is the actual all-level Sh(G,X) of the datum.
3. 6.2.3: restate as the iff with the component clause; keep the GST 8.2.4 statement under its own name.
4. Legacy items 1–6 via the new interface; retire sourceComponent_smooth and hcompact consumers.

## Progress (2026-12-26 02:20 UTC)
- 2.4 PARTLY done (main 55f35df): adjoint→cover and adjoint→target now `Nonempty HodgeMapRealization`
  and proved empty (ModularCurveAdjointMapsNonexistence). **OPEN item of step 5:** cover→target
  (g ↦ (g,1), GL2 → GL2 × Gm) is a genuine map but `MapsDatum` still sets it to `False`, because the
  `DatumMapAllowed` families do not carry the section map. Must be closed before step 5 is called done.
- 3.2.3 / 6.2.3 statements: new file `RequestProject/Va3/Definition323Lemma623.lean` (builds, standard
  axioms): `finiteAdelePComponent`, `productLevel` (H_p × K^p), `Quadruple` (hyperspecial level =
  `padicIntegralLevel`, model split reductive after faithfully flat étale base change, v | p),
  `IsIntegralCanonicalModelOf` (generic fibre of each 𝓜/K^p ≅ boundary's Sh at H_p × K^p, over L),
  `ExistsICM`, `Lemma623Comparison` (common derived group with iso over G0, common adjoint quadruple),
  `CommonStrictHenselization`, `ComponentsEmbedOver`, `Lemma623Statement` (iff + components both ways).
  Universe 0 only. Not stated: compatibility of levelwise identifications with Shimura-side
  transitions (boundary has no identity FiniteShimuraQuadrupleMap).
- Next: relate the old `Va3Lemma623TransferTheorem` (GST 8.2.4) to `Lemma623Statement` (rename/document),
  then the six transfer items, then the cover→target item.

## Progress (2026-12-26 02:30 UTC)
- 2.4 cover→target DONE (2438200): MapsDatum .cover .target = Nonempty HodgeMapRealization;
  DatumMapAllowed allows it; both package families carry it as inv targetToCover.
  (Existence of the realization for g ↦ (g,1) is not proved; not needed by any consumer.)
- Item 1 DONE (9831352): `sourceComponent_smooth` removed from Va3SourceIntegralComponent and
  Va3GaloisComponentDescentDatum; Va3AmbientIntegralData.hom_ext is now for FLAT sources
  (ofFiniteLevelEP and its two modular callers now need [IsDomain O_(v2)] [IsSeparated M_(v2)]);
  legacy endpoint keeps the smoothness as the visible field Va3Lemma623SourceData.legacyComponentSmooth;
  descendedComponent_smooth / componentInducedTargetModel_smooth / ..._isICM / targetNormalizationModel_isICM
  take it as an explicit hypothesis.
- Items 2-3 structural part DONE (b94252a): Va3Remark3215CompactLevelOpenClosed lost the phantom
  `hcompact` index; T removed from Va3Lemma623SourceData and va3Lemma623TransferTheorem.
- Remaining: item 3 proof (open-closed comparison at the finite quotient from the ALL-LEVEL
  open-closed embedding + quotient by H0, per Va3 3.2.15 "M/H0 is open closed in M1/H0"),
  item 4 (finite quotient = target normalization), items 5-6 (instantiate
  SourceFaithfulFiniteLevelTransferData, connect to endpoint), and the legacyComponentSmooth field
  (goes once the endpoint is moved to the finite quotient).

## Item 3 plan (2026-12-26 02:40 UTC; main 6e65be2 has everything above)
Va3 3.2.15 (paper l.2012-2016): with G^der = G1^der, M is open closed in M1 and M/H0 is open closed
in M1/H0 for every compact open H0. So: prove open-closedness at the ALL-LEVEL objects
(Remark3215.isOpenImmersion_of_generic_clopen applies there: both all-level objects have EP; the
source must be in the test class, which for Vasiu's healthy-regular class is 3.2.2 4)A (pro-étale
cover of smooth is healthy regular) -- take as explicit hypothesis, smoothTestClass can't satisfy it),
then descend to the H0-quotients with a purely categorical lemma:
  Lemma (QuotientClopen): π : M → Q, π1 : M1 → Q1 categorical H-quotients (IsFiniteLevelQuotient),
  φ : M → M1 H-equivariant open+closed immersion, φ̄ : Q → Q1 with π ≫ φ̄ = φ ≫ π1. Then φ̄ is an
  open+closed immersion.
  Proof: χ : M1 → pt ⊔ pt (U = range φ vs complement), H-invariant (U H-stable) ⇒ factors through
  Q1 ⇒ clopen Q1 = Q1_U ⊔ Q1_c with π1⁻¹ Q1_U = U. φ̄ lands in Q1_U (π epi). π1|U : U → Q1_U is a
  categorical H-quotient of U ≅ M (extend invariant g : U → T by π1 on U^c into T ⊔ Q1_c, factor,
  restrict; uniqueness by the same extension). Uniqueness of quotients ⇒ Q ≅ Q1_U compatibly ⇒ φ̄ =
  iso ≫ clopen inclusion.
New file planned: RequestProject/Conditional/Va3QuotientClopen.lean (general lemma), then
Va3Remark3215AllLevel.lean (all-level open-closed + descent), replacing the use of hcompact in
Va3Remark3215CompactLevelDerived.

## Item 3 progress (2026-12-26 ~03:00 UTC)
- DONE 2d...: RequestProject/Conditional/Va3QuotientClopen.lean (standard axioms):
  quotientMap_isOpenImmersion / quotientMap_isClosedImmersion, for categorical quotients by H and H1,
  ϕ : Γ → Γ1 with H onto H1, φ equivariant open+closed immersion, π ≫ φ̄ = φ ≫ π1.
- NEXT wiring: in Va3AllLevelAmbientMorphism, `descendedToAllLevel` (descended component → X, the
  all-level ambient cover with EP) is equivariant (descendedToAllLevel_equivariant, ϕ = phi).
  (a) Prove descendedToAllLevel is open+closed immersion via
      ICMGeometry.Remark3215.isOpenImmersion_of_generic_clopen at ALL level: source EP =
      I.descendedComponent_extensionProperty A K Q, target EP = X.extensionProperty, source healthy:
      the descended component is a healthy quotient (see extendGenericMorphismOfHealthyQuotient's
      hypothesis `A.targetHealthyBaseChange.restrict _ (E.sourceComponent_healthy ...)` — check what
      Remark3215 needs: hcH : T.IsHealthyRegular fc for the source fc), u generic clopen.
  (b) With L = image of compactOpen under phi (hypothesis replacing `hlevel`), apply
      quotientMap_* to get compactQuotientToAmbientViaAllLevel open+closed => a version of
      Va3Remark3215CompactLevelOpenClosed without hcompact (single component, then coproduct).
- DONE 3038f38: Conditional/Va3Remark3215FiniteLevel.lean (abstract 3.2.15 finite level from all-level).
- DONE (next commit): Conditional/Va3Remark3215AllLevelWiring.lean:
  compactQuotientToAmbientViaAllLevel_isOpenImmersion_isClosedImmersion (single component;
  hypotheses: u generic open+closed, N, genericDense, haH/hcH all-level in test class, hL: L = phi(H0)).
- NEXT: coproduct over orbit components (componentInducedCompactQuotientToAmbient) — needs the
  translated maps (translatedCompactQuotientToAmbientViaAllLevel) open+closed and pairwise disjoint images;
  then a Va3Remark3215CompactLevelOpenClosed constructor without hcompact. Then items 4-6.
- DONE 1c3b9fb: translatedCompactQuotientToAmbientViaAllLevel_isOpenImmersion_isClosedImmersion
  (translate by g; hL: L = g·phi(H0)·g⁻¹). Standard axioms.
- NEXT: (i) Sigma over OrbitComponent of the translated all-level maps is open+closed when the images
  are pairwise disjoint (and OrbitComponent finite, for closedness) — check OrbitComponent finiteness;
  (ii) identify legacy translatedCompactQuotientToAmbient (P,J finite-level actions) with the all-level
  version (descendedToAllLevel_proj_eq_descendedToAmbient does the untranslated case), or move the
  legacy endpoint to the all-level maps; then a hcompact-free constructor of
  Va3Remark3215CompactLevelOpenClosed; then items 4-6.

## Route decision (2026-12-26 ~03:20 UTC)
Gluing the translated compact quotients into the legacy coproduct map needs one group acting on
∐ components; the legacy chain uses finite-level actions (P, J) flagged wrong-level. Decision: new work
goes on the paper-faithful side (Lemma623Statement, FullPrimeToPSourceConclusion,
SourceFaithfulFiniteLevelTransferData, all-level 3.2.15 results above). The legacy chain stays as it is
and keeps compiling (nothing deleted); its endpoint TargetMSpine stays conditional legacy.
Next concrete target: prove the easy direction of Lemma623Statement components clause? No — next is
the "G2 → G1" direction of 6.2.3 at all level: Zariski closure of Sh_{H1}(G1,X1) in M2 is an ICM
(uses 3.2.14 closed embedding + 3.2.15). Check what the repo has for Zariski closure / normalization
(SchemeNormalization, FlatSchematicClosureTarget).
Plan for 6.2.3 direction "Sh_p(G2) exists ⇒ Sh_p(G1) exists" (paper l.4710), on the faithful side:
 1. Generic: B.finiteMapFunctoriality gives Sh_{H1×K}(G1) → Sh_{H2×K'}(G2) base change maps; 3.2.14/3.2.15
    (paper) say it's an open-closed embedding when G1^der = G2^der and E1 = E2. In the repo this is a
    hypothesis on the boundary (state it as `GenericOpenClosedEmbedding` data in the new file).
 2. Integral: the clopen piece of M2 extending the generic clopen = NormalFlatGenericClopenExtensionTheorem
    (N.opens) applied to M2 (healthy: needs all-level M2 in test class, 3.2.2 4)A hypothesis).
 3. EP of the clopen piece from EP of M2 + generic density (lemma to prove: clopen piece of EP model has EP).
 4. Build FullPrimeToPSourceConclusion for the piece: model := U, levels := images in M2/K (use
    Va3QuotientClopen idea: U H-stable clopen ⇒ U/K clopen in M2/K; need quotient existence for U —
    restrict the categorical quotient: π2|U : U → V(U) is a quotient, proved inside QuotientClopen
    (φbarV iso); factor that out as a lemma `IsFiniteLevelQuotient.restrictClopen`).
 Start with 3 and the restrict-quotient lemma (both self-contained).
- DONE 8363cf7: Conditional/Va3ClopenExtensionProperty.lean HasExtensionProperty.of_isClosed_opens (plan item 3 of 6.2.3 direction 1). Next: IsFiniteLevelQuotient.restrictClopen (factor out of Va3QuotientClopen: π₁|U : U → V is a quotient).
- WIP af9dfca: Conditional/Va3ClopenQuotient.lean: restrictAction (H acts on H-stable clopen U), indicator, e, V, Vc, p : U → V, pc. NEXT in same file: isQuotient_p (universal property via G : M → T ⨿ Q glued from g and π on compl; h := hπ.desc G; points of V go to inl; uniqueness via gluing on Q = V ⊔ Vc).
- DONE 4f5e938: ClopenQuotient.isQuotient_p (standard axioms). NEXT for 6.2.3 dir 1: (a) U := N.opens clopen of all-level M2 extending the generic clopen Sh_{H1}(G1) (needs generic open-closed data + haH); (b) EP via of_isClosed_opens; (c) assemble a FullPrimeToPSourceConclusion for U: levels K ↦ (V, p) from isQuotient_p for each K (restricted action: subgroup K of Γ ∩ stabilizer), smoothTower (V open in smooth M2/K ⇒ smooth), isLimitOfLevels, levelPresentation (restrict pro-étale presentations: hard). Also note: Γ for U is G1(A_f^p) not G2(A_f^p).
- DONE 53c9e46: preimage_V, isPullback_p, restrictPresentation (pro-étale presentations restrict to the clopen piece).

## Blueprint: clopen piece of a full model (6.2.3 dir 1), file Conditional/Va3FullModelClopenPiece.lean
Input: C : FullPrimeToPSourceConclusion Γ T; U : C.model.Opens closed; hU : ∀ γ (all Γ), ρ γ preserves U;
  hsurj : Surjective (U.ι ≫ C.structureMorphism) (hypothesis: Vasiu gets faithful flatness);
  genericDense (test class).
Output fields:
 - model U, structureMorphism U.ι ≫ C.structureMorphism, generic := genericFibre of it, genericIso := refl.
 - core: flat (open immersion ∘ flat), surjective (hsurj), qc (closed immersion is qc; comp),
   genericIso_over (simp), EP = HasExtensionProperty.of_isClosed_opens.
 - action := ClopenQuotient.restrictAction ρ ⊤ U (group ↥⊤ ≃ Γ — better: build HeckeAction Γ directly:
   restrictAut for γ ∈ ⊤; compose with MonoidHom Γ → ⊤ (Subgroup.topEquiv.symm)).
 - genericAction/equivariance: genericFibreMap of restricted actions (generic = genericFibre, so equivariance is rfl-ish).
 - levels K := ⟨V_K, p_K, isQuotient_p⟩ for the restricted action of K (needs action of K on U =
   restriction of the Γ-action; the quotient (C.levels K) of C.model by K gives V_K ⊆ (C.levels K).Q).
   Caveat: isQuotient_p is for action `restrictAction ρ H U hU` of the group ↥H with level ⊤, while
   FiniteLevelSystem needs level K of the Γ-action on U: restate isQuotient_p for (action on U by Γ, level K).
 - baseLevel := C.baseLevel; smoothTower: V_K open in smooth (C.levels K).Q ⇒ smooth/lft; qc: V_K closed
   in qc ⇒ qc; transitions: restriction of C.levels transitions to V-pieces (V_K1 → V_K2), finite étale
   as base change? (V_K1 = transition⁻¹(V_K2)? yes by indicator argument) ⇒ pullback ⇒ finite étale.
 - levelPresentation := restrictPresentation.
 - isLimitOfLevels: from C.isLimitOfLevels: maps g_K : Z → V_K compose to (C.levels K).Q, get v : Z → C.model,
   show v lands in U (v ≫ π_K lands in V_K, and π_K⁻¹ V_K = U) ⇒ lift.
Recommended first step: restate isQuotient_p with the Γ-action restricted to U and level K (generalize
ClopenQuotient to "action of Γ on U, U stable under H only ⇒ no Γ action"; so require stability under all Γ).
- DONE 93e22e5: restrictActionAll, isQuotient_pAll (Γ acts on Γ-stable U; quotient by K is p : U → V_K). Next: Va3FullModelClopenPiece.lean per blueprint.
- WIP 5e809f9: Conditional/Va3FullModelClopenPiece.lean: pieceLevel(s), pieceTransition_ι, transition_e, piece_isSmoothLevelTower DONE. Remaining: isLimitOfLevels, levelPresentation, core, generic/action fields, assemble clopenPiece.
- DONE 2734d3e: FullPrimeToPSourceConclusion.clopenPiece (standard axioms). Inputs: U closed open, stable under all Γ, surjective onto base, genericDense. NEXT: 6.2.3 dir 1 statement-level theorem: from ExistsICM B Q2 + generic open-closed embedding Sh(G1)→Sh(G2) data + N (clopen extension) + same group (G1^der = G2^der: compare A_f^p groups) ⇒ ExistsICM B Q1. Needs: U := N-extension of the generic clopen; IsIntegralCanonicalModelOf transfer (levelwise generic iso).

## Next file plan: RequestProject/Va3/Lemma623FirstDirection.lean (2026-12-26 ~03:00 UTC, main 2734d3e)
Goal: ExistsICM B Q₂ → (hypothesis bundle) → ExistsICM B Q₁, for Q₁ ↪ Q₂ injective with
G₁^der = G₂^der (paper l.4710: after reducing to f injective).
Hypothesis bundle `Va3Remark3214Input` (Shimura-theoretic, from 3.2.14/3.2.15, not provable from B):
  - ϕ : Q₁.AwayPoints →* Q₂.AwayPoints (points map of f), continuous, a closed embedding;
  - for the clopen piece: Γ₂-stability is replaced by: U is a union of Γ₂-translates? Simplest faithful
    version: take Γ := Q₁.AwayPoints acting on M₂ through ϕ, require levels of Q₁ to be the pieces at
    ϕ⁻¹(K₂)... needs a FullPrimeToPSourceConclusion over Γ₁ built from one over Γ₂ by "restriction of
    the acting group along an open embedding" -- NOT available when ϕ(Γ₁) is not open.
  => Decide: state direction 1 with an explicit input "the full model of Q₂ restricted to Γ₁" (a
     FullPrimeToPSourceConclusion Γ₁ T built from C₂ along ϕ) as a hypothesis; then apply clopenPiece
     to it with U := N-extension of the generic clopen, and transfer IsIntegralCanonicalModelOf via the
     levelwise generic isos (3.2.14 data: Sh_{H₁×K₁}(G₁) ≅ open-closed piece of Sh_{H₂×K₂}(G₂)).

## Open items for 6.2.3 (2026-12-26 03:10 UTC) — 6.2.3 is NOT proved while these are assumed
- OPEN-1 (stated, 49385dd): Va3 Remark 3.2.14 / [De1, 1.15] = `Va3.Remark3214Statement B`
  (paper l.2003-2010; closed embedding Sh_{H^p×H}(G,X) → Sh_{H^p×H1}(G1,X1)×E at suitable target level).
  NOT provable from the repo: the boundary's finiteMapFunctoriality only gives an integral morphism;
  missing = Deligne [De1, 1.15] (adelic double cosets + finiteness of arithmetic groups); the repo's
  AlgebraicComplexUniformization gives complex points only. No dependency (Mathlib, Stacks, TauCeti) has it.
- OPEN-2: Va3 Remark 3.2.15 generic openness (paper l.2012-2016: if also G^der = G1^der, M is open closed
  in M1 and M/H0 in M1/H0; "3.2.14 is sufficient" + E(G,X) = E(G1,X1) [De1, 3.8]). The level
  correspondence the coordinator mentioned is the finite-level content of 3.2.14 itself
  ({k ∈ K2 : k·Sh(G1) ∩ Sh(G1) ≠ ∅} = image of f^{-1}K2), not a separate statement in the paper.
- OPEN-3 (pure AG, provable): "induced quotient": U clopen in M2, Γ1 →ϕ Γ2 preserving U, K2 level with
  Stab_{K2}(U) = ϕ(ϕ^{-1}K2) and other translates disjoint ⇒ U/ϕ^{-1}K2 ≅ image piece of M2/K2.
- OPEN-4: FiniteLevelSystem asks for quotients at EVERY compact open K1 ⊆ G1(A_f^p); levels not of the
  form ϕ^{-1}K2 need quotients by finite groups (Mumford [Mu1, p.112], external boundary in the repo).
- DONE b504d91/a896334 (OPEN-3, standard axioms): Conditional/Va3InducedQuotient.lean.
  Ambient.isQuotient_induced: K-translates of U cover M, translate meets U only for k ∈ L, L ≤ K,
  π : M → M/K ⇒ U.ι ≫ π is the L-quotient of U. isQuotient_iU_p: same inside a K-stable closed open W
  (W covered by translates of U): iU ≫ p : U → V ⊆ M/K is the L-quotient. NEXT: restrictActionVia
  (Γ₁ acting on U through ϕ) and transfer of the quotient from level L = ϕ(K₁) to level K₁.
- DONE (Va3InducedQuotientVia.lean): restrictActionVia, isQuotient_via (level ϕ(K₁) ↔ K₁),
  exists_openClosed_embedding: any quotient of U by K₁ (Γ₁ acting via ϕ) embeds into M/K₂ as an open and
  closed immersion over π, given W K₂-stable clopen ⊇ U covered by translates and the stabilizer hypothesis
  {k ∈ K₂ : kU ∩ U ≠ ∅} ⊆ ϕ(K₁) ≤ K₂ (this stabilizer hypothesis = finite-level content of 3.2.14, OPEN-1).
- DONE (Va3/LevelPullback.lean, standard axioms): CompactOpenSubgroup.exists_comap_eq: for ϕ : Γ₁ →* Γ₂
  continuous and inducing, with compact open subgroups a basis at 1 in Γ₂, every compact open K₁ is ϕ⁻¹K₂.
  => OPEN-4 needs NO Mumford quotient when ϕ is an embedding (Vasiu reduces 6.2.3 to f injective).
  Remaining for OPEN-4: (a) the basis property for G₂(A_f^p) (standard, not yet proved in repo);
  (b) ϕ inducing (closed embedding of G₁(A_f^p) in G₂(A_f^p) for f injective).
- DONE 7b21331: isQuotient_via_of_actsAs, exists_openClosed_embedding_of_actsAs/_of_translates: the
  stabilizer L = {k ∈ K₂ : kU ∩ U ≠ ∅} may be bigger than ϕ(K₁) (example G₂ = G₁ × G_m: (1,t) with t in
  the closure of Q_{>0}^× fixes U) as long as each l ∈ L acts on U as some ϕ(γ), γ ∈ K₁. Only remaining
  topological input: the union of K₂-translates of U is closed.
- FOUND: Concrete/RepresentedClosedImmersionTopology.lean already proves the points map of a closed
  immersion is a closed embedding in the evaluation topology (inducing). So for OPEN-4 only the basis
  property remains: OPEN-4b = compact open subgroups form a basis at 1 of G(A_f^p) (van Dantzig; needs
  G(A_f^p) locally compact t.d. via finitely many coordinates; Mathlib has only the compact-group case
  exist_openSubgroup_sub_clopen_nhds_of_one).
- Assembly of a FullPrimeToPSourceConclusion Γ₁ for U (6.2.3 dir 1) still needs, per level K₁, a K₂ with
  K₂.comap ϕ = K₁ (LevelPullback) AND the stabilizer property (finite-level content of 3.2.14 = OPEN-1)
  AND closedness of translates, chosen compatibly along K₁ ⊆ K₁' (transitions = base change of
  M/K₂ → M/K₂' restricted to clopen pieces).
- DONE a5f378a (standard axioms): OPEN-4 CLOSED for f injective. Foundations/VanDantzig.lean (van Dantzig
  for locally compact t.d. T2 groups), Foundations/AwayAdeleTopology.lean (A_f^p locally compact, T2, t.d.),
  Va3/AwayPointsCompactOpenBasis.lean: G(A) closed-embeds in A^s via finitely many generators (locally
  compact, T2), exists_compactOpenSubgroup_subset_away (basis at 1 of G(A_f^p)),
  exists_level_comap_eq_of_isClosedImmersion (every K₁ ≤ G₁(A_f^p) is f⁻¹K₂ for a closed immersion f).
  Remaining open for 6.2.3 direction 1: OPEN-1 (3.2.14: stabilizer acts through ϕ(K₁) on U, closedness
  of translates), OPEN-2 (3.2.15 generic openness, E equality), assembly of the Γ₁ full model.

## Assembly plan: Γ₁ full model on U (6.2.3 dir 1), 2026-12-26 05:35 UTC
Hypotheses (Shimura side, = finite-level content of 3.2.14, OPEN-1):
  hgood : ∀ K₁, ∃ K₂ ⊇ ϕ(K₁), every k ∈ K₂ moving a point of U into U acts on U as ϕ(γ), γ ∈ K₁.
  (goodness is inherited by every K₂'' ≤ K₂ with ϕ(K₁) ⊆ K₂''.)
  hclosed : ∀ K₂, union of K₂-translates of U is closed (true via integrality of M → M/K₂; not derived).
Steps: (a) goodSubgroup L(K₁,K₂) = {k ∈ K₂ | ∃ γ ∈ K₁, U.ι ≫ ρ k = U.ι ≫ ρ(ϕγ)} is a subgroup;
 (b) inducedLevel K₁ : FiniteLevelQuotient (restrictActionVia) K₁ with embedding into (C.levels K₂).Q;
 (c) for K₂'' ≤ K₂ both good for K₁, the two embeddings are compatible with C.levels.transition;
 (d) smoothTower below baseLevel₁ := ϕ⁻¹(C.baseLevel) (compact since ϕ closed embedding);
 (e) transitions finite étale: clopen piece of base change of C's transition;
 (f) levelPresentation, isLimitOfLevels, core/generic fields (as in clopenPiece).
- DONE 5c1961e: Va3InducedLevel/ Va3InducedLevelTransition/ Va3InducedLevelSystem: IsGood, actsAs subgroup,
  inducedLevel (U/K₁ = closed open piece of M/K₂), proj surjective, transitions = restrictions of M's
  transitions (finite étale), chosen good levels (inside base₂ below base₁), inducedSystem : FiniteLevelSystem
  for the Γ₁-action, inducedSystem_isSmoothLevelTower (smooth/lft/qc, finite étale surjective transitions).
  Inputs: hgood (OPEN-1 finite-level content), hclosed (translates closed), hbase, tower₂, hs₂ (surjective
  projections of M below base₂; follows from C.levelPresentation).
- NEXT: isLimitOfLevels for U needs one more topological input on the Γ₂-action:
  hint : ⋂_{K₂} (K₂-translates of U) = U (continuity of the action; true, not derived). Then
  levelPresentation from the induced tower (ProEtaleRealization.above pattern), core/EP (clopenPiece),
  generic fields; levelGenericIso needs OPEN-2.
- DONE (Va3InducedLimit.lean, standard axioms): comapLevel, toAmbient, inducedSystem_isLimit (U = lim U/K₁),
  extra inputs: isLim₂ (C.isLimitOfLevels), hs₂, hbase' (ϕ⁻¹ base₂ ≤ base₁), hsep (U = ⋂ translates),
  hϕ continuous, hprop (ϕ⁻¹ of a compact open is compact). NEXT: levelPresentation for U → U/K₁.
- DONE (Va3InducedFullModel.lean, standard axioms): FullPrimeToPSourceConclusion.inducedFullModel :
  FullPrimeToPSourceConclusion Γ₁ T on U (action via ϕ, induced levels, smooth tower below base₁,
  presentations from LevelProjectionProEtale, limit, EP from of_isClosed_opens). Inputs: hgood (OPEN-1),
  hclosed, hsep (continuity of the Γ₂-action), hϕ, hprop, hbase, hbase', genericDense, hsurj.
  Remaining for ExistsICM B Q₁ from ExistsICM B Q₂: levelGenericIso (OPEN-2: generic fibre of U/K₁ ≅
  Sh_{H₁×K₁}(G₁)), and producing U (N-extension of the generic clopen) — then 6.2.3 dir 1 statement.
- CHECKED 2026-12-26 05:50 UTC [WRONG, see 94ac476 below: both follow]: first thought neither follows from the
  full-model definition. Missing facts:
  (F1) the finite-level projections are geometric quotients: π_K(x) = π_K(y) ⇒ y ∈ K·x. The definition
       has only CATEGORICAL quotients (IsFiniteLevelQuotient); nothing says fibres are orbits. With F1,
       translates(K) = π_K⁻¹(π_K(U)).
  (F2) π_K : M → M/K is a closed map (integral / universally closed). Plausible from the presentation
       (limit of finite transitions ⇒ integral), but Mathlib has no lemma that a cofiltered limit of
       integral (or finite) morphisms is integral, nor any topology-of-limit result beyond
       Scheme.nonempty_of_isLimit / compactSpace_of_isLimit. F1 + F2 ⇒ hclosed.
  (F3) for hsep: points of M are separated by the projections up to orbits, i.e. a point lies in U
       (closed) if all its images lie in π_K(U); needs F1 at all levels plus a compactness argument in
       K and the limit topology of M (not in Mathlib).
  Keeping hclosed and hsep as explicit hypotheses of inducedFullModel.

## 6.2.3 direction 2 (Sh_p(G₁) exists ⇒ Sh_p(G₂) exists), paper l.4712, analysis 2026-12-26 05:55 UTC
Paper route: take a connected component 𝒞 of the image of Sh_{H₁}(G₁) in Sh_{H₂}(G₂) and its stabilizer
ℋ ⊆ G₂(A_f^p); by 3.3.2 (G₂(A_f^p) permutes the components transitively) it suffices to build 𝒞_p over
E(G₂)_(p) with an ℋ-action (then induce from ℋ to G₂(A_f^p)). 𝒞'_p over E(G₁)_(p) is a clopen piece of
Sh_p(G₁) (direction-1 machinery: inducedFullModel-type construction, here for ℋ acting through G₁?);
then Galois descent from E_(p) (Galois closure) to E(G₂)_(p), effective by [Mu1, p.112] (quasi-
projectivity), EP by 3.2.2 4) B).
Missing pieces, none in the repo or its dependencies:
 (D2-a) Va3 3.3.2 (Deligne [De1, 2.5] + [MS, 3.4] trick): transitivity on π₀ — roadmap step 6 lists 3.3.2.
 (D2-b) effective Galois descent for quasi-projective schemes with an ample line bundle ([Mu1, p.112]);
        Stacks gives fpqc descent only for affine morphisms (0245, 02L5).
 (D2-c) induction of a model from the stabilizer ℋ (closed, not open) to G₂(A_f^p): at level K the
        finite union ⨿_{ℋ\G₂/K} 𝒞_p/(ℋ ∩ gKg⁻¹), then the limit; finiteness of ℋ\G₂/K needs π₀(Sh_K) finite.
 (D2-d) 3.2.14/3.2.15 again (OPEN-1/2), and E(G₁)_(p) → E(G₂)_(p) étale [Mi3, 4.7].
Decision: direction 2 depends on roadmap step 6 (3.3.2, 3.2.15) and on descent infrastructure; it is
not attempted inside step 5. Recorded as OPEN-5 (D2-a..d).
- SUPERSEDES the 05:50 "CHECKED" note: hclosed and hsep ARE derivable, without orbits (F1) or
  integrality (F2). DONE 94ac476 (Conditional/Va3TranslatesTopology.lean, standard axioms):
  exists_level_preimage_eq (U clopen = π_K⁻¹ V, Stacks 01Z4 via Mathlib exists_preimage_eq, M compact
  by compactSpace_of_isLimit), isClosed_translates (union of K₂-translates = finite union over
  (K∩K₂)-cosets, since U is (K∩K₂)-invariant), exists_not_mem_translates (Mathlib
  isBasis_preimage_isAffineOpen). inducedFullModel' has only the Shimura input hgood (3.2.14, OPEN-1)
  plus the group inputs hϕ, hprop, hbase, hbase', genericDense, hsurj.
- DONE e28901b + next (Conditional/Va3InducedTransferData.lean, standard axioms), transfer items on the
  source-faithful side for the induced model C₁ = inducedFullModel':
  item 3: inducedToAmbient (C₁/H → C/K₂) is an open AND closed immersion (proved, no hypothesis);
  item 5: inducedTransferData : SourceFaithfulFiniteLevelTransferData C₁ H … (generic object = the
    generic fibre of C₁/H itself), inducedTransferGeometry = transferGeometry with hopen/hclosed proved;
  item 4: inducedLevel_isNormalizationOfIn: C₁/H is the normalization of C/K₂ in its generic fibre,
    given hnorm (C₁/H is its own normalization in its generic fibre). hnorm is true for smooth
    schemes over a DVR, but the repo has no general lemma (smooth over DVR ⇒ normal ⇒ integrally closed
    in the generic fibre); only concrete instances (StandardModularLevelThreeModelNormalization).
  item 6 (connect to the endpoint ExistsICM / Lemma623Statement) rests on OPEN-2 (generic
    identification with Sh(G₁), E(G₁)=E(G₂) [De1 3.8]) and on transporting the model from O_(v₂) to
    O_(v₁): NOT done.
- 06:15 UTC CLOSED item 4: inducedLevel_isNormalizationOfIn_of_le (bbd3aa2) — for H ≤ base₁ and O an
  integrally closed domain, hnorm follows from smoothTower.smooth + the repo's
  Foundations/GenericFibreNormalization.smooth_genericFibreProj_isNormalization_id. (My earlier note
  that the repo lacked this lemma was wrong.) Full build 37,169 jobs EXIT 0; main fast-forwarded to
  bbd3aa2 and read back from GitHub.
  Step 5 still NOT finished: OPEN-1 (3.2.14), OPEN-2 (3.2.15/De1 3.8), OPEN-5 (direction 2), item 6.
- 06:10 UTC step 6 started: DELIGNE_115_PLAN.md (lemma list for De1 1.15 / 3.2.14 and for 3.3.2).
  L4, L5, L6a proved (17a78d9). OPEN-1 refinement: hgood is stronger than 3.2.14; plan to replace it
  by the finite-level open-closed immersion U/K₁ → M₂/K₂ (paper-faithful), see DELIGNE_115_PLAN.
- 06:14 UTC OPEN-1 RESTATED (8ac1e44, standard axioms). Conditional/Va3InducedLevel.lean:
  OLD condition (kept, renamed IsStabilizerGood): ϕ(K₁) ≤ K₂ and every k ∈ K₂ moving a point of U
    into U acts on all of U as some ϕ(γ), γ ∈ K₁. Stronger than Va3; true for neat K₂ only through
    facts not in Va3 (stabilisers at infinite level lie in the closure of Z(ℚ)∩K₂).
  NEW condition IsGood ρ ϕ U hU K₁ K₂: ϕ(K₁) ≤ K₂ and for every K₂' ≤ K₂ with ϕ(K₁) ≤ K₂' (and
    closed translates) the morphism U → (its image V ⊆ M/K₂') is the quotient of U by K₁, i.e.
    U/K₁ ≅ V. This is Va3 3.2.14 (closed embedding after base change to E(G₁,X₁), for K₂ small)
    together with the finite-level sentence of 3.2.15 (M/H₀ ⊂ M₁/H₀). Openness and closedness of V
    in M/K₂' are NOT in the hypothesis: they are proved from U open and closed in M
    (isClosed_inducedPiece; V open as an image piece) — the 6.2.3 hypothesis G^der = G₁^der via 3.2.15.
  IsStabilizerGood.isGood: old ⇒ new. All downstream files take the new IsGood; old file content is
    in the same file, and /tmp copy only (git history has the old version at bbd3aa2).

## 2026-12-26 ~08:20 UTC (thread)
- 3.2.14 for the tower boundary proved relative to inputs (A)-(E): Va3/Remark3214Boundary.lean `remark3214_of_inputs`
  (commit 82ae0f2); details in DELIGNE_115_PLAN.md.
- 3.2.15 generic part (OPEN-2, generic only): Va3/Remark3215Generic.lean `remark3215_generic_of_inputs`: with input
  (F) flatness of the comparison morphism (G^der = G1^der; [De1 1.15, 3.8]) the closed immersion is also an open
  immersion (Mathlib IsOpenImmersion.of_flat_of_mono). E(G,X)=E(G1,X1) [De1 3.8] not used. Integral part of 3.2.15 open.
- Link 3.2.14 -> IsGood (6.2.3 dir. 1): NOT done. What it needs (lemma list):
  (L1) identify the generic fibre of the integral model tower M/K (FullModel C) with Sh_K(G2,X2) of the boundary,
       compatibly with transitions/levelChange (IsIntegralCanonicalModel gives an iso per level; compatibility with the
       tower transitions is not a boundary field yet);
  (L2) U (clopen in M) has generic fibre = image of Sh(G1) at infinite level (needs infinite-level uniformization of
       M_eta = lim Sh_K, not in the boundary);
  (L3) from injectivity of Sh_{K1}(G1)(C) -> Sh_{K2}(G2)(C) (3.2.14) derive IsStabilizerGood (each k in K2 with
       kU meets U acts on U as phi(gamma), gamma in K1): needs (L2) plus reducedness/density of C-points to pass from
       points to morphisms on U;
  (L4) then IsStabilizerGood.isGood (exists) gives IsGood.
  (L1)-(L2) are new boundary inputs; (L3) is provable once they are stated.
- Nontrivial instance (CM torus in GL2): NOT done. The repo has no concrete ModelGeometryBoundary instance at all
  (genericShimuraVariety for every (G,H,X,E,w), healthy-regular test classes, finiteMapFunctoriality); building one
  for a torus needs Sh_K(T) = T(Q)\T(A_f)/K as a zero-dimensional E-scheme with Galois action (Shimura reciprocity
  for T, = CM main theorem input). Too much is missing; moved on to 3.2.15.

## 2026-12-26 ~08:40 UTC: IsGood link (6.2.3 dir. 1) — STUCK, analysis
Tried to derive IsGood from 3.2.14 via (L1) generic fibre of M/K = Sh_K(G2) compatibly with transitions and
(L2) U_eta = Sh(G1) at infinite level. Findings:
- The repo's sufficient condition IsStabilizerGood (every k in K2 meeting U acts on ALL of U as one phi(gamma)) is
  in general FALSE when U is disconnected: from 3.2.14 one only gets, for each point u, k.u = phi(gamma_u).u with
  gamma_u in K1 depending on u (same orbits, not the same element). So (L3) cannot target IsStabilizerGood.
- IsGood itself (U/K1 = image piece of M/K2') then needs a further fact about the integral tower: a quotient of a
  pro-etale Galois tower by a closed subgroup is determined by its orbit relation (if two closed subgroups of K2'
  have the same orbits on the clopen U, they have the same quotient of U). Not in the repo, Mathlib or TauCeti;
  in Vasiu it is implicit in the Cartesian squares of 3.4.1 (M -> M/H_i pro-etale) and [Mu1, p.112].
- Missing for the link, as inputs to state: (L1), (L2), (L5) "orbit relation determines the finite-level quotient
  of U". With them, (L3) = pointwise orbit equality from 3.2.14 (needs C-points dense in U_eta and U reduced:
  U is normal, generic fibre of finite type over E at finite level so Jacobson; closed points of a finite level
  have finite residue fields over E, embed in C — same argument as ComplexPointsSuffice) is provable.
- Not done now (coordinator: record and move on). Same blocker for the integral part of 3.2.15 and transfer item 6.

## Table of stated inputs (all hypotheses, none proved here) — kept current
| tag | content | source | used by |
| (A) | comparison maps Sh_{H1}(G1) -> Sh_K(G2)_E finite, unramified for K <= K0 | Va3 2.4, De1 1.15 step 1 | remark3214_of_inputs, remark3215_generic_of_inputs |
| (B) | comparison maps compatible with level changes | De2 5.4 | same |
| (C) | Sh_{H1}(G1) finite type over E; Sh_K(G2) separated (and loc. finite type for 3.2.15) | De2 / canonical models | same |
| (D) | X1 -> X2 injective | De1 1.15 (f injective) | same |
| (E) | proper discontinuity at K0: rational elements relating two points finite (centre-free) | arithmetic groups; De1 1.15.2 when centre has infinite arithmetic subgroups (needs Chevalley for tori) | same |
| (F) | comparison map flat (G^der = G1^der) | De1 1.15, 3.8 | remark3215_generic_of_inputs |
| SB | ShimuraTowerBoundary fields: hodgeDomain(+Map, equivariance), levelChange(+over), basePoint(+compat), uniformization, uniformization_levelChange, uniformization_finiteMap | De2 2.1-2.5, 5.4 | all of the above |
| 3.3.2 | Lemma332Statement (Gamma transitive on geometric components) | De1 2.5, MS 3.4 | (not yet consumed) |
| CM | CMMainTheorem (Shimura 5.4 with level) | Shimura | M1 (step 4) |
| hgood/IsGood | finite-level content of 3.2.14+3.2.15 on the integral tower | Va3 3.2.14, 3.2.15 | Va3InducedFullModel (6.2.3 dir. 1) — OPEN-1 |
| (L1),(L2),(L5) | proposed, not yet stated in Lean (see above) | Va3 3.4.1, Mu1 p.112 | would discharge IsGood |

## 2026-12-26 ~09:00 UTC: Va3 3.4.1 — analysis and first piece
Proof steps (paper l.2101-2162) vs repo:
1. "M has the EP if M1 has it": REPO HAS IT (NormalizationLifting.normalizationLiftsHealthyRegular,
   NormalizationFirstExtensionProperty.hasExtensionProperty_normalization).
2. Choice of H0, K0 with M1/K normal of finite type and etale over M1/K0 (2.11): needs a "normal integral model"
   tower structure. MISSING: the repo has IsSmoothLevelTower / FullPrimeToPICM (smooth) only; a normal analogue
   (IsNormalLevelTower: IsNormalScheme levels, finite type, finite etale transitions) is to be defined (step 6 goal).
3. P_i = normalization of the closure of (M/H_i)_E in M1/H_i; Cartesian right squares: needs the same pro-etale
   tower fact as the IsGood link ((L5): orbit relation determines the quotient). MISSING.
4. P_i finite over S_i by excellence: repo proves finiteness of normalization in special cases
   (ArithmeticSchemeNormalizationFinite: Dedekind/DVR bases, integral algebras, polynomial); general
   "finite type over Z_(p) is Nagata" is MISSING (not in Mathlib/TauCeti).
5. g_i iso (integral, same generic fibre, P_i normal, flat source): affine heart PROVED,
   Foundations/IntegralBirationalIso.lean `bijective_algebraMap` (standard axioms). Scheme-level gluing: next.

## 2026-12-26 ~09:30 UTC: coordinator's route to IsGood via normality (07:12 note)
- (1) PROVED: Foundations/IntegralBirationalIso.lean `bijective_algebraMap`.
- (2) PROVED: same file `invariants_integrallyClosed` (fixed subring of a family of ring endomorphisms fixing pi,
  in a pi-torsion-free ring integrally closed in R[1/pi], is pi-torsion-free and integrally closed in S[1/pi]).
- (3) reduction found: the repo's `isQuotient_iU_p` already gives U -> V as the quotient by the stabilizer L of U in
  K2' (restricted action). So IsGood <=> every K1-invariant morphism U -> T is L-invariant. Sub-steps:
  (3a) invariants commute with localization at an invariant pi (ring lemma, easy);
  (3b) affine-locally on V (V affine W, preimage Spec R): R^{phi K1} = R^L, from (1),(2),(3a) and the generic iso
       (generic iso = remark3215_generic_of_inputs + (L1) + (L2): still inputs);
  (3c) from R^{phi K1} = R^L to L-invariance of K1-invariant morphisms into ARBITRARY T: points via transitivity of
       the profinite groups phi K1 and L on primes of R over a prime of R^{phi K1} = R^L (Mathlib IsInvariant for
       finite quotients + compactness), then sheaf maps by restricting to g^{-1}(affine) which is then L-stable.
  Status: (3a)-(3c) not yet written; (3c) is the long one (gluing). Only the G^der = G1^der case (V open and
  closed) is covered, as the coordinator noted; 3.2.14 alone gives nothing here.
- 09:55 UTC: (3c) point part PROVED: Foundations/InvariantsOrbit.lean `exists_smul_eq` (profinite K with invariants A,
  any L fixing A: l.P = k.P). Scheme form of (1) PROVED: Foundations/IntegralBirationalScheme.lean
  `isIso_of_isIntegralHom` (integral g, iso over affine opens in D(pi), pi-torsion-free on both sides, target
  integrally closed in its pi-localization on affine opens => IsIso g). Serves 3.4.1 (g_i) and route (3).
  Remaining for (3): translate the HeckeAction on U into ring actions on Gamma(U_W) with continuity (open
  stabilizers of sections: from M = lim M/K), R^{K1}=R^L from the generic iso, then gluing for arbitrary T.
- 10:05 UTC: coordinator hint (U/K1 as a quotient scheme in the repo): checked — NO. The repo's quotients M/K are
  fields of the full model (FiniteLevelSystem), finite-group quotients are an external boundary (Mumford), and no
  quotient of U by K1 exists without IsGood itself. Route (3) therefore still needs, besides (L1),(L2):
  (L6) the finite-level quotient maps are quotients of structure sheaves: O_{M/K}(W) = Gamma(M, pi^-1 W)^K on opens
       W (true for Mumford-type quotients; not derivable from the categorical universal property alone), and
  (L7) continuity: each section of M over pi^-1 W is fixed by an open subgroup (from M = lim M/K).
  With (L1),(L2),(L6),(L7) the proof is: R^{phi K1} = R^L on affine W (isIso_of_isIntegralHom applied to
  Spec R^{phi K1} -> W, with invariants_integrallyClosed and the generic iso), orbits on primes agree
  (exists_smul_eq), then gluing for arbitrary T. Not started (long); recorded, moving on.
- 10:30 UTC: 3.4.1 step "g_i iso" PROVED at scheme level for relative normalizations:
  Foundations/NormalizationComparison.lean `isIso_of_isIntegralHom_normalization` (f : X -> Y qc qs, pi in Gamma(Y)
  a unit on X; q : Q -> normalization of Y in X integral, iso over affine opens in D(pi), Q pi-torsion-free => IsIso q).
  Uses integralClosure_piNormal, closed_of_ringEquiv, isIso_of_isIntegralHom_of_cover (all proved, standard axioms).
- 10:45 UTC (after a machine restart; work dir survived): (L7) is now a THEOREM, not an input:
  Va3/LevelTowerLimit.lean: `levelCone_isLimit` (the levels below H0 with the projections form a Mathlib limit cone,
  from FullPrimeToPICM.isLimitOfLevels), `exists_level_fixing_section` (a section of M over pi_i^{-1}W, W affine,
  is fixed by some smaller level H_j), using Mathlib AffineTransitionLimit (isLimitOpensCone,
  exists_appTop_pi_eq_of_isAffine_of_isLimit). Needs only affine transitions below H0 (finite in IsSmoothLevelTower).
- (L6) plan: for K' <= K normal and W affine in M/K: Gamma(M/K,W) = Gamma(M/K',W')^{K/K'} by bijective_algebraMap
  (A -> B^G integral, same generic fibre, A pi-normal). Needs: (i) the K/K' action on M/K' (descends by the
  universal property), (ii) generic fibre of M/K' -> M/K is the quotient by K/K' (input: Sh_{K'} -> Sh_K Galois for
  neat K, [De2 2.1] / Mi), (iii) A pi-normal: normal scheme flat over O (lemma to write), (iv) passing to M by the
  colimit (L7 machinery).
- 11:05 UTC: (L6) pieces PROVED: closed_away_of_isIntegrallyClosed (normal domain integrally closed in A[1/s]);
  Va3/FiniteLevelGaloisAction.lean: levelAct (k in K acts on M/K' for K' normal in K), proj_levelAct,
  levelAct_transition (trivial over M/K), levelAct_of_mem (K' acts trivially). main 8668cfc.
  Still to do for (L6): ring form (A = B^{K} on affine W, via bijective_algebraMap; needs the generic Galois input
  (L6') and integral affine covers of normal levels), then passage to M (colimit over K' normal), then IsGood gluing.
- 11:15 UTC: ring form of (L6) PROVED: Foundations/IntegralBirationalIso.lean `mem_range_of_pow_mul_mem`
  (A -> B injective integral, B pi-torsion-free, A integrally closed in A[1/pi]; pi^m b in A => b in A). With the
  generic Galois input stated elementwise ((L6'): for W affine in M/K and b in Gamma(M/K', W') fixed by K/K',
  pi^m b comes from Gamma(M/K, W)), this gives Gamma(M/K, W) = Gamma(M/K', W')^{K/K'} on integral affine W.
  Remaining for IsGood: (a) integral affine cover of normal levels; (b) the K/K' action on sections (levelAct);
  (c) colimit passage to M (exists_level_fixing_section + Mathlib exists_app_map_eq_map_of_isLimit);
  (d) gluing for arbitrary T. Inputs left on this route: (L1), (L2), (L6').
- 12:40 UTC: IsGood route, abstract part PROVED (standard axioms, main 8e4aa37):
  Va3/InvarianceTransfer.lean `comp_eq_of_forall` (gluing to arbitrary T from fibres=orbits, points, sections),
  `fixed_of_generic`; Va3/FiberOrbit.lean `exists_eq_of_eq` (fibres of affine q are orbits of a profinite K,
  from invariants + open stabilisers, via Mathlib exists_smul_of_under_eq_of_profinite and primeIdealOf);
  Va3/InvarianceFromInvariants.lean `comp_eq` (K-invariant morphism to any T is invariant under every sigma_i
  over Y) and `invariant_of_generic` (invariant sections from: integral, injective, pi-torsion-free,
  Gamma(Y,W) pi-normal, generic ring statement). Foundations: mem_range_of_pow_mul_mem,
  closed_away_of_localizations, range_eq_invariants.
  NEXT: instantiate with X = U, Y = image of U in M/K2' (q = restriction of p), sigma = restricted L-action,
  tau = phi(K1)-action; supply q affine+universally closed (U -> V: limit of finite maps), open stabilisers
  (from L7), injectivity/torsion/normality from the levels, and the generic input (L1)+(L2) in ring form.
  Then IsGood from isQuotient_iU_p (U -> V is the L-quotient) + comp_eq.
- 13:55 UTC: IsGood link DONE relative to "U -> V is a geometric quotient" (standard axioms, branch 119e029):
  Va3/GeometricQuotientDescent.lean `existsUnique_desc` (Mumford 0.1: affine, universally closed, surjective,
  injective on affine sections, fibres = orbits, invariant sections pulled back => categorical quotient; glued
  along the basis of affine opens whose preimage maps into an affine of T, Mathlib glueMorphismsOfLocallyDirected);
  `ext_of_surjective`, `ext_restrict` (epimorphism). Va3/GeometricLevelQuotient.lean `IsGeometric`,
  `IsGeometric.isFiniteLevelQuotient` (fibres = orbits from FiberOrbit). Va3/IsGoodOfGeometric.lean
  `isGood_of_isGeometric`: IsGood rho phi U hU K1 K2 from IsGeometric (restrictActionVia ...) K1 (iU >> p) at every
  K2' between phi(K1) and K2. No disjointness of translates, no IsStabilizerGood.
  IsGeometric components and where they should come from:
   (G1) invariance of q: from p invariant (provable now);
   (G2) q affine + universally closed: from pi : M -> M/K2' integral (limit of finite maps; Mathlib lacks
        "cofiltered limit of integral is integral") -- to prove or state;
   (G3) q surjective: from pi surjective (hsurj of the full model);
   (G4) injective on affine sections: V reduced (normal level) + q surjective;
   (G5) open stabilisers: from L7 (exists_level_fixing_section) transported to U;
   (G6) invariant sections pulled back: InvarianceFromInvariants.invariant_of_generic from normality of the
        level + torsion-freeness + integrality + the generic statement (L1)+(L2) in ring form (INPUT).
- 14:40 UTC: (G1),(G3),(G4) PROVED: Va3/IsGeometricInduced.lean qU_invariant, qU_isIntegralHom (from pi integral,
  U clopen), qU_surjective (pi surjective), qU_app_injective (Q reduced); isGeometric_qU, isGood_of_sections.
  (G2) PROVED without input: Va3/LimitIntegral.lean isIntegralHom_pi_app (cofiltered limit with integral
  transitions has integral projections), Va3/LevelProjIntegral.lean isIntegralHom_proj(_of_finite).
  Coordinator point (10:50 note): IsGood quantifies over ALL subgroups K2' between phi(K1) and K2; the level
  conditions (integral, reduced, L7-continuity) are only available for the levels of the full model (compact
  open K2', where any categorical quotient is iso to the level). All consumers (chosen_isGood, commonLevel via
  mono, inducedLevel at K2 itself) use only compact open K2'. DECISION: add IsGoodAmong (family of levels),
  IsGood = IsGoodAmong univ kept, and generalize LevelSystem/FullModel/TransferData/InducedLimit to
  IsGoodAmong (compact opens). Next.
- 15:05 UTC: SUPERSEDES the 14:40 DECISION (no refactor needed): Va3/IsGoodOfLevel.lean `isGood_of_level`
  (standard axioms): if U -> V2 is the K1-quotient at ONE level K2 (one quotient pi2), then K2 is good, i.e.
  the clause holds at every K2' between phi(K1) and K2 and every quotient pi' (also non-open K2'): existence
  by descending W' -> W2 -> V2 -> T along p', uniqueness by the pieces k^-1 U covering W'.
  `isGood_of_level_sections`: IsGood from the level K2 alone (pi2 integral, surjective, Q2 reduced, U clopen,
  open stabilisers, invariant sections pulled back). So IsGood stays as defined; only the level K2 of the full
  model (compact open) needs the conditions. Remaining: (G5) open stabilisers from L7, (G6) invariant
  sections from normality + generic input, at the level D K2 of the full model.
- 16:00 UTC: (G5) PROVED, no input: Va3/SectionContinuity.lean `qU_isOpen_stab` (sections of U over q^-1 W
  have open stabilisers in K1): extend the section by zero across U^c (U clopen; sheaf objSupIsoProdEqLocus),
  apply L7 (exists_level_fixing_section) at the level K2 itself, transport the action from M to U
  (appLE_restrictHom; sections of U are those of M over U.iota''), stabiliser is a subgroup containing
  phi^-1(H_j). Needs: hlim (IsLimitOfAllLevels), affine transitions below K2, phi continuous on K1, U clopen.
  main 1ad18c6. Remaining for IsGood: (G6) K1-invariant sections pulled back.
- 16:25 UTC: (G6) INTERMEDIATE, marked as such: Va3/IsGoodFullModel.lean `isGood_fullModel` (standard axioms,
  main 971c226): IsGood rho phi U hU K1 K2 for a clopen phi-stable U of a full model M from
   hUc (U clopen), hlim (IsLimitOfAllLevels), hF (finite transitions), IsReduced (M/K2), hs (M -> M/K2
   surjective), hphic (phi continuous on K1, K1 profinite), and on each affine W of the image piece V:
   (N) Gamma(V,W) pi-torsion-free and integrally closed in Gamma(V,W)[1/pi]  [to derive: normal + flat level]
   (T) Gamma(U, q^-1 W) pi-torsion-free                                      [to derive: U flat over O]
   (Gen) elementwise generic statement: K1-invariant b => pi^m b pulled back [INPUT for now]
  Coordinator 11:08 note: replace (Gen) by geometric inputs (L1) generic fibre of M/K = Sh_K compatibly,
  (L2) generic fibre of U = image of Sh(G1) phi-equivariantly, (L6'') K-fixed sections of the generic fibre of
  the limit come from level K, + remark3215_generic_of_inputs. Bridge needed: generic fibre of integral objects
  as basicOpen pi (Gamma = localization on affines), identification with B.genericShimuraVariety (separate
  framework), reflex-field base change E(G2) -> E(G1). Planned order: (T),(N) from flat+normal first, then the
  bridge.

## 2026-12-26 16:50 UTC: IsGood from normal flat levels
- New: Va3/FlatTorsion.lean (eq_zero_of_pow_mul: flat over affine S, π regular ⇒ sections π-torsion-free; closed_away_of_isNormalScheme; isNormalScheme_opens; isReduced_of_isNormalScheme).
- New: isGood_fullModel_of_normal (Va3/IsGoodFullModel.lean, commit 5ee2e0f). Hypotheses: U clopen-closed, IsLimitOfAllLevels, finite transitions, S affine with regular π, [Flat f], [Flat (D K₂).structMor], level K₂ normal, proj surjective, ϕ continuous on K₁, and (Gen) elementwise. (N) and (T) no longer inputs. Axioms standard.
- Left: replace (Gen) by geometric inputs L1, L2, L6'' (coordinator note 11:08 UTC).

## 2026-12-26 ~18:00 UTC: 6.2.3 direction 1 — IsGood closed relative to generic-fibre inputs
New (all standard axioms):
- Va3/GenericFibreInvariants.lean: exists_pow_mul_of_generic ((Gen) elementwise from the generic-fibre quotient statement
  on V_eta = g^{-1} D(pi)); exists_app_of_openImmersion (transport of a quotient on sections T -> Z along open immersions
  T -> X, Z -> Y).
- Va3/IsGoodFullModel.lean: isGood_fullModel (INTERMEDIATE, elementwise Gen) -> isGood_fullModel_of_normal ((N),(T) from
  flat + normal) -> isGood_fullModel_of_generic -> isGood_fullModel_of_shimura. hF now only for transitions below K2.
- Va3/IsGoodFullPrimeToP.lean: isGood_of_shimura (for C : FullPrimeToPSourceConclusion over a DVR O),
  structure ShimuraGenericData, hgood_of_shimura, inducedFullModel_of_shimura (= Va3 6.2.3 dir. 1 with hgood replaced).
  Normality of M/K2 from smoothness via Bridge/StacksSmoothNormal (Stacks 056S, 0567).
- Va3/LevelTowerLimit names renamed (belowLevelCone, belowLevelDiagram) to avoid a clash with
  Conditional/LevelProjectionProEtale.levelCone.

### Full hypothesis list of 6.2.3 direction 1 (inducedFullModel_of_shimura)
| tag | hypothesis | status / source |
| C | full model of (G2,X2): FullPrimeToPSourceConclusion Γ T over a DVR O (Va3 3.2.3 for G2) | input (the ambient model) |
| phi | ϕ : Γ1 →* Γ continuous, hprop (preimages of compact opens compact) | group-theoretic, true for G1 ⊂ G2 closed |
| U | U clopen in M, stable under ϕ(Γ1) (hUc, hU) | geometric choice (closure of Sh(G1)) |
| base | base1 with ϕ(base1) ≤ H0, hbase' (comap of K2 ≤ H0 lies in base1) | group-theoretic |
| pi | π ∈ O regular (uniformiser) | trivial for a DVR |
| genericDense | healthy regular schemes have dense generic fibre | step-1 machinery (theorem for smooth class) |
| hsurj | U → Spec O surjective | input (U meets the special fibre; Va3 uses 3.3.2 / EP) |
| hdata (L6'') | Sh_{K1}(G1) is the quotient of Sh(G1) at infinite level on sections | Shimura variety input (De2) |
| hdata (L2) | open immersion Sh(G1)_inf → U onto ⊇ generic fibre of U, K1-equivariant | Shimura input (generic fibre of U = Sh(G1)) |
| hdata (L1+3.2.15) | open immersion Sh_{K1}(G1) → V ⊆ M/K2, compatible, image ⊇ generic fibre of V | 3.2.15 generic (remark3215_generic_of_inputs, inputs (A)-(F), SB) + L1 (generic fibre of M/K2 = Sh_{K2}(G2)) |
| hdata (levels) | for every K1 a K2 ≤ H0 with ϕ(K1) ≤ K2 | OPEN: fails for K1 with ϕ(K1) ⊄ H0; the repo's inducedSystem asks goodness at all K1. Fix: define levels above base1 as finite quotients of level K1 ∩ base1, or restrict FullPrimeToPSourceConclusion's tower to levels below base1. |
Proved, no longer inputs: hgood itself, hclosed, hsep, (N), (T), integrality of projections, open stabilisers, orbits, gluing.
Not yet linked in Lean: the identification of ShimuraGenericData.j with remark3214Hom (needs L1 as an iso between the
generic fibre of C.levels K2 and B.genericShimuraVariety G2 K2 base-changed to E(G1)); recorded as the next bridge.

## 2026-12-26 ~18:40 UTC: levels hypothesis fixed (coordinator note)
- Va3 3.2.3 (Va3_2003.tex l.1593-1631): the integral model is M with its G(A_f^p)-action; quotients M/H are used for
  every compact open H (2') "for any compact open H0, M/H0 quasi-projective"); only smoothness is asked below H0.
  So the repo's all-levels FullPrimeToPSourceConclusion is faithful, and the fix is on the hypothesis side.
- hdata now: for every K1 some K2 ⊇ ϕ(K1) with LevelRegular C K2 (M/K2 normal, flat, finite transitions below K2,
  surjective projection) and ShimuraGenericData. levelRegular_of_le proves LevelRegular for K2 <= H0. True for all
  K1: Deligne 1.15 gives K2 inside any compact open containing ϕ(K1) (our remark3215_generic_of_inputs takes K0 freely);
  for ϕ(K1) ⊄ H0, LevelRegular at K2 is a true input (M/K2 is a finite quotient of a smooth level). Commit a60a56e.
- Non-vacuity on the GL2 tower (ϕ = id, U = M): every row except ShimuraGenericData.hinv' (L6'') is satisfiable there
  (C, phi, U, base, pi, genericDense, hsurj as in InducedModularCheck; LevelRegular by levelRegular_of_le; take
  Tη := generic open of M, Z := generic open of M/K, hX, j inclusions, hcomm/hσ/hrange/hη by construction).
  hinv' then says: on the generic fibre, K-invariant sections of M over p^{-1}O come from M/K. Not in the repo for
  the modular tower (levelPresentation gives finite etale transitions, no Galois/invariant description).
  Route to prove it for ANY full model C at a LevelRegular level (would discharge L6'' for G2 and make the GL2 check
  complete): Q' := relative Spec over Q = M/K of the K-invariants of p_* O_M; M -> Q' is geometric (affine, integral,
  surjective, invariants pulled back by construction, open stabilisers by L7) hence categorical (isGeometric ->
  isFiniteLevelQuotient, proved); uniqueness of categorical quotients gives Q' = Q, i.e. invariants = O_Q.
  Missing piece: the relative Spec of a quasi-coherent sheaf of algebras (or gluing Spec of invariant rings over an
  affine cover of Q). Status: OPEN-6 (new).

## 2026-12-26 ~20:30 UTC: invariant quotients and the GL2 non-vacuity check
New (standard axioms):
- Va3/InvariantLocalization, Va3/InvariantQuotientScheme: scheme of invariants of an affine morphism (relative gluing,
  copied from Mathlib's Scheme.Hom.normalization); exists_app_of_isQuotient: a categorical quotient whose sections
  have finite orbits is a quotient on sections (OPEN-6 closed in this form).
- Va3/FiniteOrbits: open stabiliser in a compact group => finite orbit.
- Va3/IsGoodSections: qU_exists_app_of_isGood (goodness => invariant sections of U come from V).
- Generic quotient inputs now asked only on affine opens (hgen, hinv'); the proofs only use affine ones.
- Va3/ModularShimuraCheck: GL2 tower, ϕ = id, U = ⊤, K ≤ H0: modularShimuraGenericData (all fields built, hinv' from
  isGood_id), modular_isGood_of_shimura_uniformiser (isGood_of_shimura applied with π a uniformiser of Z_(p)).
  Commit bd2746c.
Row-by-row consistency shown by the GL2 instance (inducedFullModel_of_shimura's list):
| C, phi, U, base, hprop, hbase', genericDense, hsurj | yes (InducedModularCheck, unchanged) |
| pi regular | yes (exists_regular_uniformiser) |
| LevelRegular C K2 | yes for K2 <= H0 (levelRegular_of_le); NOT shown for K2 above H0 |
| ShimuraGenericData (L6'', L2, L1+3.2.15) | yes at every K <= H0 |
| hdata for all K1 | only for K1 <= H0: for K1 above H0 the required K2 ⊇ K1 is above H0, where LevelRegular is
  not proved for the GL2 tower. Route: LevelRegular at every level of any C from exists_app_of_isQuotient (M/K =
  invariants of M/K' for K' <= H0 normal in K): normal (invariants of normal), flat (torsion-free over a DVR), finite
  transitions (integral + finite type), surjective. Status: OPEN-7. |

## OPEN-7 CLOSED (2026-12-26, branch step0/lean-4.37-tauceti, commits 24c2071..d2a324b)
- `LevelRegular` restated: the fields normal + flat replaced by what the proofs use: `reduced` and
  `piNormal` (no π-torsion and integrally closed in the localization at π, on affine opens, for every
  regular π). Below H₀ it still follows from smooth ⇒ normal + flat (`levelRegular_of_le`).
- `levelRegular_of_finite` (Va3/LevelRegularAll.lean): if ALL transitions of the full model are
  finite (Va3 3.2.3 2): M/H' is the quotient of M/H by the finite group H'/H), then EVERY level,
  also above H₀, is regular. Route: open stabilisers ⇒ finite orbits ⇒ affine sections of M/K =
  K-invariant sections of M (categorical quotient = invariant scheme); π-normality by comparison with
  the smooth level K ∩ H₀ (ring lemma `closed_of_factor`); reduced and surjective because the transition
  M/(K∩H₀) → M/K is injective on affine sections (scheme-theoretically dominant) and finite.
- New hypothesis of the general statements: `hfin : ∀ H ≤ H', IsFinite (transition)`. It is NOT a
  field of FullPrimeToPSourceConclusion (which records smoothness only below H₀); it is what
  Va3 3.2.3 2) implies. `hgood_of_shimura_finite`, `inducedFullModel_of_shimura_finite`: 6.2.3 dir. 1
  with only the generic-fibre data (L1, L2, L6'') and hfin; no LevelRegular input.
- `isFinite_transition_of_isAffine` (Va3/FiniteTransitionsAffine.lean): hfin holds when M and all
  levels are affine and the levels are locally of finite type over O (finite orbits ⇒ integral over
  invariants; integral sandwich; finite = integral + finite type).
- GL2 (Va3/ModularShimuraCheckAll.lean): `modular_isFinite_transition`, `modular_levelRegular` (every
  K), `modularShimuraGenericDataAll` (every K), `modularInducedFullModelOfShimura`: all hypotheses of
  `inducedFullModel_of_shimura_finite` hold together on the GL2 tower (ϕ = id, U = ⊤), at all K₁.
- Axioms standard (propext, Classical.choice, Quot.sound) for all of these.

### Updated row table (non-vacuity by the GL2 instance)
| row | status |
|---|---|
| hfin (all transitions finite) | input of the general theorem; proved for GL2 |
| LevelRegular at K₂ | no longer an input (derived from hfin) |
| ShimuraGenericData (L1, L2, L6'') | input; constructed for GL2 at every K₁ |
| remaining hypotheses of inducedFullModel' | proved for GL2 |
Open in step 5: OPEN-1, OPEN-2, OPEN-5, transfer item 6, 3.4.1 remainder.

## 2026-12-26 12:45 UTC: plan for the bridge ShimuraGenericData <- 3.2.15 generic (coordinator order (1))
Order kept as the coordinator suggested; 3.4.1 needs the normal-model notion of step 6 and an excellence
input, so it stays after (1) and (2).
- B1 (L6'' from the tower): if the generic G1-tower is a FiniteLevelSystem with limit T_eta and finite (affine)
  transitions, then sections of T_eta over q'^{-1}P fixed by K1 come from P (exists_app_of_isQuotient + open
  stabilisers). Generalise proj_isOpen_stab / proj_finite_orbits from C to any FiniteLevelSystem with a limit.
  Then ShimuraGenericData.ofTower: L6'' is no longer an input, only "Sh(G1) = lim Sh_K(G1), finite transitions".
- B2 (j, h_eta from 3.2.15 generic + L1): L1 = iso of the generic fibre of C.levels K with Sh_K(G2) over E,
  compatible with level change and Hecke action (stated as in [De2 5.4], input). With remark3215_generic_of_inputs
  (image of Sh_{K1}(G1) open and closed in Sh_K(G2)_{E1}) build j : Sh_{K1}(G1) -> V open immersion, hcomm, h_eta.
- B3 (L2 from L1 at infinite level + the definition of U as the closure piece): hX, h_sigma, hrange.
- Base field: O = O_(v1) of E(G1); the G2-model base-changed to O (Va3 6.2.3 setting). Record if this needs a
  separate base-change statement for C.
- 13:05 UTC B1 DONE (a1d093e, standard axioms expected; full build running): Va3/TowerInvariants.lean
  `exists_app_of_invariant` (limit of a FiniteLevelSystem with finite transitions: K-invariant sections over the
  preimage of an affine open of M/K come from M/K), Va3/ShimuraGenericTower.lean `ShimuraGenericData.ofTower`
  (L6'' is no longer an input; it follows from Sh(G1) = lim Sh_K(G1) with finite transitions).
- B2/B3 framework gap (found by reading Va3/ShimuraTowerBoundary.lean): the boundary has only finite-level
  Sh_H(G,X) for FULL adelic levels H ⊆ G(A_f) (FiniteAdelicLevel), with level changes, base point, complex
  uniformization; it has NO infinite-level Sh(G,X), NO G(A_f^p)-action and NO limit property. C (FullPrimeToPSource-
  Conclusion) uses abstract prime-to-p levels (CompactOpenSubgroup Γ). To derive j, hη (B2) and hX, hσ, hrange (B3)
  from remark3215_generic_of_inputs one needs, as stated inputs ([De2 2.1, 2.7, 5.4]):
  (T1) a level map K ↦ H_p × K from CompactOpenSubgroup Γ to FiniteAdelicLevel G (fixed hyperspecial H_p), monotone;
  (T2) the infinite-level generic Shimura variety Sh(G,X)/H_p with its Γ-action as a FiniteLevelSystem whose levels
       are the boundary's Sh_{H_p×K}, limit property, finite transitions;
  (T3) L1: for the G2 model, an iso of the generic fibre of C over E(G1) with Sh(G2)/H_p,E(G1), Γ-equivariant, and
       compatible with the level isos (generic fibre of C.levels K ≅ Sh_{H_p×K}(G2)_{E(G1)}).
  With (T1)-(T3), B2/B3 are formal (gluing of the open-closed image of 3.2.15 generic through the isos). Not started:
  it fixes the shape of the boundary for step 6 as well, so it is a design choice; recorded.
- 15:25 UTC: Va3/ShimuraPrimeToPTower.lean `PrimeToPShimuraTower` (T1, T2; cac3270) and
  Va3/ShimuraGenericTower.lean `ShimuraGenericData.ofTowerGeneric`: hrange and hη are now DERIVED from
  (L2-gen) hX covers the generic fibre of U and (L1-gen) j lands in the generic fibre of V (plus surjectivity
  of M → M/K₂, which LevelRegular/hfin gives). Remaining inputs of the generic data: the tower of G₁ (T2),
  hX with hσ (L2), j with hcomm (L1).
- Non-vacuity of PrimeToPShimuraTower on GL2: NOT checkable now. The repo has a GL2 ModelGeometryBoundary
  (Vasiu/StandardModularFixedModelBoundary.lean `modularModelGeometryBoundary`) but no GL2 ShimuraTowerBoundary
  (hodge domains, level changes, complex uniformization of modular curves are not built). Fields not checked on
  GL2: all of T1, T2 (levelIso, levelIso_over, levelIso_transition, isLimit, transition_finite). The analogous
  facts for the integral GL2 tower ARE proved (modular_isFinite_transition, modularFullTower_isLimitOfLevels).
- Next (B2/B3 derivation of j and L2): fields to add, as inputs with sources:
  (T3) [De2 2.7, 5.4]: the generic fibre of the full model C of (G₂,X₂) over O_(v₁) is the base change of the
       prime-to-p tower of G₂ along Frac O_(v₁) ← Frac O_(v₂), Γ₂-equivariantly, compatibly with the levels;
  (T4) [De2 5.4, Va3 2.4]: the infinite-level functoriality map Sh(G₁)/H_p,1 → Sh(G₂)/H_p,2 ×_{E₂} E₁,
       ϕ-equivariant, compatible at each level with finiteMapFunctoriality (remark3214Hom).
  Then: j := 3.2.15-generic open-closed immersion at level K₂ composed with the (T3) level iso and the open
  immersion of the generic fibre (genericInclusion is open for a DVR); L2 := (T4) composed with (T3), with U
  defined as the closure of its image (Va3 6.2.3).
- 16:05 UTC (cdd76c2, standard axioms): `ShimuraGenericData.ofTowerOpen`: j is DERIVED as the lift through V
  of an open immersion g : Sh_{K₁}(G₁) → (M/K₂)_E (L1 with 3.2.15 generic); hcomm from hg (level compatibility
  of g with hX); hjη from Va3/GenericLocus.lean `range_genericInclusion_le_basicOpen` (generic point in D(π),
  π ≠ 0). Inputs of the generic data now: the G₁ tower (T2), hX with hσ and hXη (L2), g open immersion with
  hV (image in V) and hg (L1 + 3.2.15). Next: build g from remark3215_generic_of_inputs and the (T3) level
  iso, and hX from (T4) + (T3).
- 16:15 UTC FINDING (level matching for g): remark3215_generic_of_inputs finds its level K inside the family of
  exists_levelFamily (Va3/Remark3214Levels.lean): ALL compact opens between φ(H₁) and K₀, whose infimum is φ(H₁).
  The generic data need K = H_{2,p} × K₂ (prime-to-p level of C). Restricting the family to levels H_{2,p} × K₂
  gives infimum H_{2,p} × φ(K₁), not φ(H_{1,p} × K₁). So 3.2.14/3.2.15 must be restated for the prime-to-p
  family, with the p-adic hypothesis of Va3 3.4.1.1 / 3.2.14: f(G₁(ℚ_p)) ∩ H_{2,p} = f(H_{1,p}) (then the closed
  embedding statement at the infimum is the same, since G₁(ℚ)-orbits only see f⁻¹ of the level). Plan:
  (a) generalise exists_levelFamily to a family with fixed p-part and the infimum H_{2,p} × φ(K₁);
  (b) restate Deligne's step (injectivity on points) for that infimum under f⁻¹(H_{2,p}) = H_{1,p};
  (c) then g := levelIso ≫ remark3214Hom ≫ (T3 iso)⁻¹ at a level of the form H_{2,p} × K₂.
- 16:40 UTC (a) DONE: Va3/PrimeToPLevelFamily.lean `exists_primeToPLevelFamily` (abstract prime-to-p groups,
  family with ϕ⁻¹K₂ = K₁, directed, infimum ϕ(K₁)).
- (b) analysed: Va3/AdelicDoubleQuotientInjectivity.lean uses hinf (⨅ = Φ(H₁)) at l.110 to put
  k = (r₂γ Φg)⁻¹ Φh into Φ(H₁), and only then gets γ ∈ G₁(ℚ) (exists_pointsMap_eq_of_mapAlg). For the prime-to-p
  family (⨅ = H_{2,p} × ϕ(K₁)) the same proof works if split by places: (i) the prime-to-p component of r₂γ is in
  Φ(G₁(𝔸_f^p)), so γ ∈ G₁(ℚ) by exists_pointsMap_eq_of_mapAlg for the injective ℚ → 𝔸_f^p; (ii) then
  k_p ∈ H_{2,p} ∩ Φ(G₁(ℚ_p)) = Φ(H_{1,p}) by the p-adic hypothesis f⁻¹(H_{2,p}) = H_{1,p}. Needs the product
  decomposition G(𝔸_f) = G(ℚ_p) × G(𝔸_f^p) on points in the AffineGroupHopf framework (check
  Concrete/AdelicLevel.lean PAdicLevel / away-from-p points) — next item.
- 16:50 UTC (b) precise plan: generalise `adelicDoubleQuotientMapOfHom_eq_of_forall`
  (Va3/AdelicDoubleQuotientInjectivity.lean) by replacing hinf (⨅𝒦 = Φ(H₁)) with
  (h1) (⨅𝒦).comap Φ = H₁ and (h2) res^p(⨅𝒦) ⊆ range Φ^p (res^p = mapAlg rationalFiniteAdeleAwayRestrictionAlgHom,
  Concrete/AdelicLevel.lean awayRestriction). Proof: k ∈ ⨅𝒦 as now; res^p(r₂γ) ∈ range Φ^p by (h2) and
  naturality of pointsMap with mapAlg; γ = Φ(γ₁) by exists_pointsMap_eq_of_mapAlg for ℚ → 𝔸_f^p; then
  k = Φ((r₁γ₁ g)⁻¹h) ∈ ⨅𝒦 gives (r₁γ₁ g)⁻¹h ∈ H₁ by (h1). Old hinf ⇒ (h1),(h2) (Φ injective), so the old
  theorem stays as a corollary. For the prime-to-p family: (h1) from comap of each level = H_{1,p} × K₁ (needs
  f⁻¹(H_{2,p}) = H_{1,p}), (h2) from the prime-to-p infimum ϕ(K₁) (exists_primeToPLevelFamily).
- 17:05 UTC (b) DONE (d19a2db, standard axioms): Va3/AdelicDoubleQuotientInjectivityAway.lean
  `adelicDoubleQuotientMapOfHom_eq_of_forall_away`: hinf replaced by (h1) φ⁻¹(⨅𝒦) = H₁ and (h2) ρ(⨅𝒦) ⊆ φ(G₁(A'))
  for ρ : 𝔸_f → A' with ℚ ↪ A'. Next: thread it through exists_closedImmersion_remark3214Hom (Remark3214Tower)
  and remark3215_generic_of_inputs as `_away` variants, then (c).
- 17:25 UTC: Va3/Remark3214TowerAway.lean `exists_closedImmersion_remark3214Hom_away` and
  Va3/Remark3215GenericFamily.lean `remark3215_generic_of_family` (standard axioms): 3.2.14 / 3.2.15 generic for
  a GIVEN family 𝒦 with (h1), (h2); the level found is a member of the family. main 2c293fb (full build 37,837).
  Next (c): with P₂ : PrimeToPShimuraTower and the prime-to-p family 𝒦' of exists_primeToPLevelFamily, take
  𝒦 i := P₂.level (𝒦' i); prove (h1), (h2) from a product form of the level maps (new fields:
  P.level K = H_p × K, i.e. comap along f and restriction away from p), then g := P₁.levelIso ≫ remark3214Hom ≫
  (T3)⁻¹ and ShimuraGenericData.ofTowerOpen.
- 17:55 UTC (c, first half) DONE (ed94a26, standard axioms): Va3/PrimeToPLevelLink.lean `PrimeToPLevelLink` (product
  form H_p × K of the levels: ρ : 𝔸_f → A', ι₁, ι₂, res_mem, comap_level with the p-adic hypothesis), `comap_iInf`
  (h1), `mapAlg_mem_range` (h2), `remark3215_generic_primeToP`: at prime-to-p levels, ∃ K₂ ⊆ K₀ with ϕ⁻¹K₂ = K₁ where
  Sh_{H_{1,p}×K₁}(G₁) → Sh_{H_{2,p}×K₂}(G₂)_{E₁} is an open and closed immersion, from (A)–(F).
  Next (c, second half): T3 iso for C at level K₂ and g := P₁.levelIso ≫ remark3214Hom ≫ T3⁻¹; then
  ShimuraGenericData.ofTowerOpen (needs hV and hg: the infinite-level map hX = (T4) and U ⊇ its image).
- 18:20 UTC (3f8e946, standard axioms): Va3/GenericFibreLink.lean `GenericFibreLink` (T3: generic fibre of C.levels K ≅
  Sh_{H_{2,p}×K}(G₂) ×_{E₂} E₁, over E₁), `levelMap` (P₁.levelIso ≫ remark3214Hom ≫ T3⁻¹) and
  `isOpenImmersion_levelMap`. With remark3215_generic_primeToP this is the open immersion g of ofTowerOpen at a
  prime-to-p level K₂ with ϕ⁻¹K₂ = K₁. Still inputs for the generic data: hX : Sh(G₁) → U open immersion with hσ
  and hXη (L2: U_E is the image of Sh(G₁), from (T4) and the choice of U as the closure piece), and the two
  compatibilities hV (image of g in V) and hg (g ∘ proj = proj ∘ hX), which follow from (T4) being compatible
  with the levels. (T4) itself (infinite-level functoriality) is the next structure to state.
- 18:45 UTC (b8ffd18, standard axioms): Va3/ShimuraGenericFromTowers.lean `ShimuraGenericData.ofTowers`: the generic
  data from (T2) the G₁ tower, (T4) ψ : Sh(G₁)/H_{1,p} → M open immersion, ϕ-equivariant, image in U and containing
  U's generic fibre, and g with (D₁ K₁).proj ≫ g ≫ proj = ψ ≫ proj. hX, j, hσ, hrange, hη, hcomm, hV all DERIVED.
  Remaining inputs on this route: (T1)-(T4) themselves, 3.2.15 inputs (A)-(F), surjectivity of the G₁ level
  projections. Bridge from GenericFibreLink.levelMap to hg: needs (T4) compatible with (T3) and the level isos;
  state as one more field when assembling 6.2.3 direction 1 end-to-end (next).

## 2026-12-26 19:05 UTC: OPEN-8 — U clopen at infinite level is false in general (coordinator's argument, checked)
- Argument (checked, correct): M is quasi-compact and lim M/K; a clopen U equals π_K^{-1}(V) for some compact open K
  (exists_level_preimage_eq), so U is K-stable. Standing consistency test (must hold on paper for every hypothesis):
  G₂ = G₁ × G_m, X₂ = X₁ × {trivial h}, φ = (id, 1), H_{2,p} = H_{1,p} × ℤ_p^×. Same derived group, same reflex field.
  Sh(G_m, triv) = ℚ^× \ 𝔸_f^× is profinite (ℚ^× is discrete in 𝔸_f^×), Sh(G₂)/H_{2,p} = Sh(G₁)/H_{1,p} × S with
  S = (Ẑ^p)^×/{±1} infinite profinite. The image of Sh(G₁) is Sh(G₁) × {1}: closed, NOT open. So no clopen U with
  U_η = image of Sh(G₁), and ψ (T4) is a closed immersion, not open.
- Va3 3.2.15 text (Va3_2003.tex l.2012-2016) says literally "M is an open closed subscheme of M₁ and for every compact
  open H₀ of G(𝔸_f^p), M/H₀ is open closed in M₁/H₀". In the test example both are false as written (M₁/H₀ with H₀
  not open in G₁(𝔸_f^p) is M/H₀ × S). What is true: Sh_{K₁}(G₁) → Sh_{K₂}(G₂) open and closed for small K₂ with
  φ⁻¹K₂ = K₁ (proved: remark3215_generic_primeToP). The paper's claim is correct only at finite levels in this form.
- Status: 6.2.3 direction 1 OPEN again. The clopen theorems stay as conditional statements (correct, but their
  hypothesis hUc + U open fails in the test example, so they do not apply to it).
- Repair plan (coordinator's, adopted): (R1) finite levels: V_{K₁} := clopen piece of M/K₂ with generic fibre the image
  of Sh_{K₁}(G₁), φ⁻¹K₂ = K₁; smooth/normal/flat pass to V (open in M/K₂). (R2) U := lim V_{K₁} = ⋂ π_{K₂}^{-1}(V),
  a closed subscheme stable under φ(G₁(𝔸_f^p)); replace hUc/U open by "U is this limit"; T4: ψ closed immersion,
  compatible with the level isos, image = U_η; hX from Sh(G₁) ≅ U_η. (R3) EP for closed U: extend to M, then land
  in U (U closed, generic fibre dense in a reduced test scheme). (R4) find where openness of U is used in
  isGeometric / IsGood (integral, surjective, injective sections, open stabilisers, invariant sections); flatness and
  π-normality of U from the levels V_{K₁}.
- 19:15 UTC repair scoping: the induced machinery (Conditional/Va3InducedLevel, Va3InducedQuotientVia, Va3ClopenQuotient,
  Va3InducedFullModel, Va3InducedLevelSystem, Va3InducedTransferData; Va3/IsGeometricInduced, IsGoodFullModel,
  SectionContinuity: ~1,500 lines) is built on U : M.Opens and the clopen decomposition Q = V ⨿ V' (coprod) of each
  level. A closed U needs a new design, not a patch. Proposed design (to confirm while writing):
  (D1) build the Γ₁ model as M' := lim_{K₁} V_{K₁} of finite-level clopen pieces (Mathlib: limits of cofiltered
       diagrams with affine transitions), not as a subscheme of M; M' → M is then a closed immersion (limit of
       closed immersions V_{K₁} ↪ M/K₂ base-changed) and the old clopen results apply levelwise to V_{K₁} ⊆ M/K₂.
  (D2) needs K₂(K₁) chosen monotonically with the open-closed property at all smaller levels of the family: check
       whether exists_closedImmersion_remark3214Hom gives "for all sufficiently small" (eventual) or only one level;
       if only one, strengthen (Deligne's argument is eventual: the relating sets stabilise).
  (D3) the Γ₁-action on M' and M'/K₁ ≅ V_{K₁} as categorical quotients: from the finite-level IsGood statements
       (V_{K₁} is the quotient of V_{K₁'} by K₁/K₁' for K₁' normal in K₁), reusing InvariantQuotientScheme.
  (D4) EP for M': extend to M then land in M' (closed, generic fibre dense in reduced test schemes); smooth below H₀
       from V open in M/K₂.
  Next session starts with (D2), then (D1).
- 19:25 UTC (D2) resolved on paper: no "eventual" lemma is needed. remark3215_generic_primeToP takes K₀ as a parameter
  and returns K₂ ≤ K₀, so for K₁' ≤ K₁ one can take K₀ := K₂(K₁) ∩ (any other bound). Index the G₁ tower by pairs
  (K₁, K₂) with φ⁻¹K₂ = K₁ and the open-closed property (directed: intersect K₁'s, then apply with K₀ := K₂ ∩ K₂').
  Independence of K₂: for (K₁, K₂') ≤ (K₁, K₂) the transition M/K₂' → M/K₂ restricts to V' → V, finite, iso on
  generic fibres (both Sh_{K₁}(G₁)), V normal flat ⇒ iso (Foundations/IntegralBirationalScheme
  isIso_of_isIntegralHom). So V_{K₁} is well defined up to canonical iso and the levels of the G₁ model can be
  indexed by K₁ with a chosen K₂(K₁).
- 19:35 UTC (R1) tool found: Conditional/Va3ComponentNormalization.lean `NormalFlatGenericClopenExtensionTheorem`
  (proved from inputs in Va3NormalFlatClopenExtensionFromInputs): a decomposition of the generic fibre of a healthy
  regular Y as a coproduct extends to a clopen cover of Y. With the open and closed g : Sh_{K₁}(G₁) → (M/K₂)_E,
  (M/K₂)_E = image(g) ⨿ complement, so V_{K₁} := the extended open of the image piece (K₂ ≤ H₀, smooth level).
- 16:25 UTC repair, Lean design fixed (supersedes D1's "limit" wording; Mathlib has no existence of limits of
  schemes with affine transitions, only API in AffineTransitionLimit):
  (A1) for a directed family of clopen W_i of X: X' := (⨆ ker W_i.ι).subscheme (Mathlib IdealSheafData, sup is
       pointwise on affine opens); g : Z ⟶ X factors through X' iff range g ⊆ W_i for all i
       (IsClosedImmersion.lift, ker_subschemeι).
  (A2) X π-torsion-free on affines ⇒ X' too (directed sup of ideals = union; each W_i a direct factor).
  (A3) the Γ₁-action restricts when the family is ϕ(Γ₁)-stable.
  (B)  apply with X = M, W = π_{K₂}^{-1}(V_{K₁,K₂}) over admissible pairs; levels V_{K₁}; q : M' → V_{K₁}
       IsGeometric: integral (closed in M, π integral), surjective (closed image ⊇ generic fibre, V flat),
       sections injective (reduced), open stabilisers (closed immersion: sections are quotients of M's, which
       come from finite levels), invariant sections (generic: M'_η ≅ Sh(G₁)/H_{1,p}, then π-normality of V).
- 16:55 UTC repair design v2 (done so far: ClopenInterSubscheme (inter W, lift, toW, flat_inter over a Dedekind
  base), ClopenInterAction (interAction), Foundations/GenericClopenExtension (exists_isClopen_preimage_eq)).
  Levels for EVERY K₁ (also above φ⁻¹(H₀)): Q_{K₁} := invQuot (Va3/InvariantQuotientScheme, relative Spec of the
  invariants) of M' → M/K₂ for a chosen K₂ ⊇ φ(K₁). IsGeometric holds by construction (invariant, integral,
  surjective from integral + injective sections, open stabilisers from finite levels of M, invariant sections
  by definition), so IsFiniteLevelQuotient via isGoodOfGeometric machinery. No input needed above φ⁻¹(H₀).
  Admissible pairs (K₁ = φ⁻¹K₂, K₂ ≤ H₀, generic open+closed g): Q_{K₁} ≅ V(K₂) (needed for smoothTower and the
  uniqueness half of isLimitOfLevels) from G6 at finite level: invariant section on M' comes from an admissible
  V'' (sections of M come from levels), is K₁/K₁''-invariant there (injective sections), descends generically
  through Sh_{K₁''}(G₁) → Sh_{K₁}(G₁) (P₁ tower: exists_app_of_invariant), then π-normality of V and flatness.
  Topology: R := range ψ; V(K₂) := clopen with V ∩ generic = π_{K₂}(R) (= range of g, by hT4 + surjective P₁
  projections); W(K₂) := π_{K₂}⁻¹V(K₂); monotone, directed (remark3215 with smaller K₀), stable under φ(Γ₁) via
  heckeTranslate (Conditional/FiniteLevelHeckeTranslations) and equivariance of ψ.
  ψ is no longer assumed open; its generic identification with M'_η is not needed for this direction
  (genericIso := refl as before).
- 17:15 UTC OPEN-9 (coordinator audit, adopted): Va3 6.2.3 concludes that Sh_{H_{1,p}}(G₁,X₁) has an integral
  canonical model, so direction 1 must also prove M'_η ≅ Sh(G₁)/H_{1,p}, Γ₁-equivariantly and compatibly with the
  levels. The construction may keep genericIso := refl, but a separate theorem is required before direction 1
  is called done. Route: ψ factors through M' (lift, range ψ ⊆ every W); at admissible pairs
  Sh_{K₁}(G₁) → V(K₂)_η is an iso; take limits (P₁.isLimit on one side, isLimitOfLevels of M' on the other).
  The older clopen version (Conditional/Va3InducedFullModel.inducedFullModel, generic := genericFibre,
  genericIso := Iso.refl) has the same gap: it never identified U_η with Sh(G₁)/H_{1,p} inside the theorem.
- 17:45 UTC done: Foundations/GenericClopenIdempotent.isClopen_closure_of_piNormal (π-normal + torsion-free +
  generic part dense on affines: closure of a clopen piece of D(π) is clopen and meets D(π) in it; proof by
  idempotents of Γ(V)[1/π]). This works at EVERY level of a full model with finite transitions (OPEN-7 gives
  π-normality and reducedness at all levels), so levels for all K₁ can be V(K₂) at a generically admissible K₂
  (remark3215 at K₁, as hdata_of_towers already assumes for every K₁); invQuot is not needed. Va3/ClosedPieceFamily:
  Vset/Wset, Wset_mono, Wset_translate (Hecke), directed_W, stable_W (given cofinal admissible levels).
  Next: (B1) the model M' := inter (W D R) with interAction; (B2) at each admissible K₂ with K₁ = φ⁻¹K₂,
  q : M' → V(K₂) is geometric (G1-G5 as before, G6 via the generic identification OPEN-9 and π-normality).
- 18:55 UTC done: Va3/ClosedPieceModel (Inputs: finite transitions, uniformizer, ϕ continuous+proper, (I2)
  GenericLevelEmbedding at every K₁ below any K₀, surjective generic projections, equivariance, liesOver,
  isLimit + finite transitions of N; admissible_of_embedding, cofinal, model/incl/action/flat/lift) and
  Va3/ClosedPieceGeneric: OPEN-9 iso genericIso : (generic fibre of the closed piece) ≅ N (θ via N's limit,
  liftη; standard axioms). Equivariance/level-compatibility of genericIso still to state.
  Next: levels q_{K₁} : M' → V(K₂(K₁)) and IsFiniteLevelQuotient via GeometricLevelQuotient.
- 20:10 UTC done: Va3/ClosedPieceLevel + ClosedPieceQuotient: for EVERY compact open K₁ of Γ₁ (no input above
  φ⁻¹(H₀)), q K₁ : 𝓜 ⟶ V K₁ is IsFiniteLevelQuotient (isFiniteLevelQuotient_q, standard axioms); levels :
  FiniteLevelSystem (action I). The invariant-sections step uses the generic tower via OPEN-9 (lift is an open
  immersion), exists_app_of_openImmersion, exists_pow_mul_of_generic, π-normality of the level (OPEN-7) and
  flatness of 𝓜. Next: isLimitOfLevels, smoothTower (levels ≤ φ⁻¹(H₀)), levelPresentation, core (surjective,
  quasi-compact, EP), generic action and equivariance of genericIso, then the FullPrimeToPSourceConclusion.

## 2026-12-26 22:05 UTC: 6.2.3 direction 1 rebuilt on the closed piece (OPEN-8 repaired)
Commit b19902e, file Va3/ClosedPieceFullModel.lean, `closedPieceFullModel`, standard axioms.
Pieces: ClopenInterSubscheme (closed subscheme ⋂ W, flat over a Dedekind base), ClosedPieceModel
(Inputs, family, action, flat), ClosedPieceGeneric (OPEN-9: genericIso : 𝓜_L ≅ N),
ClosedPieceLevel/Quotient (q E : 𝓜 → V E is the quotient by K₁ for EVERY embedding E, all K₁),
ClosedPieceTower (limit of levels; transitions = restrictions of those of C up to iso; smooth tower
below base₁), ClopenInterExtension (EP for ⋂ of clopens), ClosedPieceFullModel (assembly,
equivariance of genericIso).
`emb` now picks the embedded level below H₀ whenever ϕ(K₁) ≤ H₀ (`emb_le`).

### Hypothesis table of `closedPieceFullModel`
| input | content | source | holds in G₁×G_m test (on paper) |
|---|---|---|---|
| C | full model of (G₂,X₂) (FullPrimeToPSourceConclusion) | Va3 3.2.3 for G₂ | yes (product of model of G₁ with the constant tower S) |
| I.finite | transitions of C finite | Va3 3.2.3 2) | yes |
| I.ϖ, irreducible | uniformizer of O | — | yes |
| I.continuous, I.proper | ϕ continuous, ϕ⁻¹(compact open) compact | (G₁→G₂ closed embedding) | yes |
| I.embed (I2) | ∀K₁, ∀K₀⊇ϕ(K₁), ∃K₂≤K₀, ϕ⁻¹K₂=K₁ and Sh_{K₁}(G₁)→(C/K₂)_L open immersion, closed range, compatible with ψ | Va3 3.2.14 + 3.2.15 (finite-level, proved relative to (A)-(F) as remark3215_generic_primeToP) | yes: K₂=K₁×K′ by the tube lemma, Sh_{K₂}(G₂)=Sh_{K₁}(G₁)×(finite set), component {1} |
| I.surj, I.isLimit, I.finite₁ | N=Sh(G₁)/H_{1,p} is the limit of its levels, finite surjective transitions | T2 [De2 2.7] | yes |
| I.equivariant, I.liesOver | ψ : N → C.model is ϕ-equivariant over L | T4 | yes |
| I.bound | ϕ(K₁) lies in some level | trivial (ϕ continuous) | yes |
| base₁, hbase | ϕ(base₁) ≤ H₀ | choice (base₁ := ϕ⁻¹H₀) | yes |
| genericDense | generic fibre of a healthy regular test scheme is dense | Va3 3.2.1 (flat over O) | yes |
| hsurj | 𝓜 → Spec O surjective | part of "faithfully flat" in 3.2.3; not argued in 6.2.3 | yes (𝓜 is the model of G₁) |
| [TotallyDisconnectedSpace Γ₁] | G₁(𝔸_f^{(p)}) totally disconnected | — | yes |
No hypothesis asks 𝓜 to be open in C.model, so the OPEN-8 obstruction does not arise.
Open after this: (a) state level compatibility of genericIso as a theorem (jV identifies
Sh_{K₁}(G₁) with the generic part of V K₁; proj_jV is the square); (b) GL2 instance of `Inputs`;
(c) derive hsurj or keep it named; (d) bridge from the Shimura inputs (A)-(F) to I.embed.
- 22:40 UTC: full build of b19902e green (37,879 jobs); main = 37ffe53 (read back from GitHub).
- 22:55 UTC: Va3/ClosedPieceFromTowers.lean (e6a73ef, standard axioms): `embed_of_towers` gives (I2) below
  every K₀ ⊇ ϕ(K₁) from remark3215_generic_primeToP at K₀ ⊓ K₀(K₁) (inputs (A)-(F) restrict by
  level_mono / adelicRelating_mono), (T3) GenericFibreLink and (T4) hT4; levelMap is a closed immersion
  (iso ∘ remark3214Hom ∘ iso). `inputsOfTowers`, `lemma623Direction1` = closedPieceFullModel of these.
  ψ need not be an open immersion any more and no U is given. Extra named inputs over hdata_of_towers:
  finiteness of C's transitions, a uniformizer, ϕ⁻¹(compact open) compact, ψ over the generic point.
- 23:30 UTC (standard axioms, all pushed):
  * ae60a49 ClosedPieceLevelCompat: genericIso_level (𝓜_L ≅ N compatible with q K₁ and jV), range_jV
    (jV onto the generic part of V K₁); 0f6e7fd levelGenericIso (generic fibre of V K₁ ≅ Sh_{K₁}(G₁)) and
    levelGenericIso_over (over L), j_struct. OPEN-9 is now CLOSED (iso, equivariance, levels).
  * 4ceb0bb ClosedPieceICM.existsICM_of_closedPiece: ExistsICM B Q₁ from a full model C of (G₂,X₂) OVER
    O_(v₁), the tower P₁ of Q₁ with P₁.level K = H₁ × K, and Inputs. Transfer item 6 = this + OPEN-10.
  * ClosedPieceRemark3215.remark3215_integral: finite-level integral part of 3.2.15 (𝓜/K₁ open and closed
    in C/K₂ for some K₂ ≤ K₀ with ϕ⁻¹K₂ = K₁).
- OPEN-10 (new): base change of a full prime-to-p model along the étale map O_(v₂) → O_(v₁) [Mi3 4.7]
  (EP, levels as quotients, smooth tower, limit), needed to feed ExistsICM B Q₂ into existsICM_of_closedPiece.
  Not in the repo; Stacks/Mathlib have flat base change of schemes but not of categorical quotients.
- GL2 Lean instance of `Inputs` (ϕ = id): NOT done. Missing: a generic tower (FiniteLevelSystem on the
  generic fibre of the GL2 full model), i.e. that the level projections restricted to the generic fibre
  are quotients. Route: GeometricLevelQuotient conditions are local on the target, so they restrict to
  the generic open once they hold for the GL2 levels (invariant sections via qU_exists_app_of_isGood +
  isGood_id). Recorded; the on-paper G₁ × G_m check covers consistency of every hypothesis meanwhile.
- 2026-12-27 ~00:40 UTC GL2 NON-VACUITY DONE (c8fe8d4, standard axioms):
  * Va3/QuotientRestrictOpen: a geometric level quotient restricted to the preimage of an open D
    (reduced) is a level quotient (sections transported along U.ι.appLE, equivariant, r_app).
  * Va3/QuotientSurjective: a quasi-compact level quotient has dense image (descend toImage).
  * Va3/SelfInputs: for ANY full model C with finite transitions, ϕ = id, N = generic fibre,
    DN K = generic part of C/K, embedding K₂ = K₁: `selfInputs`, and the closed piece is all of C
    (Vset = univ by flat density + surjective projections) so `surjective_structureMorphism`;
    `selfFullModel` = closedPieceFullModel with every hypothesis but genericDense proved.
  * Va3/RestrictToBase: C with the acting group cut down to H₀; all transitions finite.
  * Va3/ModularClosedPieceCheck.modularClosedPieceFullModel: the GL2 tower (p ≥ 5, smooth test
    class), every hypothesis proved (genericDense from smoothness). Direction 1 of 6.2.3 is non-vacuous.
  6.2.3 direction 1 is DONE relative to the stated Shimura inputs; transfer item 6 waits on OPEN-10.

## 2026-12-27 ~01:00 UTC: OPEN-10 plan — base change of a full model along O → O' (étale, Cartesian)
Target: `FullPrimeToPSourceConclusion.baseChange C B : FullPrimeToPSourceConclusion Γ T'` for
B : ArithmeticBaseMap O O' étale with IsCartesian B (K' = O' ⊗ K), test classes related by
HealthyRegularBaseChangeTheorem, C with finite transitions. Then ExistsICM B Q₂ over O_(v₂) gives a full
model of (G₂,X₂) over O_(v₁), and existsICM_of_closedPiece gives ExistsICM B Q₁ (transfer item 6).
Existing in the repo (Conditional/ICMBaseChangeCore, ICMBaseChangeHecke, ICMExtensionPropertyBaseChange):
model/structure/generic fibre/generic iso base change, flat/surjective/smooth/étale/finite stability,
EP base change (hasExtensionProperty_baseChange, test-class boundary proved for smooth classes along étale),
Hecke action base change, quotient comparison 𝓜'/H → (𝓜/H)' and `isIso_quotientBaseChangeComparison`
(the iso is NOT proved: it is exactly the missing fact).
Missing, in order:
 (B1) commutative algebra: finite-group invariants commute with flat base change ((A ⊗ B)^G = A^G ⊗ B);
 (B2) continuous profinite version (open stabilisers, A = ⋃ A^U);
 (B3) invariants commute with localisation at an invariant element (for basic opens);
 (B4) base-changed projection 𝓜' → (𝓜/K)' satisfies the geometric-quotient conditions on the affine
      basis D(f) ⊆ W ×_O O' (W affine in 𝓜/K), then on all affines by gluing (or a basis version of
      GeometricLevelQuotient.isFiniteLevelQuotient); reducedness of (𝓜/K)' (étale over reduced);
 (B5) levels, transitions, smooth tower, limit (pullback preserves the limit), level presentations,
      generic action and equivariance; assemble `baseChange`.
Size: (B1)-(B3) a few hundred lines of algebra; (B4) the longest (sections of a pullback over affine
products, gluing); (B5) bookkeeping. Starting with (B1).
- 2026-12-27 OPEN-10 CLOSED (standard axioms, branch step0/lean-4.37-tauceti):
  * Foundations/InvariantsFlatBaseChange: invariants of finitely many endomorphisms, and of a compact group
    with open stabilisers, commute with flat base change (B1, B2).
  * Foundations/QuotientPushout: flat pushout square A→B, A→A', B→B' with B^H = A, A→B injective, open
    stabilisers ⇒ A'→B' injective, open stabilisers in B', B'^H = A' (ring core; B3 not needed: every
    affine V ⊆ g⁻¹W gives a flat pushout, open immersions of affines being flat).
  * Va3/GeometricBasis: section conditions of a geometric quotient can be checked on a basis of the target.
  * Va3/GeometricFlatBaseChange: for a pullback square with flat bottom and affine q, the conditions pass from
    all affines of Y to all affines of Y' (isPullback_resLE + isPushout_appTop_of_isPullback).
  * Va3/LevelQuotientBaseChange: IsGeometric.baseChange; isFiniteLevelQuotient_baseChange (the hypothesis of
    isIso_quotientBaseChangeComparison, now a theorem).
  * Va3/FullModelBaseChange: `baseChange C hfin B' hflat hB hR : FullPrimeToPSourceConclusion Γ T'` for a flat
    cartesian base map; inputs: finite transitions of C, and the trivial half of the test-class base change
    (hR: healthy regular over O' ⇒ over O, Va3 3.2.3.3 proof "trivial part"). Levels (𝓜/K)_{O'}, same base level,
    smooth tower, limit, level presentations, generic action and equivariance, EP by restriction. baseChange_finite.
  * Va3/BaseChangeGenericLink: (T3) GenericFibreLink for the base change, from the identification of the
    generic fibres of C₂'s levels with Sh_{P₂.level K}(G₂,X₂) and B'.genericMap = reflexBaseMap.
  * Va3/Transfer623Item6.existsICM_of_baseChange: ExistsICM B Q₁ from C₂ over O_(v₂) (finite transitions,
    Shimura generic fibres), B' flat cartesian inducing E₂ ⊆ E₁, and the inputsOfTowers Shimura inputs minus
    (T3) and the model over O_(v₁). Transfer item 6 is DONE relative to the stated inputs.
  Remaining inputs specific to item 6: the base map B' (O_(v₂) → O_(v₁) flat, cartesian = v₁ unramified over v₂,
  [Mi3 4.7]) and hR; finite transitions of C₂ at all levels (use RestrictToBase if only below H₀).
