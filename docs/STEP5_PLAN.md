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
