# Original identity-supported residue comparison: bounded owner assessment

Date: 2026-10-26. Status: read-only assessment; no new proof, import, compilation, or repository-wide absence claim.

## Scope and provenance

Inspected exact blob bodies from ChangweiZhou/VasiuFormalization, using the retained remote tree metadata at /workspace/scratch/cbb599bc73b9/vasiu-publication-20261026/CURRENT_TREE.json. The original-owner baseline is commit ea7784ca5afaa0e29d313ce3c4a1cd021c800ea3. Blob IDs below identify exact inspected contents independently of moving branch tips. The local accepted checkout is sparse; absence there was not treated as repository absence.

Additional retained arithmetic donors come from ChangweiZhou/arithmetic-cohomology commit bacd8e777db85d54809ede1730f61c6b8a5e5809 and the retained source archive arithmetic-recovery-source-checkpoint-20261008.zip (archive SHA256 9967ca6da4af6db9ad6816beaadf74ca06eaa663df5f0160ae2ebe73d2074d04). Their headers/statements were inspected for scope, not imported or newly verified. Native source refers to pinned mathlib 8f9d9cff (full pin remains in the project lake-manifest).

## Exact original owners and actual conclusions

All paths below have prefix RequestProject/Vasiu/ in the retained repository tree; basename identifies the owner.

- PrincipalAugmentationWeightedResidue.lean — blob 1e53ad5e2e648c4c18377618da7f23bef4294bbf.
  Defines coefficient n of Taylor(c)*G, descends it to C/(ker sigma)^(n+1), proves representative and parameter-power formulas, and proves surjectivity when G is a unit. Relates this coefficient to formal Laurent residue. Does not assert global reciprocity or a nonzero connecting obstruction.
- PrincipalAugmentationTaylorDifferential.lean — blob 8f58dbba7bc102cf81daa4a4d14517082da611ec.
  Constructs actual Taylor derivation/differential, its D and parameter formulas, and frame-product/frame-isUnit results. This is the fixed-data unit-factor kernel, with no characteristic-zero assumption.
- IdentityChartWeightedPrincipalPartsResidue.lean — blob 6cf41bad9d53f8786599f3e7316d6c8f4b935439.
  identity_principal_parts_weighted_residue_on_chart retains supplied original chart, parameter, ideal normalization, and G. Produces normalized divisor frame eta, actual principal-parts quotient equivalence E, and surjective weighted residue with literal representative formula.
- PrincipalAugmentationRationalResidue.lean — blob 3f557bcbc9a4afbeab0c94d7ce309b7faee11511.
  Identifies weighted quotient residue with formal residue of the SAME rational fraction c/t^(n+1), including the actual stalk/Taylor comparison. This is not field-trace residue compatibility.
- AbelianIdentityPrincipalJetResidue.lean — blob 4adfc5e39b1d99b67ed7d874360386d00625e924.
  exists_identity_invariant_principal_jet_residue chooses a global omega and chart data. It must not replace caller-supplied omega.
- AbelianIdentityPrincipalPartsResidue.lean — blob df00e39dbf2f6e5fd801cbd51137b5892478ba07.
  Produces actual principal-parts pushforward quotient data and formal residue surjectivity, but likewise chooses omega and chart data. Global reciprocity is separate.
- AbelianIdentityGlobalPrincipalPartRationalResidue.lean — blob 6223351e3f6dc80a678b31571075b8943567d5e2.
  Fixed-data identity_global_principal_part_rational_on_chart produces normalized eta with canonical unit=t^(n+1)*eta and actual E, then identifies the weighted residue of the projection of a global divisor section with the formal rational-germ residue. No field trace or vanishing assertion. Its existential convenience wrapper chooses omega and is not the supplied-data consumer.
- ModuleGlobalPrincipalPartResidue.lean — blob 08a6a4e47558c2eba5f3d01f58815eeb1ecd09fa.
  frameRationalGerm_canonicalSection and globalSection_principalPart_eq_stalk_rational_residue retain the actual unit normalization, literal rational germ, and quotient representative. No hidden unit/associate is introduced; no reciprocity is proved.
- AbelianIdentityStalkDifferentialFrame.lean — blob b94294fded62d583ae16a031c49132e9de9f5546.
  Existing exists_identity_stalk_differential_frame_on_chart chooses omega. Its proof uses genuine global-frame restriction, affine Kaehler equivalence and localized singleton basis. A narrow supplied-global-omega adaptation is needed, rather than reusing an existential choice of a different omega.
- AbelianIdentityTaylorDifferentialUnit.lean — blob d57f19805a84decbf3ba96ff26fd83818843adf0.
  Existing existential wrapper chooses omega/chart. Fixed-data TaylorDifferential kernels above are the correct reusable part.
- PrincipalAugmentationLaurentResidue.lean — blob c4dcd061b5662c270b7326b6422ab09f62a7ef2e.
  Formal LaurentSeries residue is coefficient -1; derivative/parameter-pole formulas connect jet top coefficients. No original target differential identification or global trace theorem.
- PrincipalAugmentationJetTrace.lean — blob d891b5937baefa76cb03fcae4a1078772c0917e4.
  Actual finite-jet top-coefficient functional and reverse-identity product pairing. Despite its name, not a field trace.
- PrincipalAugmentationJetTraceDuality.lean — blob b9d42c848395163ad3f27b664c443802ff6bade3.
  Perfect pairing for finite jets. Not a substitute for different/codifferent or finite-map trace/residue compatibility.

## Inspected arithmetic trace/residue candidates

- Geometry/P1Residue.lean: explicit Laurent/model Serre pairing on P1 and coefficient -1 of a product, not finite-map field trace versus local residues.
- Arith/CodifferentDuality.lean: arithmetic compact-cone/Pontryagin duality for codifferent dual modules, not local differential residue compatibility.
- PNSerreDuality/S3BLocalTrace.lean: trace map on the varying-twist S3B resolution, with augmentation comparison separate. Not the original finite map g and identity Laurent expansion.
These scope findings concern only inspected owners; no claim that every branch or repository lacks a stronger theorem.

## Native algebra gates: useful but insufficient

- Mathlib/RingTheory/Trace/Quotient.lean: Algebra.trace_quotient_mk assumes finite-free S over a local R and compares trace modulo the maximal ideal. It is not a theorem for arbitrary powers X^N.
- Mathlib/RingTheory/Trace/Defs.lean: Algebra.trace_prod_apply gives product trace for actual finite-free factors.
- Mathlib/RingTheory/Artinian/Module.lean: IsArtinianRing.equivPi requires IsReduced. It cannot be applied directly to the generally nonreduced quotient B/X^N B.
No new native owner was compiled during this assessment.

## Smallest honest next original-data route

1. Retain the supplied global differential omega and its frame proof, supplied original parameter/chart, SAME finite separable g, and literal germ equality g*X=t. Produce the actual same-omega stalk frame by a narrow adaptation, then obtain the SAME Taylor unit G from the fixed-data TaylorDifferential theorem.
2. Use fixed-chart principal-parts normalization/quotient owners to retain E and canonical unit=t^(n+1)*eta. Over Spec K, explicitly identify a nonempty base open V with top and retain the original Gamma(Spec K) to K coefficient identification.
3. Establish a NEW actual comparison:
   numeric residue at the target origin of the SAME differential field trace of an identity-supported rational differential equals its SAME original weighted Taylor residue.
   This comparison is not supplied by the inspected jet or global-principal-part owners.
4. Keep the WHOLE finite-free algebra B=Gamma(g^-1 U0,O) over P=K[X] throughout trace computations. All other branches over the origin remain present; regularity of the original divisor differential away from identity must be used to prove their contribution vanishes. Do not replace B by one stalk B_q and assert it is finite over P_p.
5. A finite quotient/CRT factor approach or a formal-completion splitting could isolate the rational unramified identity factor from the complementary branches. Each requires actual produced factorization and support/divisibility compatibility, not an input assumption. In the finite-jet approach, differentiation modulo X^N is not automatic: d/dX does not descend to K[X]/(X^N) in general. A matrix differential comparison must account for this, or a justified formal-series derivation route must be supplied.
6. Other branches may be ramified and their residue extensions need not be separable over imperfect K. No perfectness, tame ramification, or separability-of-all-residue-fields assumption may be added.

The existing genuine numerical Ext/MV trace construction and the formal weighted identity residue are thus endpoints awaiting this all-branch comparison, not already identified functionals.

## Sign and indexing retained

The checked target coordinates are x=X1/X0, y=X0/X1 with dy=-T^-2 dx. Target residue is literal dx-coefficient -1. Native Mayer-Vietoris uses first minus second independently. Positive order is N=n+1, and the weighted jet coefficient is n. A future equality must verify the actual local-lift ordering; no sign is inferred merely from the two chart vanishings.

No source changes, broad imports, proof candidates, or extra hypotheses were introduced by this note.

