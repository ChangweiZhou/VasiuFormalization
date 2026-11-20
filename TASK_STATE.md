# Current status (after commit 0742ccea)

The numbered milestone cutoff is M1916 (accepted M1910–M1916, see
[SCOPE_AND_GAPS](verification/publication-20261107-M1916/SCOPE_AND_GAPS.md)).
Two later checked repair publications add, without a new milestone number:
`8d83f1b7` — the Drinfeld representing-package point API
(`Crystalline/DrinfeldLevelPackagePoints.lean`) and three-divisible
cofinality of the unrestricted universal Drinfeld limit
(`Vasiu/OriginalThreeDivisibleLimitCofinality.lean`), see
[repair-20261108](verification/repair-20261108/SCOPE_AND_CHECKS.md);
`0742ccea` — a monomorphism from the prescribed inverse limit into the
unrestricted universal Drinfeld limit
(`Vasiu/OriginalPrescribedToUniversalDrinfeldLimit.lean`), see
[carrier-bridge-20261110](verification/carrier-bridge-20261110/STATUS_AND_SCOPE.md).
General nilpotent coordinates, formal representation, the integral canonical
model and healthiness/purity remain open. CURRENT_FRONTIER.md has details.

# Historical cutoff M1909

This update extends the checked milestone record from M1834 through M1909.
The M1909 constructions give genuine product nil algebras and their maps
under the original characteristic-p, nilpotent, perfect-residue,
weak-window hypotheses. The G-product comparison, functor additivity,
coordinate bijection and representation theorem remain open.

The [M1909 milestone](verification/restart5/MILESTONE1909.md) records the
scope of the product construction. The [publication
record](verification/publication-20261106-M1909/M1909_PUBLICATION_SCOPE.md)
describes the source and verification evidence.

# Checked cutoff M1834: scope and remaining gaps

This update extends the checked publication from M1686 through M1834. It does not assert completion of Vasiu's theorem, universal purity, scheme representability, or p-divisibility.

## Input and verification scope

The principal new actual constructions use restricted characteristic-p Witt coefficients over a commutative ring A, a surjective map to a perfect residue field, and an explicit finite nilpotence bound on the residue kernel. The prime p may be 2. Original weak-window hypotheses remain explicit: finite/projective ambient module, Hodge containment, projectivity of the Hodge quotient over the coefficient residue quotient, the divided-operator ideal-action law, and divided-operator range generation. Actual theorems derive normal coordinates internally when claimed; generic donor lemmas retain their coordinate hypotheses.

Each included milestone has named-module verification, an independent declaration/axiom probe and complete native-type consumers bound to the checked source bytes. Record, functor and morphism boundaries include the specified constructor/field consumers. These are scoped checks, not a new whole-project build or CI claim. Failed experiments and unfinished candidates are not accepted proof sources. No resource-cap increase is used to turn a failed candidate into an accepted result.

## Main advances

- Actual canonical test operators and maps have identity/composition coherence, including the additive quotient maps. Auxiliary coordinates are removed from the relevant original-data existence statements.
- Finite-support relative coefficient tensors and literal relative Hodge preimages are constructed. Actual relative differential injectivity is proved for arbitrary finite nilpotence in the stated characteristic-p setting, without a splitting or surjectivity assumption on the test map.
- Genuine nonunital test algebras retain their multiplication through Unitization. Actual relative cokernel maps, kernel-object comparison and short-exact sequence results lead to a chosen-bound nil-algebra functor with coherent bound comparison.
- The actual functor satisfies the stated functorial criterion of Zink's Definition 80: zero value, exactness on the specified module-short-exact nil-algebra rows, canonical tangent preservation of arbitrary direct sums, and finite-projective tangent value at A. Tangent scalar actions are identified with actual induced scalar maps. This is that functorial criterion, not a claim of geometric representation or p-divisibility.
- Restricted-to-full Witt coefficient extension is a genuine weak-window functor. The independent full-coefficient finite-support quotient construction is naturally isomorphic to the restricted construction. The same finite-support relative ideal is retained; this is not removal of hats or identification with the full Witt-map kernel.
- Actual full and restricted Verschiebung linearizations are constructed. Canonical readbacks, p-composite identities, naturality and genuine Frobenius-twisted iteration are proved. The nilpotence condition is defined as an optional extra predicate with equivalent quotient criteria; it is not inferred for every original weak window.
- Actual Frobenius base-change windows and the Verschiebung-as-Frobenius window morphisms are constructed with native tensor actions. No Frobenius flatness, surjectivity, perfectness of A, or cancellation of p is assumed.
- Original-window morphisms induce actual relative cokernel maps and a natural transformation between the existing nil-algebra functors.
- The genuine Frobenius-twisted nonunital test algebra is constructed. Its Unitization coefficient map theta is not assumed globally injective or surjective. Kernel-restricted injection and explicit idealwise lifts give augmentation nilpotence transport and finite-support Witt coefficient equivalence.
- The coefficient comparison is linear only with the explicitly Frobenius-precomposed target scalar action. The resulting ambient tensor comparison and its restriction to the two existing relative Hodge preimages are additive equivalences. Relative zero-head reflection is proved only on augmentation coefficients, not on arbitrary ambient Witt vectors.
- Through M1834, actual canonical test divided-operator generator readbacks and actual relative differential generator formulas are checked. Both use independently defined operators and literal inclusions, not supplied operator equations or square-zero shortcuts.

## Remaining mathematical obligations

1. Assemble the actual Frobenius-twist relative differential square from the checked Hodge equivalence and generator formulas. At this cutoff the differential square itself is not yet proved.
2. Descend that comparison to actual cokernels, establish the necessary naturality and bound compatibilities, and identify the actual test-functor Frobenius with the window morphism.
3. For the formal p-divisible branch, impose and use the genuine twisted Verschiebung-nilpotence condition, construct the required compatible display morphisms and prove the corresponding source results. Functorial formal-group properties alone do not supply this nilpotence.
4. Preserve the general/etale branch and the additional Artinian or complete-Noetherian hypotheses of the relevant source classification and extension results. Nilpotence of the residue kernel alone is not an Artinian hypothesis. Mixed-characteristic and ramification restrictions must not be dropped.
5. Full-affine actual-stage abelian descent was already established at M1192–M1200. Arbitrary extensible-open/pair extension and the final global purity endpoint remain separate unresolved obligations.

## Source distinctions

Zink, display.pdf: Definition 80 supplies the functorial formal-group criterion; Lemma 10 and Example 23 supply the Verschiebung/Frobenius-window route; Definition 11 uses twisted, not ordinary self-map, iteration. The later formal p-divisibility argument needs its explicit nilpotence hypothesis. Restricted-to-full coefficient extension and removal of finite-support hats are different comparisons and must not be conflated.

Source: https://www.math.uni-bielefeld.de/~zink/display.pdf

The fixed publication cutoff is M1834. Later proof drafts and later checked prerequisites are outside this publication unless separately authorized and verified.


---

## Preserved historical record through M1686

# Checked cutoff M1686

This cutoff extends the previously published M1595 through the frozen, independently reviewed packets M1596–M1686. The packet manifests identify the exact source and verification files. It is a formalized algebraic development, not a completed proof of the Vasiu geometric theorem.

## Recent established results

- Actual enlarged tensor Hodge modules use the image of the tensor of the original Hodge submodule plus the target ideal times the ambient tensor module. The construction does not assume a surjective test ring map or identify an image with an unjustified comap.
- Native tensor Frobenius/divided operators, original one-tensor readbacks, ideal action and divided-image generation are proved under their stated frame and normal-form hypotheses. Uniqueness and coordinate independence are checked with native scalar actions and explicit universes.
- In the characteristic-p nilpotent perfect-residue restricted Witt setting, an original finite projective weak window with projective Hodge quotient produces its normal coordinates and normal operator internally. Actual enlarged test operators then exist uniquely. No normal coordinates or target operator squares are assumptions of that existence/uniqueness result. All primes, including 2, are allowed in this characteristic-p setting.
- Actual restricted Witt maps preserve identities and composition. Residue-square compatibility and all original nilpotence/perfect-residue assumptions remain explicit.
- Actual additive quotients by the range of divided operator minus Hodge inclusion have native target maps, original quotient-to-test naturality, and identity/composition coherence. These are additive quotients, not asserted module quotients or tensor-cokernel isomorphisms.
- Changing-target semilinear extensionality and original readbacks derive native F/D commutation without assuming normal coordinates or full operator squares. This bridge still takes native ambient/Hodge maps, target operators, their original-generator readbacks, Hodge inclusion compatibility, ideal action and frame compatibility as inputs.
- M1686 constructs the corresponding additive quotient map without normal-coordinate inputs, with a literal quotient-generator readback. Generic changing-scalar quotient maps preserve identity/composition; the composition instance is constructed internally.

## Remaining gaps

- At this cutoff, the coordinate-free original-readback bridge still assumes the native test maps and target operators with their stated compatibility/readback data. Later private work is not part of this publication.
- The characteristic-p restricted Witt result is not a mixed-characteristic result. Completeness/topological and any needed nilpotence conditions for the intended display/test-functor construction must be established in their actual setting.
- Additive presentations and coherent maps do not establish representability, a group scheme or p-divisible group realization, or a group/window equivalence.
- No claim is made here to the full geometric purity/extension theorem, the full abelian-scheme endpoint, or the final Vasiu theorem. Those bridges must be proved rather than supplied as opaque hypotheses or inferred from the milestone count.

## Verification and publication boundary

Each frozen milestone contains exact Lean sources, successful named checks, independent declaration/axiom probes, full-original-type consumer checks and the associated review where recorded. Checks use the existing fixed resource caps; the recent modules use only standard Lean axioms. No broad global audit/build is claimed. Failed and unfinished candidates, compiled artifacts, toolchain/cache payloads and private operational records are excluded from publication. M1687 and later work are outside this cutoff.


---

## Preserved historical record through M1595

# Current corrected publication edition through M1595

At the user’s request, obsolete drafting-status comments were removed from 58 accepted sources. All non-comment bytes are unchanged. All 58 named modules and 118 frozen independent/original consumers passed again under unchanged caps. Current evidence is under verification/publication-20261104-M1595/corrected-edition/. Earlier frozen receipt hashes and STATUS_ERRATUM describe the original, now superseded comment-bearing edition only. The later private source754 backup completed after PUBLICATION_REVISION was written; no private archive is published. No mathematical scope beyond M1595 is added.

# Checked progress through M1595

This publication advances the previously verified M1460 cutoff through the immutable M1595 packets. Every added theorem has a successful normal named compilation, an independent import/universe/axiom check, and a full original-type consumer check under the pinned Lean 4.28.0 toolchain and unchanged resource limits. Exact source, log, output and dependency hashes are recorded in the accompanying packets. These are focused checks, not a claim that every archived file or a whole-repository build was rerun.

## Principal results

- The original finite-window strand now includes the checked operator constructions, original-type readbacks, coordinate-independent uniqueness, morphism lifting, and identity/composition comparisons. Its original nilpotence and window hypotheses remain explicit.
- Over the full ring S = W(k)[[X0,X1]], with E = p − X0 and the actual Witt-power-series Frobenius, the matrix-factorization strand constructs finite residue bases for actual cokernels. The constructive local proof uses E outside the square of the maximal ideal, unit pivots, independent row/column changes, block quotient splitting, and induction. Actual Witt locality and the relation hypotheses are discharged; cokernel freeness is a conclusion, not an input.
- An arbitrary finite-basis Breuil map with E-torsion cokernel yields its complementary operator, actual range divided/Frobenius operators, normal coordinates, and coordinate automorphism. The Breuil-object round trip has forward and inverse comparison squares and coherent pointwise choice comparisons.
- Original full-S weak windows yield normal coordinates and faithful principal operators without supplied normal forms. Their window-side round trip has forward and inverse carrier, divided and Frobenius squares on the same produced tuple. The original finite/projective module and native quotient-projectivity hypotheses remain explicit.
- Morphisms lift uniquely through these actual comparisons. Fixed reconstruction families are chosen before all morphisms, with ambient/Hodge naturality and identity/composition proved without reselecting the middle object or assuming tensor faithfulness.
- The same reconstructed forward object has internally proved injectivity, E-torsion of its literal cokernel, and a finite residue basis with finite/free certificates under exactly the derived torsion certificate's native quotient-module action.
- M1595 compares any two valid reconstruction outputs over the same original window by a unique isomorphism, including forward/inverse phi, ambient and Hodge squares. Independent coordinate ranks are retained. Validity readbacks are explicit and are supplied by the earlier construction theorems; no comparison isomorphism or equality of raw coordinates is assumed.

## Scope and remaining gaps

This is not yet a packaged categorical equivalence or a group-to-Dieudonne/display realization. At this cutoff, cross-family naturality of the arbitrary-choice comparison, attachment of all object certificates to the complete fixed-family package, and further categorical coherence remain separate work. The group-to-window association, crystalline realization, inverse-limit argument, and full finite-flat/torsion classification are not established by these packets.

The finite-quotient and full-S strands must not be conflated: M1555 concerns S/J^n. Full-S results use their own actual domain/regularity/locality donors. No domain property is transferred to S/J^n. The constructive matrix argument is our checked route, not a claim that it is Lau's original proof.

## Evidence and historical status

The exact cutoff is M1595, durably matched to source backup version 748 and compiled-cache index version 551. Later work is outside this publication. Failed attempts, interrupted operations and diagnostic-only successes are not promoted as checked theorems.

Some accepted source headers still say `UNCOMPILED`: those comments record the initial drafting state. The frozen successful named, independent and original-consumer receipts establish their current checked status. Similarly, candidate/uncompiled language in repair audits describes historical inputs. Preserve these audits as exact provenance; do not treat a draft audit itself as proof acceptance. Accepted source bytes were not changed merely to update these comments.


---

## Preserved historical record through M1460

# Vasiu checked frontier — M1460

Publication cutoff: M1460, with matched private recovery source390/cache414 verified on 2026-11-03. Frozen M1300–M1460 packets contain checked sources and their named/independent evidence; rejected candidates and private recovery archives are not publication material. M1461 and later work is excluded.

## Established in this continuation

The dimension-two route constructs the coefficient-ring embedding and an actual modular-stage completion presentation for the linear model E = p − X₀ (M1317), with map and residue readbacks. It is not an assumed presentation. The strict Witt-series algebraic annihilator results remain distinct from group classification.

Subsequent work constructs restricted Witt-ring and finite-target operators, the enlarged finite-step ideal and divided operator, quotient frame data, and the finite κ comparison with its unit multiplier. The comparison is a u-comparison, not a strict comparison obtained by silently setting u = 1. Finite-step kernel operators have proved pointwise local nilpotence; no uniform exponent is assumed.

M1456 proves the finite κ divided-operator compatibility. M1457 proves finite matrix local nilpotence from scalar pointwise nilpotence. M1458–M1459 establish the actual finite-target kernel-coordinate formulas for Frobenius and the enlarged divided operator. M1459 uses a compact exact-type sharing declaration; an independent consumer checks the original unanchored statement. Earlier failed export attempts remain failures, not alternate accepted proofs.

M1460 proves the inverse-linearization correction basis expansion, discharges its basis readback for the literal normal representation, constructs kernel-column maps together with their Q-preserving restrictions, and proves both left and right target-representation column formulas. The right theorem has an explicit complete independent audit after the initial whitespace-sensitive declaration inventory omitted it.

## Remaining gaps

At this cutoff the finite feedback coefficient identification and its actual finite-step correction specialization are not yet established. Matrix nilpotence alone is not a completed window morphism correction theorem. Crystalline induction/equivalence, inverse-limit realization, and display/window association with the original finite-flat groups remain separate substantive tasks.

The linear E = p − X₀ model does not prove the general ramified E = p − h presentation route. Chosen-Hodge lifting/correspondence results do not replace the full group-window classification. Actual finite-flat surjectivity and exactness must be proved; categorical epimorphism is not a substitute. The p-divisible-group-to-Abelian extension and remaining Shimura/source hypotheses are not claimed resolved.

No new axioms, sorry, increased compiler caps, or assumed feedback formulas are part of this cutoff. NYLL adaptation provenance and licensing are retained. Older uncompiled compatibility edits and failed candidates are not promoted by this publication.


---

## Preserved historical record through M1299

# Current Vasiu frontier — publication cutoff M1299

Updated 2026-11-03. This summary supersedes older frontier headers; historical text should be preserved below it. Only checked results through M1299 are included. Later working drafts and checks are outside this immutable publication cutoff.

## Checked scope

- **M1237–M1246: controlled finite-stage abelian model.** Actual product adapters, global operations/laws, same-carrier commutative-group and AbelianSchemeCore records, properness, smoothness and the project's exact geometric-connectedness predicate are checked. The existing controlled-F comparison with the original abelian scheme preserves unit, inverse and multiplication. This is not an extension over all O.
- **M1247–M1259: actual arithmetic local prerequisites.** Codimension pullback, literal modular-base identification with Z_(p), finite-stage smooth/flat/surjective data, arbitrary finite-stage prime local adapters, Noetherianity/numerical regularity and literal p nonmembership are checked. The needed height-two special case has a produced regular pair (p,y), not caller-chosen parameters.
- **M1260–M1278: regular-surface finite-flat objects.** Scalar Hartogs/equalizer algebra, finite-free two-open patch modules with genuine chart recovery, native coordinate H0 identification, canonical Spec(H0) finite-flat/LFP reconstruction, and actual restriction/product comparisons are checked. This is more than an abstract free-module assertion, but not yet purity for abelian schemes.
- **M1279–M1283: finite-flat group extension and morphisms.** Original operations and all laws on the same canonical Spec(H0), group records and compatible canonical group-morphism extension/full faithfulness are checked. Full faithfulness does not prove fppf surjectivity or exactness.
- **M1284–M1290: strict Frobenius/Witt-series algebra.** Local mixed-characteristic data, finite-free/flat Frobenius on perfect-characteristic-p multivariable series, reduction/tensor/annihilator calculations and strict Witt-series Lemma 11(a)-type vanishing are checked. The normalized presentation bridge is conditional on an actual presentation, not a Cohen/Witt presentation producer.
- **M1291–M1299: completion and a produced local étale coefficient candidate.** Actual completion flatness, maximal-ideal/power reflection, numerical dimension/regularity, characteristic zero and residue comparison are checked. In the required height-two special case, finite/perfect residue is produced, followed by a primitive element, monic integer lift, Hensel root, derivative unit, standard-étale residue point and its literal localization. Its local map into the SAME completion has an exact residue-field RingEquiv readback. Its maximal ideal is generated by literal p. The local map from the actual modular base has composite equal to the original base→coordinate→stage→localization→completion RingHom. **Injectivity of this coefficient-candidate map is not part of M1299.**

## Remaining major gates

1. Coefficient-candidate injectivity, required DVR/completion properties, genuine Witt coefficient-ring identification, and an actual normalized Cohen/Witt formal-series presentation. No supplied presentation may be promoted to an actual-stage result.
2. Breuil/window classification and finite-flat-group-to-module association needed for corrected Vasiu–Zink Proposition 15. Strict series vanishing alone does not supply this classification.
3. Genuine finite-flat/fppf surjectivity, exactness, finite-flat kernels and p-divisible-system assembly. Categorical epimorphisms and full faithfulness are not substitutes.
4. Arbitrary-abelian multiplication-by-p flat/local-quasi-finite input. The historical general `IsogenyTheorem` remains an input; elliptic results do not settle arbitrary abelian schemes. VZ Proposition 23's p-divisible-to-abelian extension, citing the Michigan 2004 purity paper, remains separate.
5. Full-O Hom existence, finite-presentation spreading and compatibility, or a source-faithful healthy-normal pro-étale route. Local Noetherian stalks do not imply a locally Noetherian limit; no unrestricted non-Noetherian extension shortcut is claimed.
6. Independent canonical fixed-p Shimura-source identification. M1156 action equivariance is not bijectivity, and the arithmetic generic-fibre isomorphism does not identify an independent canonical Shimura source by itself.

## Scope and source cautions

Actual completion/coefficient endpoints retain p prime, p≥5, the given three-divisible unit level, actual finite-stage prime Q, p∈Q and the dimension-two hypothesis where stated. Literal earlier Z_(p) arithmetic may cover p=2 or 3, but does not remove the actual-stage M1/level restrictions. Residue perfection is proved for the needed height-two special points via finiteness, not for every finite-type residue field over F_p.

Corrected Vasiu–Zink purity has genuine ramification hypotheses (including e≤p−1 and the precise Proposition 15 bound); invertibility of 2 and 3 alone does not imply them. The invalid older torsor-lifting argument is not used. The project's geometric-connectedness predicate was connected to the native predicate by checked exact-hypothesis adapters, not silently replaced.

The analytic source map has domain `ComplexShimuraTowerPoints` and codomain the plain scheme Hom `Spec ℂ → awayIndependentRationalLimitScheme p`. Accepted integral restriction-kernel invariance requires a correctly specified fixed-p quotient comparison; it does not establish injectivity or noninjectivity for a differently quotiented full tower. The separate historical read-only analytic correction retains exact declaration names and provenance; it is not a newly compiled theorem. Historical M1157–M1158 higher-finite claims lacking recovered manifests remain unverified in that audit.

## Verification and compatibility boundary

Frozen milestone manifests provide exact accepted sources, named receipts and independent import/axiom probes, or explicitly labeled focused-only endpoints. This is not a whole-repository build claim. Caps remain 180 seconds, 6500 MB, 200000 heartbeats, 20000 typeclass heartbeats, one job, asynchronous elaboration disabled. Accepted axiom checks use only propext, Classical.choice and Quot.sound. Failed candidates and unfinished proof drafts are excluded from accepted publication manifests.

The M1266 name-only local-instance supersession of `TwoOpenPatchRegularPair` is recorded in `M1265_LOCAL_INSTANCE_SUPERSESSION.json`; old M1265 snapshots remain preserved.

**M1249 compatibility erratum:** the minimal canonical dependency cuts, original modular-base equivalence and arithmetic transport were checked. The three broad-module `reexport.patch` files are unapplied, source-only compatibility plans. The leaf header's statement that broad original modules re-export the leaf is not a verified production fact at this cutoff. Do not apply those patches or claim the broad old joint import closure was checked. Preserve exact checked source bytes and this explicit erratum.

The authorized publication starts from verified M1236 commit `68f0cece80fe53bad0959a47c2285f2daadc8675`. Private recovery archives remain separate from the public payload.


---

## Preserved historical record

## M1156 — Actual full away-action equivariance on ORIGINAL Shimura tower checked

The existing original tower period map now intertwines EVERY represented prime-to-p parameter of the independently constructed native action with literal adelic right translation, inverse parameter explicit. Identity-at-p group lift and integral/positive/scalar corrections are proved on original rings; scalar a/b retained in actual normalform. NormalformV3 passed36.27/import36.13; original quotient wrapperV1 passed17.12, standard axioms only. No action by transport.

This closes the full action-equivariance gap for the well-defined original map, NOT its bijectivity or Target M. Next original source identification: actual new classifier alignment with existing K3 analytic classifier and finite higher bijections. Higher EP/arithmetic descent/M1/TargetM remain open.

## M1155 — Full-integral equivariance and scalar/kernel invariance checked

Actual canonical original period point intertwines arbitrary full-integral right multiplication with independent native integral action, including full represented readback. Restriction-kernel factors act trivially by proof; actual full rational scalars preserve period point via rational descent and Hodge conjugation. Exact V2 probes44.45s/16.12s, standard axioms, necessary importers42.81s/15.63s. Full positive importer34.35s.

Next literal identity-at-p group lift and scalar/positive correction checks, then full normalform/tower equivariance. No full source bijection; EP/arithmetic/M1/TargetM remain open.

## M1154 — Original finite-level quotient descent and tower compatibility checked

Actual original stage points depend only on marking residue; genuine full principal congruence gives right invariance and descent to existing principal-level ComplexShimuraPoints. Their maps agree with literal finite projections of original tower map and original transitions. Terminal compatibility passed26.78s; standard axioms throughout, dependencies imported. Kernel-memory issue in first residue candidate fixed by named literal-family/section lemmas, not cap increase.

Next: literal away group lift with identity at p, integral/scalar corrections and full normalform action identification. No bijection yet; EP/arithmetic/M1/TargetM remain open.

## M1153 — Actual positive equivariance for arbitrary full representatives checked

Canonical ORIGINAL limit period points intertwine actual positive cyclic/degree-one action with full rational diagonal right translation, at EVERY full finite-adelic representative. SAME stagewise away normalization lifts to genuine full-integral factor; p integrality proved for matrix and inverse using coprimality. Exact final V1 probe passed30.92s, standard axioms. Terminal probe-only; dependencies imported.

Next: integral generators and p-supported restriction-kernel invariance for literal away action, finite-level quotient descent, then full action identification. EP/arithmetic/M1/TargetM remain open.

## M1152 — Original full-tower period map checked

Actual finite/limit simultaneous integral covariance and genuine full-finite factorization independence now yield a well-defined map from the existing ComplexShimuraTowerPoints to the original away limit. Exact tower wrapper passed25.80s; dependencies imported. No away-only integral intersection, transported action, or bijection claimed. Next: actual finite-level right-principal descent and positive-action p-component integrality lift. Full analytic identification, higher EP/arithmetic descent/M1/TargetM remain open.

## M1151 — Original arbitrary-marking positive finite-stage equality checked

The actual original cyclic finite-stage map on every produced period point now equals the produced target original period point, with the SAME E and k′ giving kD=ZDk′. All source/group/higher-marking/classifier comparisons are produced; no supplied final comparison premise. Final exact V2 probe passed 25.79s with standard axioms only. Source/classifier bridges have necessary successful importers. Final stage module is probe-only at freeze.

This is finite-stage: normalization can depend on level. Full-finite factorization independence and full analytic source identification remain next; away-only overlaps are not assumed integral. Healthy-regular EP, arithmetic descent/reciprocity, M1 and Target M remain open.

# Current verified Vasiu scope — M1150 checked local (2026-10-31)

The SAME original higher native quotient with actual diagonal-unit period marking now has exact native group, projection and both ordered target readbacks, retaining the reduced determinant unit and literal degree-weighted second section. Actual finite marking diagonalization is upgraded to an original native group isomorphism by pointed rigidity.

Exact original integral-product divisibility proves D⁻¹gD integral with the correct low residue WHEN g has the produced-kind diagonal high residue; no global normalization of the integral subgroup is assumed. The direct ORIGINAL cyclic outgoing map now has its coefficient and both section readbacks at actual classifier points. Unconditional source normalization, arbitrary-marked positive stage equality and full analytic descent are next; higher healthy-regular EP, arithmetic descent/reciprocity, M1 and Target M remain open.

Last verified remote M1149 699d9832daa971ab1ceb0c636b8d268d4973401e; M1150 local pending publisher. Fixed caps unchanged, failed candidates excluded. Historical entries below retain historical status.

---

# Current verified Vasiu scope — M1149 checked local (2026-10-31)

The SAME original higher native cyclic quotient now has a native group comparison to the original dτ model with both actual ordered output markings: first target label and literal [d]-after-image second target label. No same-kernel or point-cardinality substitute is used. Degree one is independently proved an actual scheme isomorphism.

A single original native isomorphism handles simultaneous all-level integral marking changes, including negative determinant by actual central negation. Every finite GL2 marking is geometrically diagonalized on a produced integral Hodge translate, retaining its right determinant unit. Unit reindexing of the original first torsion generator now has actual arbitrary-test descent. These feed the remaining arbitrary-marked positive diagonal comparison, not a claimed full action yet.

Full analytic factorization/descent, healthy-regular EP, arithmetic descent/reciprocity, M1 and Target M remain open. Last verified remote M1148 b91d390bc53ebfe01ede985ea2720bba9219e654; M1149 checked local pending publisher. Fixed caps unchanged; failed candidates excluded. Historical entries below retain historical status.

---

# Current verified Vasiu scope — M1148 checked local (2026-10-31)

The ORIGINAL native cyclic quotient is now isomorphic to the ORIGINAL dτ period cubic, preserving both original group laws and both literal quotient projection equations. The produced trace morphism satisfies arbitrary-test invariant descent via its actual scheme kernel and finite faithfully flat geometry. Original d≥2 quotient hypotheses are retained.

Actual arbitrary-marked original finite and inverse-limit period points intertwine the independently defined integral action with the correct inverse right parameter. Native variable-change maps have all-level section readbacks; integral Hodge changes give genuine original scheme isomorphisms. Finite arbitrary residue matrices lift as SL2(Z) times a right diagonal UNIT (not an unjustified GL2(Z) lift), with exact ordered unit-label formulas.

Higher marked native quotient compatibility and arbitrary-k positive diagonal comparison are next. Full analytic factorization/descent, healthy-regular EP, arithmetic descent/reciprocity, M1 and Target M remain open. Last verified remote M1147 fb83accf7f93d302a1c97e193d4848ecd63b4286; M1148 local pending publisher verification. Fixed caps unchanged, failed candidates excluded. Historical entries below retain historical status.

---

# Current verified Vasiu scope — M1147 checked local (2026-10-31)

The SAME original positive-diagonal period morphism now has its literal scheme-theoretic kernel split as d copies of Spec C, with original k/d section labels and exact source/base projections. Original origin-coordinate ideals produce an open identity chart; translations and finite field-scheme section coverage prove the actual scheme isomorphism. No reduced-kernel replacement or point-cardinality inference is used.

Actual arbitrary away-integral marked original finite Drinfeld points now form a coherent system and produce an original inverse-limit point. Actual matrix-column multiplication and marked classifier comparison are checked toward arbitrary integral equivariance. Native generator invariant descent, canonical cyclic quotient comparison, higher ordered markings and arbitrary-k positive comparison are next.

Last verified remote M1146 efe8a91b1af709eb0c5cecb182cb7121c1121f8b; M1147 local until publisher verifies. Full analytic factorization descent, healthy-regular EP, arithmetic descent/reciprocity, M1 and Target M remain open. Fixed caps unchanged; failed candidates excluded. Historical entries below retain historical status.

---

# Current verified Vasiu scope — M1146 checked local (2026-10-31)

Actual arbitrary away-integral marked period bases now satisfy the ORIGINAL native graph-ideal Drinfeld condition and produce points of the ORIGINAL prescribed finite-stage algebras with both generator and base readbacks. Coherent original limit points and arbitrary-k equivariance remain in progress.

The actual localized origin kernel fiber is Spec C with literal source projection and open local-to-global map. Killed-section translations transfer an open identity chart to every actual kernel section; finite field-scheme open labeled sections give an isomorphism. These checked helpers do not yet complete unconditional global origin-chart assembly/kernel splitting or native cyclic quotient comparison.

Last verified remote M1145 ed46607611df24bd6e196c55769536e67e63095d; M1146 local pending publication. Higher-dimensional healthy-regular EP, arithmetic descent/reciprocity, M1 and Target M remain open. Fixed caps unchanged; failed candidates excluded. Historical entries below retain historical status.

---

# Current verified Vasiu scope — M1145 checked local (2026-10-31)

Explicit all-level original period torsion equivalences and arbitrary away-integral matrix ordered markings now have exact lowering laws. The positive-diagonal point kernel has a literal injective exhaustive Fin d enumeration. The actual original local trace origin coordinate ideal equals the original augmentation kernel after the produced coefficient localization. These statements do NOT yet assert global scheme-kernel splitting; the original local scheme-fiber, translated-open cover and native quotient comparison remain in progress.

The original all-level Drinfeld classifier producer is being built from these genuine period bases, not supplied as an analytic-to-source premise. Existing M1144 finite-flat-surjective original period morphism and normalized diagonal/right-action convention remain verified. Arbitrary analytic full-source identification/equivariance, healthy-regular EP, arithmetic descent/reciprocity, M1 and Target M remain open.

Last verified remote M1144 2ca484607347ddc53525c48aa82f8a4142a3212c. M1145 remains local until sole publisher verifies it. Fixed-cap focused checks only. Historical entries below retain historical status.

---

# Current verified Vasiu scope — M1144 checked local (2026-10-31)

The ORIGINAL period cubics now have a produced positive-diagonal over-ℂ scheme morphism with exact generic trace, original origin preservation, native group law, GLOBAL z↦dz point-section readback, literal cyclic point-kernel/point-surjectivity and ordered higher-label readbacks (M1138–M1143). The SAME produced morphism is now proved finite, flat and surjective (M1144), deriving nonclosed generic image from actual distinct section images rather than assuming nonconstancy.

The inverse-diagonal convention is explicit: D=diag(1,d), the inverse rational conjugate has period dτ, and right translation by D normalizes [J,1] to [J_d,1] in the actual full analytic tower. The native away matrix parameter is D⁻¹. This is only the normalized identity-adelic representative, not arbitrary representative equivariance or canonical cyclic quotient identification.

Immediate genuine gap: actual scheme-theoretic cyclic kernel and native canonical quotient comparison. Work uses actual origin-coordinate ideal equality and an open identity chart, not point cardinality/reducedness assumptions. Targeted source inspection also confirms the old analytic adelic classifier is only residual level THREE; an actual all-level analytic map into the original inverse-limit Drinfeld scheme still needs produced higher-period bases and finite-stage compatibility. Algebraic full rational GL2 action and equivariant generic comparison are checked (M1133–M1137), exact K3 adapter checked (M1139), but these do not substitute for analytic full-source identification.

Higher-dimensional healthy-regular EP, canonical arithmetic descent/reciprocity, M1 and Target M remain open. Original full DVR extension is not substituted for healthy-regular EP. Fixed-cap focused checks only, no retired global audit/build. Last verified remote is M1143 7bd543e83a00d4e7c6dbab63ddbe6f84d1b4db77; M1144 is checked local until publisher confirmation. Historical entries below preserve their historical status.

---

# Current verified Vasiu scope — M1141 checked local (2026-10-31)

The independently constructed numerical prime-to-p rational moduli limit has its OWN native full represented GL2 algebraic action, and the SAME original full arithmetic model has a genuine equivariant generic-fibre comparison (M1133–M1137). Exact principal-three projection and corrected actual finite-adjoint target compatibility are now proved (M1139), not assumed.

The finite positive-diagonal analytic-to-algebraic gap has advanced substantively: actual finite translated ℘ trace equals d²℘_{dτ}(dz), with differentiated normalized target equation (M1138). Actual native translations, produced common affine open, original structural scalars and all complex-point readbacks prove this equation in the SAME original source function field, with only J,d,d>0 inputs (M1140). The existing proper-target theorem now produces an actual over-ℂ scheme morphism from the ORIGINAL model J to model dτ, retaining the exact original generic trace formula (M1141).

This is not yet an isogeny/Hecke identification. Origin pointedness, full pointwise period readback, group law, degree/kernel and explicit inverse-diagonal/right-action convention remain to be proved. The original-origin local Y-chart route is active; completed local formulas do not by themselves assert pointedness. Higher-dimensional healthy-regular EP, canonical arithmetic descent/reciprocity, M1 and Target M remain open. Original full DVR extension is proved, not substituted for healthy-regular EP.

Only immutable focused fixed-cap checks and genuinely necessary importers are used. Latest verified remote is M1140 a3c70c160e460fe2fa1ba7128e02615c08ed0818; M1141 is checked local until the sole publisher confirms remote verification. The initially denied M1140 stale-header packet was preserved and replaced only after a header-only exact source correction and successful fresh probe/importer; the corrected artifact was accepted and remotely verified. Historical entries below retain historical status.

---

# Current verified Vasiu scope — M1137 checked local (2026-10-31)

The SAME original full arithmetic model has its genuine arithmetic generic fibre identified with an independently constructed numerical prime-to-p rational moduli Spec-colimit, preserving actual ground, coefficient base and every original stage projection (M1133). The rational target now has its OWN full represented prime-to-p adelic GL2 algebraic action, defined as words of native rational integral and cyclic generators. Actual original matrix/cyclic coefficient squares prove generator equivariance (M1135–1136); the faithful genuine generic iso proves independence, arbitrary multiplication and full equivariance (M1137). Integral and positive-generator restrictions are exact theorems. No geometric action is defined by transporting the integral action.

This is not full Target M or M1. Remaining obligations include genuine analytic/canonical-source Hecke identification (in particular finite-index period isogeny algebraization and explicit inverse-diagonal/right-translation convention), exact source-faithful finite consumer/projection adapters, higher-dimensional healthy-regular EP, and canonical arithmetic descent/reciprocity. Original full DVR extension is proved, but DVR testing is not substituted for healthy-regular EP. Existing K3 finite generic comparison is available; its remaining adapter is not a new finite-model construction.

The concrete analytic route uses the finite translated Weierstrass-P trace, local pole cancellation, periodicity and Liouville, then invariant rational coordinates satisfying the target equation and the already-existing proper-curve extension theorem. Additive point-group uniformization alone is insufficient for scheme Hecke compatibility. Uncompiled analytic drafts are not checked results.

All current checks are immutable focused fixed-cap Lean checks and genuinely necessary importer builds. No whole-project build or retired global audit subsystem is used. Latest verified remote predecessor: M1136 0b7ea71a7399ff9fd098c25b561ba3414c5c0574. M1137 is checked local until the sole publisher records exact remote verification. Historical entries below retain their historical status.

---

# Active task state

## Checked scope update: arithmetic tower, original DVR extension, and independent rational stage comparisons (2026-10-31, M1127–M1131)

Publication authorization was renewed and the backlog was published by the sole publisher. Latest verified remote is M1131 `66606d99a94bca48b2eb85512554f6f419ccdce3`. The older publication-hold text below is historical, not the current state.

M1127 produces the actual principal-three good base level, smooth finite-type levels and finite etale surjective transitions below it, and genuine finite-transition pro-etale presentations of the exact full-system projections from the SAME original limit. Arbitrary compact-open quotients are affine/separated/locally finitely presented, not asserted smooth. M1128 and M1130 produce unique DVR extension for the SAME original full model over its actual arithmetic ground, with good reduction/integral coefficients and all original finite-stage lifts produced; p>=5 supplies units two and three. No three-power cofinality is used. The native/canonical torsion-basis-ideal duplicate is repaired with an explicit rfl theorem preserving the literal old chosen ideal, and all eleven affected integration consumers passed focused rechecks.

M1129 identifies the actual full-system principal-three quotient generic fibre with the independently fixed rational principal-three scheme, retaining exact coefficient and arithmetic generic-base maps. M1131 constructs genuine original marked universal-family/group coefficient-base-change isomorphisms and the actual prescribed-stage cartesian comparison with independently chosen rational stages at every permissible original level. Both markings and coefficient maps are retained. The rational diagram is independently constructed on explicit numerical prime-to-p levels, not defined as the integral generic fibre, and not the unrestricted rational all-level tower that would include p-divisible levels.

**Remaining scope:** coherent arithmetic generic-fibre stage/tower comparison and the independent full rational limit; separately prescribed generic Hecke action and equivariance/full Shimura-source identification; genuine higher-dimensional healthy-regular extension (DVR extension does not imply it); arithmetic descent/reciprocity; M1 and Target M. No higher-dimensional EP, full generic-source conclusion, infinite-level Noetherianity/smoothness, or full target completion is claimed. The HealthyRegularTestClass interface alone has no regularity/normality/abelian-extension elimination rule. Earlier entries are retained as historical records; only the explicitly closed gaps above are superseded.

## Checked scope update: all compact-open quotients and original full-level limit (2026-10-31, M1126)

Checked-local M1126 constructs genuine quotients of the SAME original limit by EVERY compact open of the existing full represented away group. Actual normal cores inside U and genuine finite U/N actions produce nonfree invariant quotients; the proved arbitrary-scheme universal property and successive quotient theorem supply the exact full-action quotients. The complete FiniteLevelSystem is constructed without supplied quotient/freeness/descent hypotheses. Its actual cone has the SAME original apex and literal quotient projections; both IsLimit and the exact all-level universal property are checked. Canonical comparisons, transition naturality, all legs and uniqueness are produced from the old below-K(3) tower and original principal cofinality.

This supersedes only the all-compact-open quotient and same-limit gaps in earlier entries. Checked-local M1125 also closes nonfree finite invariant descent to arbitrary scheme targets without flatness or separatedness. Last verified REMOTE remains M1122 `668bd07c2fa3c3f820633db92b621f489256553c`; M1123 onward are held locally after denied create_commit pending new authorization.

**Remaining scope:** finite-level geometric/pro-etale presentation interfaces; independently specified generic Shimura source/action identification (not the model's own generic fibre with identity iso); genuine healthy-regular extension; arithmetic descent/reciprocity; M1 and Target M. No Noetherianity/smoothness of the infinite-level base, arbitrary-level smoothness/etaleness, or full target completion is claimed. All historical entries below remain preserved.

## Checked scope update: full represented algebraic action (2026-10-31, M1122)

The EXISTING full represented prime-to-p away-adelic GL2 group now acts by native automorphisms of the SAME original inverse-limit scheme over the ORIGINAL arithmetic ground. Published M1122 commit `668bd07c2fa3c3f820633db92b621f489256553c` is exact-remote verified. Actual inverse rational normal forms, genuine outer-unit matrix cancellation, rational scalar clearing and the checked positive-degree original word comparison prove choice-independence and arbitrary multiplication. Identity is proved from the trivial normal form. Transport uses the existing represented-affine-points multiplicative equivalence, not a substitute carrier. The action restricts exactly to the previously constructed whole represented integral action.

This closes the algebraic full nonintegral action, normal-form word-independence and arbitrary composition gap recorded below. The action fixes the original arithmetic ground; no old-CoordinateRing linearity, Noetherianity or smoothness of the infinite-level base is asserted. All accepted endpoints were checked with unchanged fixed caps and standard axioms only.

The full-action quotient interface for the existing compact opens below K(3) is also checked locally (M1123): its unchanged quotient schemes and projections satisfy the actual all-scheme universal property for the new full action, and the induced structure maps agree with the original arithmetic maps. A duplicate matrix-unit helper exposed by this integration was removed in favor of its canonical existing definition; all nine affected action consumers were rechecked.

**Remaining scope:** extension to ALL compact opens and its genuine all-scheme quotient universal property/limit presentation, independent generic Shimura source identification, higher-dimensional healthy-regular extension and arithmetic descent/reciprocity remain open. Finite possibly nonfree quotient actions must not be assigned freeness or arbitrary-target descent merely from their affine invariant rings. No full continuous-source, M1 or Target M completion is claimed. Only the explicit algebraic action gap above is superseded; all historical text below is preserved.

## Checked scope update: whole represented integral action and exact restrictions (2026-10-30, M1074–M1075)

The EXISTING whole represented integral GL2 subgroup now acts through native automorphisms over the ORIGINAL arithmetic ground on the SAME original inverse limit (M1074, commit `a02cac76d3c4f5eae5b4c4a1af6405a6f681e944`). Actual arbitrary-matrix finite-stage identity and multiplication, inverse-residue arithmetic and literal limit-projection extensionality produce the identity and contravariant multiplication laws. The native AutOver construction uses these proved laws and the proved ground square, not a supplied action or compatibility premise. Its projection readbacks are the constructed original-stage matrix maps; no replacement carrier or scalar structure is used.

This whole-integral action restricts EXACTLY to the previously constructed principal-three K3 action, and the actual represented unsigned swap J acts by the previously constructed S map (M1075, commit `de7459d30bda802a76e3ebd1e2f40b0c857a03e8`). The finite-stage equalities and literal limit projections are produced, not assumed. These comparisons concern the SAME underlying scheme morphisms over the original ground; they do not silently identify the earlier coordinate-linear automorphism type with the new ground-linear type.

This closes the K3-to-whole-represented-integral-action gap recorded in M1065 and the exact K3/J restriction gates. It neither asserts linearity over the OLD CoordinateRing point nor assigns Noetherianity or smoothness to the infinite-level base. The earlier explicit hypotheses for cyclic degree maps and restricted D intertwining remain unchanged.

**Remaining scope:** full nonintegral adelic word independence/composition/action, independent generic/source identification, higher-dimensional healthy-regular extension and arithmetic descent/reciprocity remain open. No full adelic action, full source, M1 or Target M completion is claimed. Only the specific whole-integral action and exact restriction gates above are superseded; all historical text below is preserved verbatim.


## Checked scope update: degree-group image and restricted S/D relations (2026-10-30, M1032–M1057)

**Publication state:** the checked backlog is now published and verified after renewed exact-destination approval. The SAME-limit S relation is verified at M1056 (`f10bcafdf49db393c39139d7ed97dc386c97b738`), and the restricted D relation at M1057 (`541443d1d84d17d8ccbe17a31c092dc50d6ffe36`). Earlier milestone notes recording cache-only status remain preserved as historical records; this paragraph records their subsequent publication.

The actual positive invertible-degree action extends through its group completion to automorphisms of the SAME original limit over the original ground (M1032, commit `36d3767dd310608404f65f25398989850055138e`). The original Noetherian ground hypothesis and degree units in CoordinateRing R remain explicit. The construction uses the commuting image subgroup, not a commutative-group structure on all automorphisms. Generator, fraction and S-T-S inverse readbacks are proved. The arithmetic degree group injects into rational units, with fraction a/b and equivalence to its actual image (M1043, commit `a6487a88ab218564b4a36b30f5e855fa318a3c4b`). This is not geometric action faithfulness or identification with all positive p-units/full adelic group.

Checked and published M1056 proves A_g followed by S = S followed by A_(JgJ) on the SAME original limit for the actual original principal-three action. The represented conjugation/residue and finite-stage square inputs are produced, not supplied. The original carrier and arithmetic ground are retained; this is not a rational-only or old-CoordinateRing-linear substitute.

Checked and published M1057 proves A_g followed by T_d = T_d followed by A_g′ from the literal integral relation Dg′=gD, D=diag(1,d), with BOTH g and g′ in the actual original represented principal-three subgroup. The arithmetic base, prime p≥5, degree d≥2 and unit d in the original CoordinateRing remain explicit. All finite-stage geometric comparisons, marking/classifier equations and finite relations are produced. This does NOT assert that D normalizes the entire principal-three subgroup, and does not invert d in the integral matrix relation. The cyclic map preserves the original ground rather than the old coordinate-ring structure.

**Remaining scope:** extension from principal-three K3 to the full represented integral GL2 action, full nonintegral adelic word independence/composition/action, independent generic/source identification, higher-dimensional healthy-regular extension and arithmetic descent/reciprocity remain open. No full source, M1 or Target M completion is claimed. Only the degree-image and restricted S/D relations explicitly described above are advanced; all historical text below is preserved verbatim.


## Checked scope update: actual cyclic degree multiplication on the original inverse limit (2026-10-30, M1024)

On the SAME original affine inverse limit, the original cyclic outgoing maps now satisfy T_e followed by T_d = T_(e*d) (M1024, commit `357d1bc3f79523dd36aa0147fee048d0ad0ae231`). The corresponding original finite-stage outgoing composition equals the direct product-degree map. The exact chosen-index, transition-normalized finite relation is produced internally before passing to the limit; it is not an extra hypothesis. Coefficient comparisons, full-three and ordered higher marking alignment, and classifier equations are likewise proved through the checked whole-family transport route, with the SAME quotients preserved by proved equalities.

The original Noetherian ground R, degree bounds e,d≥2 and units (e : CoordinateRing R), (d : CoordinateRing R) remain explicit. Neither Noetherianity of the infinite-level base nor linearity over the old CoordinateRing point is assumed. This adds the cyclic degree-multiplication law to the actual cyclic automorphisms and S involution already checked; it does not by itself construct an arbitrary adelic group action.

**Remaining scope:** arbitrary mixed adelic-word independence and the remaining full nonintegral adelic group relations/action, independent generic/source identification, higher-dimensional healthy-regular extension and arithmetic descent/reciprocity remain open. No full source, M1 or Target M completion is claimed. Only the specific finite-stage and SAME-limit cyclic degree-multiplication gates above are superseded; all historical text below is preserved verbatim.


## Checked scope update: actual cyclic automorphism of the original inverse limit (2026-10-30, M1005)

The original finite-stage four-map outgoing/swap composite now equals the actual ORIGINAL level transition. The twice-degree-raised index specialization produces the required finite T-S relation, instead of retaining it as a hypothesis. On the SAME original affine inverse limit, the original cyclic outgoing morphism T is consequently an actual isomorphism with inverse S followed by T followed by S (M1005, commit `3b8ab462b03da6cc96045316a13e08e101d8a414`). Both inverse laws and the isomorphism over the original arithmetic ground are proved. This uses the already proved SAME-limit S involution, not an action on a replacement carrier.

The original Noetherian ground R, degree d≥2 and unit(d : CoordinateRing R) hypotheses remain explicit. The infinite-level base is not assumed Noetherian or smooth, and T is not asserted linear over the OLD CoordinateRing point. The finite relation, target comparisons, marking alignment and inverse are produced; no finite T-S relation or inverse premise remains in the actual endpoint. This supersedes the finite T-S/cyclic-inverse gaps in the M989 status update, not every remaining action obligation.

**Remaining scope:** full nonintegral adelic group composition and relations, independent generic/source identification, higher-dimensional healthy-regular extension and arithmetic descent/reciprocity remain open. No full adelic action, full source, M1 or Target M completion is claimed. Only the specific finite T-S relation and SAME-limit cyclic automorphism gates above are superseded; all historical text below is preserved verbatim.


## Checked scope update: actual S involution and marked complementary quotient comparison (2026-10-30, M982–M988)

The exchanged-marking map S is now an actual involutive isomorphism of the SAME original inverse limit (M985, commit `3db4acb443ef94df024dc7d46884582281bda0cc`). The finite-stage coefficient and both generator equations after the two classifier changes are proved, yielding S²=id through the original limit projections. Its inverse is literally S. Only the original commutative-ring hypothesis is retained: no Noetherianity, alternate carrier, rational-only action, old CoordinateRing linearity or supplied inverse is introduced. This closes the S-involution gate, not invertibility of the cyclic outgoing map T or a full adelic action.

The SAME normalized complementary double cyclic quotient is genuinely isomorphic to the ORIGINAL curve, and the composite projection followed by this comparison is literal multiplication [d] (M982, commit `dfb6991ba9d1cd108a48a73a94be8f16912a71d9`). Both factors and inverse laws are constructed by actual descent, not supplied. This same comparison is a native group isomorphism with structural and origin compatibility derived (M983, commit `07fe45baf3b7aad95fbd6e9fb022f645799c8c6f`). The original Noetherian coefficient, unit, full-upper-basis and index hypotheses remain; this finite-family construction does not assert Noetherianity of the limit ring.

The produced higher sections map under that SAME comparison to literal [d*d]A and [d*d]B (M987, commit `e8f7092d1b9ce9dd3df31f7e0e6290c4b4eac9a1`). The final ordered full-three markings consequently map to [N]([d*d]A) and [N]([d*d]B) on the ORIGINAL curve (M988, commit `f3de3ffbfc253ca5c705b1942552e0852d1b1e8d`). Higher bases, lowering laws and marking alignment are produced, not extra assumptions. These are finite-family group/marking readbacks, not yet the original outgoing/S coefficient-stage identification.

**Remaining scope:** the actual finite T-S square and its coefficient-stage identification, the SAME-limit cyclic T inverse, full nonintegral adelic composition/action laws, independent generic/source identifications, higher-dimensional healthy-regular extension and arithmetic descent/reciprocity remain open. No full source, M1 or Target M completion is claimed. Only the specific S-involution and complementary finite-family group/marking gates above are superseded; all historical text below is preserved verbatim.


## Checked scope update: actual cyclic outgoing map on the original inverse limit (2026-10-30, M954–M956)

The chosen original finite-stage cyclic outgoing maps now commute with the ORIGINAL source and target level transitions (M954, commit `7f09c17a7888b335ead1fdd08389eb43f239641b`). Both higher generators are transported with the actual index ratio. The curve, native quotient group, full-three marking, higher labels, new coefficient classifier and point-specification comparisons are produced internally, not supplied as alignment or comparison hypotheses. This supersedes the finite-stage varying-source coherence gap stated in the M935 update, and only that gap.

These outgoing maps preserve the original arithmetic ground, not the old coordinate-ring point. The original Noetherian ground, unit-level, degree/bound and index-equation hypotheses remain explicit. No Noetherianity or smoothness is assigned to the infinite-level coefficient ring.

The actual cyclic outgoing morphism on the SAME original inverse limit is now constructed (M956, commit `cb5f3c9318186db82a085958128388ffc45ea516`). Its cone is produced from the original degree-raised indices and compatible finite-stage outgoing maps, not supplied or replaced by another tower. The exact projection equations, uniqueness and ORIGINAL arithmetic-ground square are proved. The original coefficient ground is Noetherian, d is a unit in CoordinateRing R and d≥2; no Noetherianity of the limit ring or linearity over the old coordinate-ring point is asserted.

**Remaining scope:** invertibility and composition/action laws for this actual limit map, the full nonintegral adelic action, independent generic/source identifications, higher-dimensional healthy-regular extension and arithmetic descent/reciprocity remain open. No full source, M1 or Target M completion is claimed. Only the specific cyclic finite-stage coherence and same-limit morphism gates above are superseded; all historical text below is preserved verbatim.


## Checked scope update: original outgoing cyclic maps and native group base change (2026-10-30, M921–M934)

A single original full d·(3N) intrinsic basis now produces the SAME cyclic quotient's full-three marked family, its NEW ground-algebra classifier and marked comparison, together with the full 3N basis on that same quotient (M921, commit `96ef53d8232ea6979d6adedc7f883a520580994d`). The lower basis, chosen-generator alignment, target model, torsion étaleness, kernel and coverage are produced, not supplied. The original elliptic cubic, explicit Noetherian coefficient ring, unit/bound hypotheses and Type 0 scope remain.

Applying this to the literal original finite stage D_j, with j=d·(3N) and i=3N, produces the actual cyclic outgoing scheme morphism from D_j to D_i (M930, commit `b1c43e68c0dee6d915128dd3358cfc05d70e52e8`). Its named map has exact generator equations and the genuine ORIGINAL ground-ring square (M932, commit `ce97039356b2174bbdcd5e6b4b0cdc519a385169`). The classifier/coefficient map is NEW: this is not asserted to be linear over the old coordinate-ring structure. No target, classifier, compatible lower model or alignment is an extra input. Finite-stage Noetherianity is derived from the original ground assumptions, not assigned to the inverse-limit ring.

The SAME cyclic quotient now commutes with arbitrary coefficient base change by an actual native group isomorphism, using the original quotient group's native baseChange structure (M934, commit `5ea08a4ac344f702e54c3b729c331a017e7c2e95`). The quotient, structural, zero, multiplication and original-section readbacks are derived; no comparison or group-compatibility premise is supplied. No flatness or Noetherianity of the coefficient map is required for this base-change result. It does not identify a replacement group or silently change the scalar action.

**Remaining scope:** varying-source/level coherence for the outgoing maps, the full nonintegral adelic action, independent generic/source identifications, higher-dimensional healthy-regular extension and arithmetic descent/reciprocity remain separate. The Noetherian hypothesis of the target abelian/marked-classifier construction is not removed by the unrestricted coefficient base-change comparison. No infinite-base smoothness, finite-level extension property, M1 completion or Target M completion is claimed. Only the specific outgoing-map and native quotient base-change gates above are superseded; all historical text below is preserved verbatim.


## Checked scope update: original lifting and actual Noetherian cyclic abelian quotient (2026-10-30, M900–M905)

The original global square-zero test-lifting theorem is now checked (M900, commit `4075a48167c9521271ee83fc48ad2945a6ca4874`). Given finite presentation of R→B, an étale faithfully flat B→A and smooth R→A, it produces the lift of the original test map B→C/I. The étale faithfully flat cover, local lift, actual overlap cocycle, Hom-Amitsur correction and descent are constructed internally. No target smoothness, projective cotangent module, pre-existing B→C action or supplied correction is assumed.

The native general `Algebra.Smooth` descent theorem is now checked (M901): finite presentation of the target algebra together with an étale faithfully flat smooth source yields smoothness, using the produced lifting rather than a projective-cotangent shortcut. Applying it to the actual invariant chart algebras proves the SAME glued cyclic target smooth over the original explicitly Noetherian coefficient ring R (M903, commit `3069e55b5817fedf742a88d7570520ce990bc3db`).

The SAME target now has a produced `AbelianSchemeCore` and relative dimension one, with literal original group, carrier and structural-map readbacks (M905, commit `e1c4abfd5676c202762b287f23e21bba1a8cee5b`). The original elliptic cubic, n ≥ 2, invertible n, full intrinsic basis, Type 0 scope and Noetherian R remain explicit. No target smoothness, target abelian model, chart-freeness or descent result is supplied as an extra input. This closes the previously pending target-smoothness and abelian relative-one gates precisely over the stated Noetherian base.

**Remaining scope:** extending these conclusions to unrestricted or inverse-limit coefficient bases, the final native coefficient base-change comparison, the full nonintegral adelic action, independent source/generic identifications, higher-dimensional healthy-regular extension and arithmetic descent/reciprocity remain separate. No infinite-base smoothness, finite-level extension property, M1 completion or Target M completion is claimed. Only the named test-lifting and Noetherian cyclic target geometry gates are superseded; all historical text below is preserved verbatim.


## Checked scope update: actual global cyclic quotient map and group (2026-10-30, M860–M873)

Starting with the original native elliptic cubic, n ≥ 2, invertible n and the original full intrinsic basis (the checked construction is Type 0), the actual stable affine charts and their invariant quotients have been glued over the SAME coefficient base. The original cubic now maps to that SAME produced target by a genuinely finite étale surjective morphism, with literal native chart and base readbacks and no supplied global map, cartesian squares or finiteness premises (M860, commit `11669b90a0f12b9203876caaa60867ce46fcc6be`).

The entire kernel pair of this actual projection is identified scheme-theoretically with the coproduct of the inverse-labelled original translation graphs (M863, commit `4300b7e808ee24b508eee2acc0a5bd8c31167c65`). Chart coverage and disjointness are derived; this is not merely a point-pair bijection. The SAME target then receives a native commutative group structure, and the literal projection is a native group morphism over the base with all multiplication-by-k readbacks (M864, commit `3ccd1855bd1a01451dd760cbb62f8148fa34fba3`). No global group, kernel relation or invariance is supplied as an additional premise in this original-only application.

The target structure map is universally closed (M861) and separated (M866, commit `cde5d5f6396cf3d0576ea1b11f75634f76089728`), with the actual closed relation and descent squares produced. Over an explicitly Noetherian coefficient ring R, local finite type is separately proved using native Artin–Tate and actual finite-over-invariants results, and hence the SAME quotient is proper (M870, commit `95fc9242e9a797c097227963a99f90b8f33b7858`). Local finite presentation of the SAME target is also proved over this explicitly Noetherian R (M873, commit `5c544c91a81a173d95f064418fdd7f770a4dc6aa`). Noetherianity is retained, not discharged; universal closedness plus separatedness alone is not substituted for properness. Unrestricted-base local finite presentation/type and properness, smoothness, relative dimension, ellipticity and the final elliptic-isogeny packaging remain pending. The actual scheme kernel of the SAME original projection is now isomorphic to n copies of the base, with literal inverse-labelled original-section and base readbacks (M867, commit `afe6d046fc2aae528abee72288a6ea32cb4d6c28`). This splitting is produced, not assumed; the actual projection is separately proved to satisfy q.finrank = n at EVERY target point by native fibre-scheme graph trivialization and base change, not point counting (M871, commit `3482975470bf40ae2411164eeba99c69780735e7`). Final elliptic-isogeny packaging remains distinct.

The SAME target has geometrically connected fibres, derived from the actual surjective projection and original geometry (M868, commit `20bd06aec8d1c24131768e8ed5b7b07b79b53ade`). This does not by itself assert target smoothness or properness without the separately stated Noetherian result.

**Remaining scope:** the remaining target smoothness/relative-dimension/ellipticity and unrestricted-base finiteness obligations, the true whole nonintegral adelic action/full source construction, higher-dimensional healthy-regular extension, independent generic/source identifications and arithmetic descent/reciprocity remain separate. No smooth finite presentation of the infinite-level base, finite-level extension property, M1 completion or Target M completion is claimed. This section supersedes only the specific cyclic quotient geometry/kernel/degree gates named above; all historical text below is retained verbatim.


## Checked scope update: cofinality, finite quotients and original principal-three action (2026-10-30, M776–M823)

The actual principal congruence subgroups are now proved cofinal in the original compact-open topology, retaining the original prime hypothesis p ≥ 5 (M776; arithmetic-index connector M778). This closes that named cofinality gate; it does not identify an independently supplied full source or generic model with the constructed system.

The original prescribed finite transitions now carry their produced constant reduction-kernel actions and actual scheme graph isomorphisms, giving genuine finite étale torsors (M779). Invariant maps descend uniquely to arbitrary scheme targets along the actual transitions, with no separated-target or supplied quotient-package premise (M780). For subgroups of the finite reduction kernel, the literal invariant algebra and its upper-stage projection are finite étale, and the projection is surjective (M805/M810). The actual subgroup graph scheme isomorphism is separately proved (M814), and the same projection is a categorical quotient for arbitrary scheme targets by genuine descent (M815), without target separation.

The ORIGINAL represented principal-three subgroup now acts by automorphisms over the base on the SAME constructed limit (M791), with exact finite-stage inverse-residue readbacks (M792). Its residual homomorphism is an algebraic group equivalence with the full coherent finite-kernel group on the original index (M809), not just an injected abstract replacement. No topological equivalence or geometric faithfulness is asserted here. Each actual limit projection is flat and surjective (M796), and its actual scheme diagonal is flat (M808); these are proved properties, not a supplied weak-étale axiom. Actual K(i)-action invariance and flat action graphs are checked (M813); the actual K(i) geometric orbit and flat-surjective graph cover are now produced (M819). This is a genuine scheme epimorphism, not a reduced-point shortcut. The SAME finite stage is now proved to be the categorical quotient of this SAME limit by the ORIGINAL K(i), for arbitrary scheme targets (M820, verified commit `727599daddf2eaf3cc9570be8ec6de558714cf4c`). The actual projection, affineness, flatness, surjectivity and descent inputs are produced, not supplied as a quotient package.

For an actual subgroup U with K(i) ≤ U ≤ K3, the same limit now has its genuine categorical quotient by U (M821, verified commit `f5d200a54c455c61caff12c3579d95a8db9c38ee`); finite-stage invariance and the quotient are derived rather than supplied. Canonical isomorphisms now compare the quotients from any two original cofinal levels, without an ordering or supplied comparison premise (M822). For every original compact-open U ≤ K3, the required index is now chosen by the proved cofinality theorem: the actual U quotient and its canonical comparison with any cofinal-index construction are produced (M823, verified commit `72fb88c2146b09366232421b2837b4e4a8a904e2`).

**Remaining scope:** the full nonintegral adelic action and compatible quotient constructions beyond this below-K3 scope, independent generic/source identifications, higher-dimensional healthy-regular extension and canonical arithmetic descent/reciprocity remain separate obligations. No full source theorem, finite-level extension property, smooth finite presentation of an infinite-level base, M1 completion or Target M completion is claimed. This update supersedes only the specifically closed gates above and preserves all historical text below verbatim.


## Checked scope update: actual pro-étale limit and prescribed arbitrary-level stages (2026-10-30, M749/M759–M770)

The actual prescribed **three-power** inverse limit now has a proved flat and surjective map to its coefficient base and a `ProEtaleRealization` with the actual finite transition maps (M749). The checked sources are `UniversalPrescribedOverLimitCone.lean`, `UniversalPrescribedLimitFlat.lean`, and `UniversalPrescribedProEtaleRealization.lean` under `RequestProject/Vasiu/`. This closes the specific limit-flatness/pro-étale packaging gate left pending in the M747 section below; its unique DVR point-extension theorem and original scalar/DVR/unit hypotheses are unchanged.

Separately, for arbitrary invertible levels divisible by three, the **same original chosen universal Drinfeld package** now yields prescribed-lower-three stages that are genuinely finite étale and surjective (M759). The prescribed original ordered markings are retained. Basis existence, geometric fibres and flatness are produced, not added as assumptions. The checked sources are `OriginalPrescribedDrinfeldOpenCut.lean`, `OriginalPrescribedDrinfeldGeometricPoint.lean`, `OriginalPrescribedDrinfeldSurjective.lean`, and `OriginalPrescribedDrinfeldFiniteEtale.lean` under `RequestProject/Vasiu/`. The subsequent checked construction uses the original three-divisible invertible-integer divisibility index itself, not a substitute sequence: its actual transition maps are finite étale and surjective, its literal ring colimit yields the scheme inverse limit, and the same limit-to-base map is flat and surjective with a finite-transition pro-étale realization (M764–M770). This is an integer-level indexed construction, not an identification with the independent full compact-open tower. The final M770 importer passed in 59.11 seconds; verified commit `59863ebec2b05fad7c0551b79f8a4608d1cd1990` retains the exact four source/probe/importer bundles. Exact checked commits are M749 `ef3a70d3054294fde5e18cd4a48c1237374937d9` and M759 `145ba5ad69f6113fad3334e5ecedfdaf8d6fae74`.

**Remaining scope:** identifying the resulting system with the original full compact-open/prime-to-p source, actual finite-level torsor/quotient identifications and the full nonintegral adelic action, the genuine higher-dimensional healthy-regular extension property, remaining original source/consumer identifications, and canonical arithmetic descent/reciprocity remain open obligations. No smooth finite presentation of an infinite-level base, full source theorem, finite-level EP, M1 completion or Target M completion is claimed. This update supersedes only the named pending gates above; all historical text below is retained verbatim.


## Actual prescribed three-power tower: unique DVR point extension (2026-10-29, M745–M746)

The **same constructed prescribed three-power tower** now has finite étale surjective stages and all order-transition maps, with literal coefficient maps and ordered marking readbacks. Its affine inverse limit is `prescribedThreePowerLimitScheme R0`, constructed as the spectrum of the corresponding ring colimit with its actual limit cone. The pulled-back universal family is an abelian scheme of relative dimension one and carries coherent full positive three-power bases; the level-one basis is also derived. The actual limit-to-coefficient-base map is surjective. These are the specific constructions checked in M700–M744, not an identification with an independently supplied tower.

For a DVR `R` with fraction field `K`, compatible original ground-ring scalar maps, and **2 and 3 units in R**, every over-ground `K`-point of this actual limit extends **uniquely** to an over-ground `R`-point. The theorem produces the good-reduction abelian model, integral full-three marking, coefficient map, finite-stage proper lifts and coherent limit lift; none of those are supplied as extra model or extension hypotheses. The native source is `RequestProject/Vasiu/UniversalPrescribedLimitDVRPointExtension.lean` (M745), and uniqueness is `prescribedLimitPoint_existsUnique_DVR_extension` in `RequestProject/Vasiu/UniversalPrescribedLimitDVRPointUnique.lean` (M746). The literal generic restriction and original ground scalar square are preserved. Exact focused source/importer receipts and standard-axiom readbacks are published with those milestones; M746 is commit `c0bda0c79e22cc5a9a279b56d2822f5c2992048d`.

**Remaining scope:** actual limit flatness and its pro-étale-cover packaging are the next checked-provider application, not a consequence of smoothness of the family morphism. This three-power tower has not been identified with the independent full prime-to-p source. The DVR theorem is not a higher-dimensional healthy-regular extension property, nor a finite-level EP assertion. Full prime-to-p compatibility, healthy-regular extension, the remaining original source/consumer identifications, and canonical arithmetic descent/reciprocity remain separate obligations. No smooth finite presentation of the infinite-level base, general-dimensional abelian theorem, M1 completion or Target M completion is claimed.

This section supersedes older open-status wording **only for the named actual three-power constructions and the stated DVR point-extension theorem**. All historical sections below are preserved verbatim; their broader full-tower, healthy-regular and reciprocity obligations are not erased.


## Actual invariant residue on principal-parts pushforward sections (2026-10-11)

The original identity chart now retains one and the same regular affine parameter through its split augmentation, the original identity stalk, and the actual Taylor homomorphism. Repeated division, Taylor coefficients, and the full Taylor map commute with augmentation-preserving algebra maps carrying that regular parameter to its regular image.

Multiplication by the actual formal invariant-differential factor gives a well-defined residue functional on the original finite augmentation-ideal quotients. Its value is the literal coefficient-minus-one Laurent residue, and it is surjective because the produced differential factor is a power-series unit. The argument works over the original coefficient ring without a characteristic-zero assumption.

The original principal-parts sheaf is now attached to that residue. On the same produced regular identity chart, a positive-divisor frame is constructed from the actual ideal equation, and an explicit linear equivalence identifies sections of the actual principal-parts pushforward with the original jet quotient. The representative equation retains the actual sheaf projection of a scalar multiple of that produced divisor frame. Consequently the original invariant differential produces a surjective residue functional on actual principal-parts pushforward sections of every positive length, with its values given by the original stalk Taylor/Laurent expression.

7 exact source checks and 10 standard-only axiom reports are preserved in verification/actual-principal-parts-residue-20261011. Focused local checks retained one Lean process, 6500 MB and 180 seconds per source; no hosted CI or global audit was run.

The immediate global target is to prove that this actual residue vanishes on principal parts of original global positive-divisor sections. Together with surjectivity, that would prove the positive lower bound on the genuine connecting image. The converse, residue-zero principal-part lifting, remains necessary for the upper bound one. Neither global direction is proved by the present local residue construction. Parameter independence, global residue reciprocity, H1 rank/vanishing, relative Riemann-Roch and arbitrary cohomological base change remain open. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry and the stated extensible-pair property.

## Actual invariant differentials and literal formal residues (2026-10-11)

The original global invariant differential is now transported to a basis of the original identity stalk's algebraic Kähler module over the original affine base-section field. The proof restricts the produced global section, uses the actual affine differential comparison, and localizes that literal basis along the original germ map. No stalk frame is assumed.

The formal derivative of the already-proved actual Taylor homomorphism is a derivation of the original local ring. Its universal Kähler lift sends the actual parameter differential to one. For the produced original invariant frame, the resulting formal differential factor is proved to be a power-series unit, without characteristic-zero or completeness assumptions. The original coefficient of the parameter differential in that frame is also proved to be a unit whenever the actual augmentation kernel is the maximal ideal.

The finite-jet coefficient equivalence is now proved to agree with repeated Taylor coefficient extraction on every original ring element. Consequently the genuine finite-jet top-coefficient trace is exactly the coefficient-minus-one residue of the corresponding literal Laurent differential expression. Formal Laurent derivatives have residue zero in every characteristic. The target here is the module of formal differential coefficients; algebraic differentials of the Laurent-series field are not identified with continuous formal differentials.

5 exact source checks and 9 standard-only axiom reports are preserved in verification/actual-taylor-differential-residue-20261011. Focused local checks retained one Lean process, 6500 MB and 180 seconds per source; no hosted CI or global audit was run. Unchecked same-chart refinement and Taylor-naturality drafts are excluded.

The next attachment retains the same affine parameter through the actual stalk map and principal-parts presentation. Coordinate independence, the global residue theorem and the residue-zero principal-part lifting converse remain open. Both the positive connecting-image lower bound and its upper bound one remain unproved, as do the H1, relative Riemann-Roch and arbitrary cohomological base-change conclusions. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry and the stated extensible-pair property.

## The actual original identity-stalk Taylor embedding (2026-10-11)

The original identity stalk now has a proved injective formal Taylor homomorphism into power series over its original affine base-section field. It sends a produced regular uniformizer to X, preserves the original structural constants, and has degree-zero coefficient equal to the original identity-section evaluation on every actual affine germ.

The coefficients are the actual augmentation after repeated canonical parameter division. The divided remainder's product rule proves the Cauchy coefficient formula and hence multiplicativity. Vanishing of every coefficient forces membership in every power of the actual augmentation ideal; local Krull intersection proves injectivity. No completeness, chosen formal embedding, global carrier integrality or characteristic-zero hypothesis is assumed.

4 exact source checks and 7 standard-only axiom reports are preserved in verification/actual-identity-stalk-taylor-20261011. Focused local checks retained one Lean process, 6500 MB and 180 seconds per source; no hosted CI or global audit was run. Unchecked finite-jet comparison and differential-residue drafts are excluded.

The next step identifies the original Kähler differential through the formal derivative of this actual map, retaining the original invariant differential frame. Algebraic differentials of a Laurent-series field are not identified with continuous formal differentials. This checkpoint does not prove affine punctured-curve geometry, coordinate-independent differential residues, the global residue theorem or the residue-zero principal-part lifting converse. Both the positive connecting-image lower bound and its upper bound one remain unproved, as do the H1, relative Riemann-Roch and arbitrary cohomological base-change conclusions. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry and the stated extensible-pair property.

## Actual identity-stalk augmentation and parameter division (2026-10-11)

The original identity stalk now has an actual split augmentation to the original affine base-section field. Its value on every actual germ agrees with the geometric identity-section augmentation, it splits the structural constants, and its kernel is exactly the maximal ideal of that original stalk. This is constructed from the genuine affine localization, without assuming a coefficient retraction on the stalk.

A second checked local algebra endpoint constructs the literal division equivalence for a regular principal augmentation kernel. It decomposes every element uniquely as its actual augmentation value plus the parameter times a linear divided remainder. This is the first coefficient extraction step for the formal local expansion, rather than a selection of unrelated finite-jet bases.

3 exact source checks and 6 standard-only axiom reports are preserved in verification/actual-identity-stalk-augmentation-20261011. Focused local checks retained one Lean process, 6500 MB and 180 seconds per source; no hosted CI or global audit was run. The unfinished product-rule and Taylor-series drafts are excluded.

The next step is the actual multiplicative Taylor map on the original identity stalk, then its differential-residue attachment. This checkpoint does not prove global source integrality, affine punctured-curve geometry, coordinate-independent differential residues, the global residue theorem or the residue-zero principal-part lifting converse. Both the positive connecting-image lower bound and its upper bound one remain unproved, as do the H1, relative Riemann-Roch and arbitrary cohomological base-change conclusions. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry and the stated extensible-pair property.

## The actual original identity stalk is a DVR (2026-10-11)

The original identity stalk of the smooth relative-dimension-one abelian scheme over an arbitrary field is now proved to be a discrete valuation ring. Its uniformizer is the literal germ of the produced regular identity equation, and its maximal ideal is proved to be generated by that germ.

The local algebra proof starts with Krull intersection in a Noetherian local ring, before introducing any domain instance. Every nonzero element is proved to be a power of the regular parameter times a unit, which gives the domain property and then the DVR property. No global integrality hypothesis is imposed on the original carrier or affine chart.

The geometric attachment first identifies the actual field-valued section's ideal with the affine prime of its original image point. The actual affine stalk localization theorem transports the produced regular equation to the original stalk. The intermediate literal localization at the actual augmentation ideal is also proved to be a DVR.

5 exact source checks and 10 standard-only axiom reports are preserved in verification/actual-identity-stalk-dvr-20261011. Focused local checks retained one Lean process, 6500 MB and 180 seconds per source; no hosted CI or global audit was run.

This supplies the genuine local ring for the next formal-completion and differential-residue construction. It does not prove global source integrality, affine punctured-curve geometry, coordinate-independent differential residues, the global residue theorem or the residue-zero principal-part lifting converse. Both the positive connecting-image lower bound and its upper bound one remain unproved, as do the H1, relative Riemann-Roch and arbitrary cohomological base-change conclusions. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry and the stated extensible-pair property.

## Perfect literal product traces on original identity thickenings (2026-10-11)

The top coefficient in the accepted regular-parameter coordinates is now a linear functional on the actual ideal-power quotient. Multiplication in that original quotient followed by the functional gives a bilinear pairing. Its matrix on the actual parameter monomials is the reverse identity, and this computed matrix proves that the pairing induces an isomorphism to the actual module dual, over any commutative coefficient ring.

One produced original affine identity chart now supplies these perfect product traces on every positive-length identity thickening, with the same original regular parameter, augmentation and coefficient algebra. The theorem explicitly identifies the pairing with the actual quotient product and its values on all parameter monomials. It does not define the pairing by an arbitrary basis choice.

3 exact source checks and 5 standard-only axiom reports are preserved in verification/actual-identity-jet-product-trace-20261011. Focused local checks retained one Lean process, 6500 MB and 180 seconds per source, with no hosted CI or global audit.

This is local algebraic duality of the actual finite thickening. Coordinate-independent differential residues, the global residue/trace theorem, and residue-zero principal-part lifting remain unproved. A global residue theorem with a nonzero actual residue functional would supply the still-missing positive lower bound for the connecting-image rank. The upper bound of one additionally requires the algebraic Mittag-Leffler converse or genuine global Serre duality. The published elementary bounds are on positive-divisor H0 and the upper bound dim image(delta_n) ≤ n; they do not yet prove nonzero delta. Thus H1 rank, positive-divisor H1 vanishing, connecting-image dimension one, expected pushforward ranks, arbitrary cohomological base change and relative Riemann-Roch remain open. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry and the stated extensible-pair property.

## Actual Serre Hom side for positive identity divisors (2026-10-11)

The original sheaf bidual evaluation is now constructed on every subopen and proved invertible from actual local frames. Applying it to the produced frames of powers of the actual identity ideal identifies the dual of O(n[e]) with the original negative ideal-power module. This comparison and the previously proved negative-divisor vanishing apply over the integral bases in their exact theorem statements.

For the original proper smooth relative-dimension-one abelian curve over an arbitrary field, actual covariant local-Hom functoriality and the produced invariant differential frame identify Hom(O(n[e]), Omega) with the literal ideal-power tensor differential sheaf Omega(-n[e]). The actual global section module is zero for n > 0, and every original sheaf morphism O(n[e]) to Omega is zero. These results discharge the geometric Hom-side input without assuming a perfect pairing or any H1 conclusion.

5 exact source checks and 11 standard-only axiom reports are preserved in verification/actual-serre-hom-side-20261011. Only focused local checks ran, with one Lean process, 6500 MB and 180 seconds per source; no hosted CI or global audit was invoked.

The genuine arbitrary-field algebraic curve Serre trace and perfect pairing on actual Ext(unit, M) remain open. Therefore H1 rank, positive-divisor H1 vanishing, connecting-image dimension one, relative Riemann-Roch, expected pushforward ranks and arbitrary cohomological base change remain unproved. The local jet product trace being developed separately is not a global residue theorem. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry and the stated extensible-pair statement.

## Original differential sections and negative differential twists (2026-10-11)

For the original smooth relative-dimension-one abelian scheme over an arbitrary field, the produced global differential frame now identifies the actual differential section module with the original base field. The proved original global-function theorem therefore gives dim H0(Omega) = 1. Pullback at the actual identity is injective on original global differential sections.

The original ideal-power module tensored with the original differential sheaf is now constructed as an actual module sheaf. Its pointwise tensor presheaf is proved to be a sheaf using the produced global frame. Sections on every open identify with the actual negative-divisor sections. Thus H0(Omega(-n[e])) = 0 for every positive n, without any Serre-duality or H1-vanishing premise.

5 exact local source checks and 11 standard-only axiom reports are recorded in verification/actual-differential-sections-20261011. The original global functions and negative-divisor sources are reused unchanged. No hosted CI or repository-wide audit was run; all checks retained one Lean process, 6500 MB, and 180 seconds per source.

The exact remaining algebraic curve-duality obligation is documented in docs/VASIU_CURVE_DUALITY_FRONTIER.md. The related complex-fibre analytic Serre pairing is not an arbitrary-field algebraic duality producer. Actual H1 rank, positive-divisor H1 vanishing, connecting-image dimension one for positive n, positive-divisor local freeness and expected ranks, arbitrary and higher-cohomology base change, relative Riemann-Roch, and arbitrary-family Weierstrass presentation existence remain open. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry and the specified extensible-pair statement. Canonical-model comparison, full Hecke action, CM reciprocity, and healthy-regular extension remain separate.

## Actual obstruction-image finite presentation and numerical bounds (2026-10-11)

For the original abelian curve over a locally noetherian affine base, one produced original affine neighborhood of each base point makes the image of the actual derived connecting obstruction a finitely presented module for every nonnegative divisor multiplicity. Reducedness of the base is not needed for this image statement. The coefficient action is the original base action on the actual Ext group. This is a local section-module result; no rank of the full H1 is supplied.

For the original abelian curve over a field, the actual positive-divisor section dimension lies between 1 and n+1, and the dimension of the genuine connecting image is at most n. The structural constant map is proved injective. The expected section dimension n is equivalent to the actual image having dimension one, by the already checked exact dimension-defect formula. This equivalence isolates the remaining geometric rank theorem; it does not assert either side for positive n.

2 exact local source checks and 4 standard-only axiom reports are recorded in verification/actual-obstruction-image-bounds-20261011. The preceding derived-restriction and numerical-defect sources are reused unchanged. No hosted CI or repository-wide audit was run; all checks retained one Lean process, 6500 MB, and 180 seconds per source.

H1 rank, connecting-image dimension one for positive n, positive-divisor local freeness and expected ranks, arbitrary and higher-cohomology base change, relative Riemann-Roch, and arbitrary-family Weierstrass presentation existence remain open. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity, and healthy-regular extension remain separate.

## Actual derived restriction and the field-level dimension defect (2026-10-11)

Literal restriction of module sheaves along an open immersion is additive and preserves finite limits and colimits. The constructed derived Ext groups therefore have an actual restriction map, using the canonical unit-sheaf comparison. This map is natural in the coefficient sheaf; in degree zero it is exactly the original restriction of sections.

The exact-functor map on derived Ext preserves composition and degree-zero morphisms. It also takes the genuine extension class of a short exact sequence to the genuine extension class of its mapped sequence. The proof identifies the connecting arrow by the distinguished-triangle axiom, full faithfulness of single complexes in degree zero, and the original epimorphism. No uniqueness or exactness premise is supplied by the user.

Consequently the actual connecting obstruction commutes with open restriction on literal sections. In particular, the original identity principal-parts Ext obstruction restricts to the already constructed obstruction on every original open subscheme, with its actual restricted unit coefficients. This relates the existing global and open obstructions by a derived-category map rather than merely comparing their zero loci.

For the original abelian curve over any field, the actual positive-divisor section module and the image of its genuine derived obstruction satisfy the unconditional formula

  dim H0(O(n * e)) + dim(image of delta_n) = n + 1.

The dimensions are over the original global coefficient ring of Spec K, canonically isomorphic to K. The proof turns the produced nonempty principal-parts neighborhood into the whole field base, obtains its actual basis indexed by Fin n, proves injectivity of the original structural constants, and applies rank-nullity to both maps of the actual section sequence. The full H1 is neither assumed finite-dimensional nor assigned a rank. For positive n, the expected section dimension n is now reduced numerically to the remaining assertion that the actual connecting image has dimension one.

12 exact local source checks and 17 standard-only axiom reports are recorded in verification/actual-derived-restriction-field-defect-20261011. Previously published affine models, localization, and obstruction sources are reused unchanged. No hosted CI or repository-wide audit was run; all checks retained one Lean process, 6500 MB, and 180 seconds per source.

H1 rank, connecting-image rank, positive-divisor section local freeness and expected ranks, arbitrary and higher-cohomology base change, relative Riemann-Roch, and arbitrary-family Weierstrass presentation existence remain open. The numerical defect formula and derived restriction do not establish the missing H1/image ranks or any base-change statement. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity, and healthy-regular extension remain separate.

## Canonical finitely presented affine models of the actual pushforward (2026-10-11)

The original positive-divisor pushforward on each produced canonical affine base chart is canonically the tilde of its own actual global-section module. The actual counit is an isomorphism: its basic-open components are the unique equivalences of the proved localizations, and their inverse extends by the sheaf axiom. The coefficient action and the canonical affine chart are retained. This comparison holds over locally noetherian affine bases without reducedness.

Over reduced locally noetherian affine bases, one constructed neighborhood of each base point works simultaneously for every nonnegative divisor multiplicity. On that same neighborhood, both the original section module and the canonical chart's actual global-section module are finitely presented, and the actual counit is an isomorphism. The proof uses a single original principal-parts coefficient chart to supply finiteness and denominator clearing. No separately chosen neighborhoods are identified. The semilinear identity between original sections and canonical-chart sections uses the actual ring isomorphism of the chart, and finite presentation follows from the noetherian base ring.

10 exact local source checks and 13 standard-only axiom reports are recorded in verification/actual-finitely-presented-affine-models-20261011. Earlier localization sources are reused unchanged. No hosted CI or repository-wide audit was run; all checks retained one Lean process, 6500 MB, and 180 seconds per source.

H1 rank, connecting-image rank, positive-divisor section local freeness and expected ranks, arbitrary and higher-cohomology base change, relative Riemann-Roch, and arbitrary-family Weierstrass presentation existence remain open. A finitely presented affine model does not by itself prove flatness, freeness, or a cohomological rank. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity, and healthy-regular extension remain separate.

## Actual whole-preimage localization of positive-divisor sections (2026-10-11)

For the original smooth relative-dimension-one AbelianSchemeCore over a locally noetherian affine base, each base point has a produced affine neighborhood on whose entire preimage the actual positive-divisor sections localize at every original function. The compact two-frame cover, local numerators, common denominator, overlap power correction, and glued numerator are constructed from the original geometry. Vanishing after restriction is exactly power torsion. The resulting localization uses the literal original restriction map and actual scalar action. The actual pushforward module on the original base then satisfies localization at each original base coefficient, with its literal pushforward restriction map and base structure-sheaf action. The proof transports numerator and power-torsion statements through the actual preimage/basic-open equality. A separate checked algebra lemma transports localization along a coefficient homomorphism by restricting scalars. This holds for every nonnegative divisor multiplicity and does not require a reduced base.

14 exact local source checks and 17 standard-only axiom reports are recorded in verification/actual-whole-preimage-localization-20261011. Existing published inputs are reused unchanged. The bounds remain one Lean process, 6500 MB, and 180 seconds per source. No hosted CI or repository-wide audit was run.

This establishes actual basic-open localization, not higher-cohomology base change. H1 rank, connecting-image rank, positive-divisor section local freeness and expected ranks, arbitrary base change, relative Riemann-Roch, and arbitrary-family Weierstrass presentation existence remain open. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity, and healthy-regular extension remain separate.

## Actual coefficient obstruction and section quotient (2026-10-11)

The original global functions act centrally on original module sheaves by their literal restrictions. This constructs the actual linear category over that original ring. The section-to-unit-morphism equivalence is linear for the same action, and the existing derived connecting map is proved linear by genuine scalar compatibility of Yoneda composition. The action transports along the actual structural pullback and top-open ring isomorphism to the original base coefficient ring on each whole preimage. The accepted compatible principal-parts bases then construct a genuine linear obstruction on finite coefficient vectors on every base subopen, with exactly the original positive-divisor lift criterion. Over reduced locally noetherian bases, the actual positive-divisor section quotient by original structural base functions is linearly identified with that derived kernel, with forward map equal to the original principal-part projection. The positive-section finiteness theorem also extends simultaneously to every affine base subopen.

Nine exact local checks and fourteen standard-only reports are recorded in
verification/actual-principal-parts-linear-derived-20261011.

The next missing geometry concerns the dimension and variation of the actual obstruction target and image. H1 rank, connecting-image rank, positive-divisor section local freeness and ranks, higher-cohomology base change, relative Riemann-Roch and arbitrary-family Weierstrass presentation existence remain open. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity and healthy-regular extension remain separate.

## Actual positive-divisor section finiteness (2026-10-11)

Over a reduced locally noetherian base, the actual structural pullback and original divisor projection form an exact base-linear section complex. The structural kernel is a copy of the base ring, and the image is a submodule of the actual finite principal-parts module. Noetherianity and exactness prove finite generation of the original positive-divisor sections. For each original base point, one produced affine neighborhood works for every nonnegative multiple of the identity divisor. No global principal-parts surjectivity, cohomology rank or cohomology vanishing is supplied.

Two exact local checks and three standard-only reports are recorded in
verification/actual-positive-divisor-finite-sections-20261011.

This proves finite generation on the produced affine base neighborhoods. Local freeness and its expected rank, restriction and higher-cohomology base change, H1 rank and connecting-image rank remain open. Relative Riemann-Roch and arbitrary-family Weierstrass presentation existence remain open. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity and healthy-regular extension remain separate.

## Actual open and whole-preimage derived obstruction (2026-10-11)

On every original open subscheme, the restricted actual identity-divisor sequence is short exact. The actual original principal-parts sections on that open define an additive derived Ext obstruction, whose vanishing is equivalent to an actual positive-divisor lift on the same original open. Over every base point, the constructed identity chart and its actual off-identity complement identify this derived obstruction on the whole base preimage with the literal Cech coboundary of the produced local lift. The target is the Ext group in module sheaves on that actual open, with coefficients in the literal restriction of the original unit sheaf.

Four exact local checks and six standard-only reports are recorded in
verification/actual-principal-parts-open-derived-20261011.

Linearity over the actual coefficient ring is the next local step. No rank assertion for H1, no connecting-image rank, and no automatic global liftability are assumed or claimed. Positive-divisor section ranks, higher-cohomology base change, relative Riemann-Roch and arbitrary-family Weierstrass presentation existence remain open. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity and healthy-regular extension remain separate.

## Actual derived principal-parts lifting obstruction (2026-10-11)

The original global sections of a module sheaf are additively and naturally identified with morphisms from the original unit sheaf. The actual short exact identity-divisor sequence constructs an additive connecting homomorphism from original global principal parts to Ext^1(O_A,O_A) in the original module-sheaf category. It is Yoneda composition with the extension class of that sequence. Its vanishing is proved equivalent to the existence of an original global positive-divisor lift. On an actual two-open cover with actual local lifts, the same vanishing is equivalent to the literal overlap difference being a coboundary of original regular functions. No cohomology rank or liftability premise is supplied.

Seven exact local checks and six standard-only reports are recorded in
verification/actual-principal-parts-derived-obstruction-20261011.

The constructed target is explicitly derived Ext in the original module-sheaf category. A separate comparison with any other packaged cohomology convention is not claimed. The actual-open/whole-base-preimage attachment is the next local step. H1 rank, connecting-map image rank, positive-divisor section ranks and higher-cohomology base change, relative Riemann-Roch and arbitrary-family Weierstrass presentation existence remain open. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity and healthy-regular extension remain separate.

## Actual Cech lifting criterion for principal parts (2026-10-11)

The actual divisor sequence is exact on original sections at its first two terms. Over a reduced locally noetherian base, every positive-divisor section with zero principal part comes from a unique original base function. Two original local lifts of the same principal part have a unique original regular overlap difference. For an actual two-open cover, a global positive-divisor lift exists if and only if this difference is the coboundary of original regular functions. The proof uses the original module-sheaf gluing axiom. Near every base point, the required cover and local lifts are produced from an affine identity chart and the zero lift off the original identity image, with no supplied global liftability premise.

Six exact local checks and seven standard-only reports are recorded in
verification/actual-principal-parts-cech-lifting-20261011.

This establishes an actual lifting criterion, not surjectivity onto all principal parts. The comparison of the explicit Cech obstruction with derived H1(O_A), its rank and connecting-map image, positive-divisor section ranks and higher-cohomology base change, relative Riemann-Roch and arbitrary-family Weierstrass presentation existence remain open. For positive n the expected principal-parts image has rank n-1, with the structural functions forming the rank-one kernel of positive-divisor sections. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity and healthy-regular extension remain separate.

## Actual principal-parts pushforward local frames (2026-10-11)

The pushforward of the actual principal-parts module P_n is finite locally free of rank n. For every point of the original affine base, one produced affine neighborhood works for all n: there are n original pushforward sections whose restrictions form a basis on every smaller base open. The proof refines the original identity chart over each affine base subopen, restricts the same regular identity parameter and positive-divisor frame, and identifies the inverse coefficient map with the literal projection of the truncated polynomial. Original restriction maps preserve these polynomials coefficientwise. The existing module-sheaf gluing theorem extends the compatible affine bases to arbitrary subopens.

Nine exact local checks and ten standard-only reports are recorded in
verification/actual-principal-parts-local-frames-20261011.

This closes compatible base-subopen frames for the actual principal-parts pushforward. It does not prove global lifting of principal parts into O_A(n[e]), nor finite locally free positive-divisor pushforward of its expected rank. H1(O_A), the actual connecting map, positive-divisor cohomology and base change, relative Riemann-Roch, and arbitrary-family Weierstrass presentation existence remain open. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity and healthy-regular extension remain separate.

## Actual identity-thickening action on principal parts (2026-10-11)

Every section of the actual nth identity ideal acts by zero, through its literal inclusion into the structure sheaf, on actual principal-parts sections over every original open. The proof is obtained from actual affine cokernel comparisons and sheaf separatedness. Consequently, on every original affine open, the actual principal-parts section module has the induced action of the original nth identity-thickening quotient ring. A residue class acts exactly as its original representative, and this action commutes with the literal affine section restrictions and the canonical quotient-ring restriction maps.

Six exact local checks and nine standard-only reports are recorded in
verification/actual-principal-parts-annihilator-20261011.

This establishes annihilation on every open and the actual affine quotient-ring action. It does not assert global lifting to the positive-divisor module. A compatible local sheaf frame on all base subopens, H1(O_A), positive-divisor section ranks, higher-cohomology base change, relative Riemann-Roch and arbitrary-family Weierstrass presentation existence remain open. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity and healthy-regular extension remain separate.

## Actual principal-parts support and pushforward sections (2026-10-11)

The original categorical principal-parts sheaf P_n vanishes on every open disjoint from the actual identity image. Its sections on the entire preimage of a base open restrict bijectively to any identity neighborhood containing that base identity. The restriction is linear over the actual base section ring. On a produced affine neighborhood of each base point, sections of the actual structural pushforward of P_n consequently have exactly n base coefficients. Restricting the inverse coefficient map to the original identity chart gives the actual sheaf projection of the truncated polynomial times the positive-divisor frame. The actual pushforward section module has a Fin n basis and is finite and free over that base section ring.

Nine exact local checks and eleven standard-only reports are recorded in
verification/actual-principal-parts-pushforward-20261011. The extension
across the complement uses actual sheaf gluing and local vanishing.

This establishes the actual pushforward section comparison. It does not assert global lifting to the positive-divisor module. A compatible local sheaf frame on all base subopens, H1(O_A), positive-divisor section ranks, higher-cohomology base change, relative Riemann-Roch and arbitrary-family Weierstrass presentation existence remain open. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity and healthy-regular extension remain separate.

## Actual affine principal-parts sheaf sections (2026-10-11)

The actual categorical principal-parts sheaf P_n now has literal sections C/(t^n) on produced original affine Cartier charts. The comparison is linear over the original coordinate ring and sends the original sheaf projection of a frame multiple to its residue coefficient. The evaluated original sequence is exact on these charts and the projection is surjective there. On a produced original identity chart over a base affine open, actual sections of P_n have exactly n base-ring coefficients, with inverse given by the original sheaf projection of the truncated polynomial times its positive-divisor frame.

Eleven exact local checks and twenty standard-only reports are recorded in
verification/actual-affine-principal-parts-sheaf-20261011. Exactness of
evaluation is derived on the original affine frame charts through the
tilde adjunction and the actual chart isomorphism; it is not an extra
cohomology assumption.

This proves affine local liftability and the actual sheaf-section comparison; global principal-parts liftability is not asserted. H1(O_A), positive-divisor section ranks, higher-cohomology base change, relative Riemann-Roch and arbitrary-family Weierstrass presentation existence remain open. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity and healthy-regular extension remain separate.

## Actual divisor short exact sequence and negative H0 vanishing (2026-10-11)

On an original abelian scheme of relative dimension one, the literal canonical map O_A to O_A(n[e]) is injective on every open and is a monomorphism of module sheaves. The actual categorical cokernel P_n therefore gives the short exact sequence 0 to O_A to O_A(n[e]) to P_n to 0 over any base. For n greater than zero, the actual global sections of O_A(-n[e]) vanish when the original carrier is reduced, in particular over integral bases and reduced locally noetherian bases.

Six exact local checks and thirteen standard-only reports are in
verification/actual-identity-divisor-exact-negative-h0-20261011. The source
proofs derive monicity from regular local equations and global negative
vanishing from the original identity pullback, rather than cohomology
assumptions.

The sheaf cokernel P_n is now constructed and the sequence is short exact. The previous evaluated principal-parts quotient still needs an explicit comparison with sections of P_n; evaluating a sheaf cokernel is not automatically right exact. Global principal-parts liftability, H1(O_A), positive-divisor section ranks, higher-cohomology base change, relative Riemann-Roch and arbitrary-family Weierstrass presentation existence remain open. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity and healthy-regular extension remain separate.

## Canonical identity-divisor map and actual local principal parts (2026-10-11)

The actual inclusion of the nth original identity-ideal module into the structure sheaf induces the canonical map O_A to O_A(n[e]). On produced original Cartier charts, its value at one is t^n times the produced positive-divisor frame. The cokernel of the evaluated section map is explicitly the local ring modulo (t^n). On one produced original identity chart over an affine base, all powers have exactly n base-ring coefficients, with inverse given by the actual truncated polynomial times that positive frame.

Seven exact local checks and fifteen standard-only axiom reports are in
verification/actual-identity-principal-parts-20261011. The original section
map, produced frame, base coefficient map and polynomial representatives
are retained throughout. Scalar-instance declarations keep the original
quotient type explicit under unchanged compiler limits.

These are evaluated local principal parts. Identifying them with sections of the sheaf cokernel, global liftability, H1(O_A), positive-divisor section ranks, higher-cohomology base change, relative Riemann-Roch and arbitrary-family Weierstrass presentation existence remain open. Structural O_S to f_*O_A is already an isomorphism for integral bases and reduced locally noetherian bases; its remaining general-base extension is separate. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity and healthy-regular extension remain separate.

## Reduced locally noetherian structural pushforward and compatibility (2026-10-11)

For the original AbelianSchemeCore over any reduced locally noetherian base S, the literal structural map O_S to the pushforward of O_A is an isomorphism. Every actual open-section map is bijective, and global inverse is original identity restriction. Smooth geometric reducedness is derived rather than assumed. For morphisms between integral bases or between reduced locally noetherian bases, the canonical global-section identifications carry actual total-space pullback to the original base pullback.

Five exact local checks and twelve standard-only axiom reports establish
smooth geometric reducedness, actual global and open-section equivalences,
the original structural pushforward, and actual base-change compatibility.
Receipts are recorded in verification/actual-original-reduced-noetherian-pushforward-20261011.

The established structural degree-zero results cover integral bases and reduced locally noetherian bases. Nonreduced bases and arbitrary nonnoetherian reduced bases outside the integral case remain open, as do higher-cohomology base change, positive identity-divisor section ranks, relative Riemann-Roch and arbitrary-family local Weierstrass presentation existence. The next positive-divisor step is the canonical O_A to O_A(n[e]) map and its actual principal parts; local principal parts alone do not prove their global lifting or section ranks. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity and healthy-regular extension remain separate.

## Actual structural pushforward over integral bases (2026-10-11)

For the original AbelianSchemeCore over any integral base S, the actual structural map O_S to the pushforward of O_A is an isomorphism: its component on every open U is the original structural pullback from Gamma(S,U) to Gamma(A,f-inverse(U)). The global inverse is restriction along the original identity. For an arbitrary base, every actual field fibre has canonical global functions K, and field-change pullback is exactly the supplied field homomorphism under those canonical identifications.

Nine exact local checks and thirty standard-only axiom reports establish
actual base change, field-fibre constants and field-change naturality,
reduced-scheme point detection, global functions over integral bases, and
the all-open structural pushforward isomorphism. Receipts are recorded in
verification/actual-original-integral-pushforward-20261011.

This closes degree-zero structural pushforward for integral bases and actual field-fibre compatibility. It does not establish structural pushforward over arbitrary nonreduced bases, higher-cohomology base change, positive identity-divisor section ranks, relative Riemann-Roch, or arbitrary-family local Weierstrass presentation existence. Those remain open. M1 and Target M remain incomplete. Full EP belongs to the inverse limit; finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity, and healthy-regular extension remain separate.

## Actual original-family global functions over a field (2026-10-11)

For the original AbelianSchemeCore over every field K, the structural scalar map K to the actual global sections of its carrier is bijective, with inverse given by evaluation at the original identity. A canonical ring equivalence is constructed. Reducedness is derived from smoothness over the integral base Spec K; connectedness is descended from the stored geometric-connectedness condition after algebraic-closure base change; properness supplies integrality of actual global functions.

Eight exact local checks and fifteen standard-only axiom reports establish
the reducedness foundation, original field connectedness, actual global-section
spectrum adapter, integral-algebra constants theorem, proper pointed-scheme
bridge, and original abelian-scheme endpoint. Receipts are recorded in
verification/actual-original-field-global-functions-20261011.

This establishes actual original-family H0(O) over a field without assuming source integrality or the desired global-section conclusion. Relative H0 and base change over general bases, positive identity-divisor section dimensions, relative Riemann-Roch, and arbitrary-family local Weierstrass presentation existence remain open. Field results alone do not establish those relative conclusions. M1 and Target M remain incomplete. Full EP belongs to the inverse limit, while finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity, and healthy-regular extension remain separate.

## Actual dual sheaves and positive identity-divisor frames (2026-10-11)

The canonical sheaf of local O_X-linear maps is now constructed as an actual Scheme.Modules object, with its sheaf property, additive structure, structure-sheaf scalars, restrictions and evaluation all proved. Its specialization to the target O_X defines the actual dual module. For an original AbelianSchemeCore of smooth relative dimension one over any base scheme, the dual of the literal nth identity-ideal module defines O_X(n[e]) for every n including zero. Every point of the original carrier has constructed positive and negative local frames that pair to one, with the negative frame mapping to the original Cartier equation t^n.

Nine exact local checks and eighteen standard-only axiom reports establish
the canonical local-linear-map sheaf, its actual module structure, explicit
frame coordinates, dual frames, original positive-divisor endpoint, and
the actual negative-frame parameter transition. Receipts are recorded in
verification/actual-identity-dual-modules-20261011. Published negative ideal
module sheaves and original Cartier equations are reused unchanged.

This constructs the positive and negative identity-divisor module sheaves and their paired local frames. A global tensor-inverse isomorphism has not yet been packaged. Global H0 and base change for O_X(n[e]), relative Riemann-Roch, and arbitrary-family local Weierstrass presentation existence remain open. The next field-fibre groundwork derives reducedness and connectedness from the original geometric hypotheses before establishing constant global functions; fibre calculations alone do not establish relative base change. M1 and Target M remain incomplete. Full EP belongs to the inverse limit, while finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity, and healthy-regular extension remain separate.

## Actual identity ideal-module sheaves and local frames (2026-10-11)

The literal ideal datum of a closed subscheme is now represented by an actual O_X-module sheaf, the kernel of O_X to the pushforward structure sheaf of that closed subscheme. Its affine sections are canonically the original affine ideals, compatibly with the inclusion into O_X. A regular local equation constructs a frame on every subopen. For an original AbelianSchemeCore of smooth relative dimension one over any base scheme, every point of its whole carrier has a constructed local frame of the actual sheaf O_X(-n[e]), for every n including zero, whose inclusion is t^n.

The kernel construction, its literal affine-section comparison, the regular
ideal-equation frame, and the original identity-power consumer were checked
locally in four exact new sources with nine standard-only axiom reports.
Receipts are recorded in verification/actual-identity-ideal-modules-20261011.
The established Cartier equations and original parameter frames are reused.

This supplies actual negative identity-divisor module sheaves and their local frames. The dual sheaves O_X(n[e]), their global H0 and base-change theorem, relative Riemann-Roch, and arbitrary-family local Weierstrass presentation existence remain open. The next step constructs the canonical sheaf of local O-linear maps and the dual frames. M1 and Target M remain incomplete; full EP belongs to the inverse limit, while finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity, and healthy-regular extension remain separate.

## Complete local coordinates for the original identity jets (2026-10-11)

For an original AbelianSchemeCore over Spec R of smooth relative dimension one, each base point has a single constructed affine identity chart and regular parameter t on which every literal quotient by the nth power of the original identity ideal has unique n coefficients in the actual base-chart section ring B. The constructed B-linear equivalence with Fin n → B has inverse a ↦ [sum_i algebraMap(a_i) * t^i]. The same parameter retains its original differential frame. The result includes n = 0 and arbitrary commutative R.

The one-step constant-term splitting and the recursive coefficient map are
constructed from the regular augmentation. Their inverse is the explicit
truncated polynomial. Three exact new source checks and nine standard-only
reports are recorded in verification/actual-identity-truncated-jets-20261011.
The successive layers and parameter-change powers from 437da6f1 are reused.

These are coordinates on local infinitesimal identity neighborhoods. Global pole sections of O(n[e]), their base-change theorem, relative Riemann-Roch, and arbitrary-family local Weierstrass presentation existence remain open. The next geometric stage must attach the actual divisor sheaves and prove their global-section assertions from the original proper smooth family. M1 and Target M remain incomplete; full EP belongs to the inverse limit, while finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity, and healthy-regular extension remain separate.

## Actual successive identity-ideal layers and their parameter changes (2026-10-11)

An actual smooth relative-dimension-one AbelianSchemeCore over Spec R has, near each base point, one constructed identity chart with a regular parameter whose original differential is a frame. On that same chart every successive layer of the literal original identity ideal is identified with the actual base section ring, sending one to the literal class of the nth parameter power. These layers are kernels of the actual quotient transitions. A constructed unit comparing two regular parameters acts on the nth layer by the nth power of its augmentation. R is an arbitrary commutative ring.

Three exact new sources and seven standard-only reports are recorded in
verification/actual-identity-power-layers-20261011. The actual parameter frame
and finite-flat identity thickenings are reused from the preceding checkpoints.

The next existence work has distinct steps: construct the full local truncated
jet basis; attach the ideal and its inverse powers to the actual divisor
sheaves; prove the global-section and base-change statements from the original
proper smooth family; then use the resulting pole sections to construct its
local Weierstrass presentation. No later step is supplied as an assumption to
the current endpoint.

The complete truncated-jet coordinate basis is the next local algebra step. Global H0 and base change for O(n[e]), relative Riemann-Roch, and arbitrary-family local Weierstrass presentation existence remain open. Infinitesimal-layer bases do not supply global pole sections. M1 and Target M remain incomplete; finite quotients have smooth finite-type geometry, while full EP belongs to the inverse limit. Canonical-model comparison, full Hecke action, CM reciprocity, and healthy-regular extension remain separate obligations.

## Literal identity-ideal powers are finite flat of their expected rank (2026-10-11)

For every original AbelianSchemeCore of smooth relative dimension one over an arbitrary scheme S, the closed subscheme defined by the literal nth power of the original identity ideal is finite, flat, and locally of finite presentation over S, with fibre rank exactly n, including n = 0. The more general theorem applies to any section of a separated smooth curve.

This reuses the existing repeated-graph relative Cartier divisor. The new
comparison retains the actual original identity ideal and subscheme, and
transports all four properties through the identity base-change isomorphism.
The two exact new sources and four standard-only reports are recorded in
verification/actual-identity-powers-20261011. The parameter differential and
whole-preimage sheaf frames published at 3c331d45 are reused unchanged.

This finite-thickening rank result does not compute global sections of O(n[e]). Relative Riemann-Roch, global H0 and base change for the original identity-divisor powers, and arbitrary-family local Weierstrass presentation existence remain open. M1 and Target M remain incomplete; finite quotients retain smooth finite-type geometry, and full EP belongs to the inverse limit. Canonical-model comparison, full Hecke action, CM reciprocity, and healthy-regular extension remain separate obligations.

## The actual identity parameter differential is a sheaf frame (2026-10-11)

For an original AbelianSchemeCore over Spec R with smooth relative dimension one, the produced regular identity parameter now gives a basis in the literal identity pullback of the original differential sheaf. Its differential is a frame on every subopen of the produced affine base neighborhood. Pullback along the original structure map and transport through the canonical global identity comparison give an invariant frame on the whole inverse image of that neighborhood. R is any commutative ring. The charts, regular parameter, augmentation, and frame are constructed; none are supplied to the endpoint.

This closes the affine first-jet to original-sheaf presentation gap recorded at
2d60e178. The coefficient-change map, actual pullback-adjunction unit, and literal
parameter differential are retained. The regular-parameter transition is an
actual unit over the coefficient ring. Nine exact new sources passed locally,
with 19 distinct standard-only axiom reports; exact receipts and logs
are in verification/actual-identity-parameter-sheaf-20261011. The earlier global
comparison and first-jet sources are reused unchanged.

Relative Riemann-Roch, global sections and base change for powers of the original identity divisor, and arbitrary-family local Weierstrass presentation existence remain open. Finite-thickening rank does not establish global H0. The independent canonical-model comparison, full Hecke action, CM reciprocity, and healthy-regular extension also remain open. M1 and Target M are incomplete; finite quotients retain smooth finite-type geometry and full EP belongs to the inverse limit.

## Actual global identity differential comparison and relative frames (2026-10-11)

The actual relative differential sheaf of an original smooth relative-dimension-one group over Spec R is isomorphic to the pullback of its identity differential sheaf. The identity section is the original group identity. For every base point an affine neighbourhood has a differential frame, and a unit-module trivialization, on its whole inverse image. The coefficient ring is any commutative ring. The actual AbelianSchemeCore endpoints retain the explicit smooth relative dimension one hypothesis. No differential comparison, frame, or Weierstrass presentation is supplied.

The actual affine-chart comparisons now satisfy scalar refinement, and their
canonical isomorphisms descend to the original carrier. The global frame and
unit-module trivialization hold on the full inverse image of an affine base
neighbourhood. These results strengthen the earlier identity-only local frame.

27 exact new sources passed, with 39 distinct standard-only axiom reports.
Source-matched receipts and logs are preserved in
verification/global-identity-differential-20261011. The previous checkpoint's
accepted identity-frame and coherence sources were reused with unchanged bounds.

Relative Riemann-Roch, global sections and base change for powers of the actual identity divisor, and local Weierstrass presentation existence remain open. Independent canonical-model comparison, full Hecke action, CM reciprocity and healthy-regular extension remain separate. M1 and Target M are incomplete. Finite quotients retain smooth finite-type geometry; full EP belongs to the inverse limit.

## Global classifier from original marked overlap isomorphisms (2026-10-10)

The exact original marked projective curves now produce admissible-equivalence
on overlaps. An actual origin-, base-, and ordered-marking-preserving
isomorphism gives a unique variable change of the original marked
presentation. The four marking coordinates are recovered by comparing the
actual original sections; the existing marked rigidity theorem supplies
uniqueness.

`existsUnique_localMarkedClassifier_of_projective_overlaps` and its over-base
variant now feed those produced equivalences into the existing affine-cover
gluing theorem. Their inputs are local marked Weierstrass equations, affine
covers of the actual pairwise pullbacks, the original restriction maps with
their projection identities, and actual projective overlap isomorphisms
preserving the original origin, base and both ordered sections. Neither
admissible changes, IsEquivalent, classifier equality, nor a triple-overlap
cocycle is supplied as an extra hypothesis.

Both exact new sources passed with five distinct standard-only endpoint
axiom reports. The sole missing old gluing artifact was restored from its
byte-exact published source (SHA256 dc9c138e...) and materialized once; its
previous 03:34 acceptance and the new focused receipt agree. All other accepted
inputs were reused. Exact sources, logs and receipts are preserved in
verification/weierstrass-geometric-overlap-gluing-20261010. Source-only comments
record initial draft status; the manifest records the checked exact bodies.

The remaining existence obligation is to obtain those local Weierstrass
presentations from an arbitrary actual relative-dimension-one abelian scheme.
This classifier theorem starts with local equations and does not construct
them by relative Riemann-Roch. Independent canonical-model comparison,
prescribed full Hecke action, CM reciprocity and healthy-regular full-limit
EP remain separate. Finite quotients retain smooth finite-type geometry;
full EP belongs to the inverse limit. M1 and Target M remain incomplete.

## Recognition of arbitrary original Weierstrass isomorphisms (2026-10-10)

Every actual origin-preserving projective Weierstrass isomorphism over Spec A
is now proved to arise from an admissible variable change, for any commutative
coefficient ring A. The endpoint
`exists_variableChange_of_originPreserving_projectiveIso` constructs v, proves
v • W' = W, and identifies the supplied original projective morphism with the
existing `projectiveVariableChange W' v`, after the explicit equality transport.
The only geometric assumptions are the original origin-section and base squares.
No ellipticity, field, reducedness, coordinate-form, chart-preservation, or
pole-preservation hypothesis is introduced.

The actual inverse affine map makes both diagonal coefficients units. The
original cubic quotient equation and its unique polynomial-pair form force
c^2=b^3 and all five transformed Weierstrass coefficients. The unique unit
u=c/b then has square b and cube c. The accepted scheme-theoretic density of
the original affine chart identifies the original projective morphism with
the existing variable-change constructor. An independent coordinate
uniqueness theorem proves that the recovered admissible parameters are
uniquely determined by their two actual affine formulas.

Ten exact new sources passed with fifteen distinct standard-only endpoint
axiom reports (propext, Classical.choice, Quot.sound). Source-matched receipts
and exact logs are in verification/weierstrass-origin-iso-recognition-20261010.
Failed drafts and their proof-hole warnings are excluded. Source-only comments
record draft provenance; the manifest records these accepted exact bodies.
No accepted prerequisite was rerun, and all resource limits stayed unchanged.

The remaining presentation work is to attach this recognition theorem to the
existing local marked-classifier overlap interface and to construct local
Weierstrass presentations for arbitrary relative-dimension-one abelian schemes.
The latter relative Riemann-Roch existence problem is not solved by coordinate
recognition. Independent canonical-model comparison, prescribed full Hecke
action, CM reciprocity and healthy-regular full-limit EP remain separate.
Finite quotients retain smooth finite-type geometry; full EP belongs to the
inverse limit. M1 and Target M remain incomplete.

## Pole preservation for arbitrary actual origin isomorphisms (2026-10-10)

The constructed local map of an arbitrary origin-preserving isomorphism of
original projective Weierstrass cubics now extends to the actual punctured
neighbourhood. Its projective comparison proves that the induced ring map
agrees with the original affine restriction. The unit relating the two origin
parameters transports every finite pole bound, and denominator clearing
returns that bound to the original affine function. This works over every
commutative coefficient ring, including rings with nilpotents and the zero
ring; pole preservation is a conclusion of the geometry.

The actual affine pullbacks consequently have the forms x'=r+b*x and
y'=s+t*x+c*y, by the already checked full low-pole filtration. No supplied
triangular coordinate formula, chart-preservation hypothesis, or smoothness
assumption is used. Five exact new proof sources passed, with twelve distinct
endpoint axiom reports containing only propext, Classical.choice and
Quot.sound. Their exact sources, source-matched receipts and logs are recorded
in verification/weierstrass-origin-pole-pullback-20261010. Source-only comments
record draft provenance; this manifest records the accepted exact bodies.

The next step uses the inverse affine restriction and explicit compatibility
over Spec A to prove b and c are units. The original cubic equation must then
force c^2=b^3 and the remaining admissible-coordinate coefficient equations.
Those unit and equation conclusions are not claimed by this checkpoint.
Relative Weierstrass existence for arbitrary elliptic families, the independent
canonical-model comparison, prescribed full Hecke action, CM reciprocity and
healthy-regular full-limit EP remain separate. Finite quotients retain smooth
finite-type geometry; full EP belongs to the inverse limit. M1 and Target M
remain incomplete.

## Actual neighbourhood restriction and parameter units for origin isomorphisms (2026-10-10)

Every arbitrary origin-preserving isomorphism between the original projective
Weierstrass cubics now produces an actual principal source neighbourhood and
an open immersion into the target parameter chart. The source denominator
restricts to exactly 1 along the entire original origin section. It is obtained
from the ideal of the complement of the pulled-back target open; no chart
preservation or pole preservation is assumed.

The induced contravariant ring map is an epimorphism and preserves the actual
augmentations. A split-augmentation argument proves that it carries the target
origin ideal onto the source origin ideal. The latter is still generated by
the localized regular parameter. Cancellation therefore derives an actual
unit a with f(U_target)=U_source*a. This applies directly to the constructed
geometric map and does not require a supplied ring equivalence or parameter
comparison. It remains valid over arbitrary commutative coefficient rings.

A separate concrete twice-localized puncture construction clears regular
numerators back to the near-origin pole predicate, without assuming the extra
denominator is a non-zero-divisor. The remaining attachment compares the two
actual ring maps on that puncture with the affine restriction of the original
projective isomorphism, then transfers the x/y pole equations.

Seven proof files and a focused endpoint harness passed under unchanged
limits. All fifteen distinct endpoint axiom reports contain only propext,
Classical.choice and Quot.sound; failed drafts with sorryAx are excluded.
Accepted source hashes, receipts and logs are preserved in
verification/weierstrass-origin-iso-neighborhood-20261010. The dated source-only
comments describe the initial drafts; the exact manifest and successful logs
record the checked published bodies. Accepted inputs are reused unchanged.

This tranche constructs the local geometric restriction and parameter unit;
it does not yet claim affine-pullback pole preservation or a full admissible
coordinate-change theorem. Relative Weierstrass existence for arbitrary
elliptic families, independent canonical-model comparison, prescribed full
Hecke action, CM reciprocity and healthy-regular full-limit EP remain separate.
Finite quotients retain smooth finite-type geometry; full EP belongs to the
inverse limit. M1 and Target M are not complete.

## Actual low-pole filtration on the original affine curve (2026-10-10)

For every commutative coefficient ring, an original affine function has pole
bound 2 at the actual origin exactly when it is a+b*x. It has bound 3 exactly
when it is a+b*x+c*y. The proof uses the actual quotient normal form and clears
x^i*y^j at exponent 2*i+3*j. For finite sums with distinct weights, evaluation
of the cleared highest numerator at the original origin recovers precisely
its base coefficient. Thus the result retains nilpotents and zero divisors;
no field, domain, reducedness, valuation or assumed coordinate change enters.

The same filtration remains valid after shrinking by any extra denominator
whose actual origin augmentation is a unit. For every original affine function
and every bound n, the near-origin clearing predicate is equivalent to the
fixed D(d) predicate. The corresponding localizations are also constructed as
actual open subschemes of the original projective cubic, with explicit
factorizations of the original zero section through each one.

Seven new proof files and the focused endpoint harness passed under the
unchanged default limits, with no proof-hole warning. All five endpoint axiom
reports contain only propext, Classical.choice and Quot.sound. Exact accepted
hashes, per-file receipts and logs are in
verification/weierstrass-origin-filtration-20261010. Previously checked origin
coordinates and the existing Mathlib monic basis are reused unchanged.

The remaining overlap step is geometric: derive preservation of this pole
filtration for the actual affine restriction of an origin-preserving projective
isomorphism, then recover its admissible Weierstrass coefficients. Pole
preservation is not assumed or reported as proved by this tranche. Existence
of relative Weierstrass presentations for arbitrary elliptic families remains
separate, as do independent canonical-model comparison, the prescribed full
Hecke action, CM reciprocity and healthy-regular full-limit EP. Finite quotients
retain smooth finite-type geometry; full EP belongs to the inverse limit.
M1 and Target M are not complete.

## Original affine coordinates and strict origin pole bounds (2026-10-10)

The actual affine coordinate ring now maps to the punctured origin
neighbourhood D(d) intersected with D(u). This map is descended through the
original Weierstrass equation. It preserves the coefficient map and sends
the original x and y to d/u^2 and d/u^3. Its map to the original projective
cubic equals the original Y-chart map, by the already constructed homogeneous
Y/Z transition; no overlap compatibility is assumed.

Restriction from D(d) to its puncture is injective because u is regular.
The actual augmentation proves strict pole bounds: x has bound 2 and cannot
have bound 1, while y has bound 3 and cannot have bound 2 over a nontrivial
coefficient ring. More strongly, over every commutative coefficient ring,
a*x has bound 1 exactly when a=0 and a*y has bound 2 exactly when a=0.
These coefficient-sensitive statements include zero divisors and nilpotents.

A narrow adapter reuses Mathlib's existing monic-coordinate-ring basis to
prove the unique expression p(x)+q(x)y in the actual original affine quotient,
over arbitrary commutative coefficient rings. It does not rebuild that basis.
Four new proof sources and the focused endpoint harness passed with unchanged
limits and no proof-hole warning. All five endpoint axiom reports contain only
propext, Classical.choice and Quot.sound. Exact hashes, receipts and logs are
in verification/weierstrass-origin-poles-20261010.

The remaining overlap argument needs the full low-degree pole filtration
and its preservation under origin-preserving geometric isomorphisms; the
strict bounds for the two generators alone do not classify all affine
functions. Relative Weierstrass existence for arbitrary elliptic families,
independent canonical-model comparison, the prescribed full Hecke action,
CM reciprocity and healthy-regular full-limit EP remain separate obligations.
Finite quotients retain smooth finite-type geometry; full EP belongs to the
inverse limit. M1 and Target M are not complete.

## Actual affine restriction and the regular origin ideal (2026-10-10)

Every origin-preserving isomorphism between the actual projective Weierstrass
curves now restricts to a unique isomorphism of their actual affine charts.
Chart preservation follows from the proved description of the origin
complement; it is not an extra hypothesis. If the original isomorphism is over
the coefficient base, the affine restriction is over that same base. No field,
reducedness, ellipticity or group-compatibility hypothesis is added.

For the full Y-chart equation, the explicit element
 d = 1+a1*u+a3*v-a2*u^2-a4*u*v-a6*v^2
satisfies v*d=u^3 and restricts to 1 at the actual origin. On D(d), u is regular.
The original Y-chart augmentation has kernel (u,v), and its extension to that
neighbourhood has kernel exactly (u). This proves the actual regular local
origin-ideal presentation over arbitrary commutative coefficient rings.

Three new proof sources and focused verification passed under unchanged
resource bounds, with no proof-hole warning. All four endpoint axiom reports
contain only propext, Classical.choice and Quot.sound. Exact accepted hashes,
receipts and logs are in verification/weierstrass-origin-geometry-20261010.
Earlier failed affine drafts were excluded; the published explicit-parameter
and inverse-normalized body is the one checked by those clean reports.

These results are prerequisites for recovering admissible variable changes
from geometric overlap isomorphisms. They do not yet prove the required
pole-order filtration or remove the supplied local-presentation hypothesis.
The next bounded producer identifies the original affine x,y coordinates on
the punctured origin neighbourhood using the actual parameter. Relative
Weierstrass existence for arbitrary elliptic schemes and canonical modular
arithmetic descent remain separate obligations. Their precise distinction is
recorded in docs/NEXT_CANONICAL_MODULAR_GEOMETRY.md. No canonical generic tower,
full Hecke action, reciprocity or healthy-regular full-limit EP completion is
claimed. Finite quotients retain smooth finite-type geometry and the specified
extensible-pair property; full EP belongs to the inverse limit.

## The coherent shear on the existing actual inverse limit (2026-10-10)

The coefficient-three natural automorphism now induces an actual automorphism
of the already constructed original distinguished inverse limit. Both its
forward and inverse maps project to the previously proved finite-fibre actions
at every original level, and both preserve the original arithmetic structure
map. The original inverse limit and projections are retained exactly; the
construction adds no geometric hypotheses.

The single new proof leaf and focused signature verification passed cleanly.
Only the exact missing published CompatibleAffine and CompatibleLimit artifacts
were restored for those checks. No new transitive axiom report is claimed for
the concrete original limit. Exact source/Git-blob pins, receipts and logs are
in verification/distinguished-shear-limit-20261010.

This completes the bounded elementary-shear construction on actual points,
fibres, transitions, the original diagram, and its full inverse limit. The
independently defined canonical generic Shimura tower and compatible finite
comparisons, the full prescribed group action and reciprocity, arbitrary-family
presentations and descent, and healthy-regular full-limit EP remain open.
The current elementary automorphism alone does not supply those constructions.
The finite/full distinction remains unchanged: smooth finite-type quotients
have the specified extensible-pair property, while full EP belongs to the
inverse limit. M1 and Target M remain incomplete.

## Coherent coefficient-three action on the original marked tower (2026-10-10)

The literal shear (P,Q) -> (P+3Q,Q) now acts on every original distinguished
compatible fibre using its existing universal curve, distinguished marking and
representing packages. The inverse on level n is the explicit shear by n-3.
Naturality and the exact action on classified points hold over every test algebra.
No new representing package or point comparison is supplied.

The same forward coefficient three commutes with every actual tower transition.
The proof first derives scaling/shear commutation for sections, then the
represented square from the original universal basis, and finally the
fixed-fibre square by the two pullback projections. Thus the constructed fibre
automorphisms form a natural automorphism of the original scheme diagram.

Four new proof sources and one focused verification passed under unchanged
resource bounds. The two new generic endpoint axiom reports contain only
propext, Classical.choice and Quot.sound. Concrete original endpoints were
checked by signatures and clean proof compilation; no additional transitive
axiom-report success is claimed for the original distinguished basis.
Exact hashes, logs and receipts are in verification/distinguished-shear-tower-20261010.

This proves a specific coherent automorphism of the actual constructed tower.
The independently defined canonical generic Shimura tower, compatible canonical
comparison, and full prescribed action/reciprocity remain open. The actual
inverse-limit API can now receive this diagram automorphism; that direct limit
consumer is the next bounded attachment. Arbitrary elliptic-family presentations
and descent, and healthy-regular full-limit EP, also remain open. Finite quotients
are smooth finite type with the specified extensible-pair property; full EP
belongs to the inverse limit. M1 and Target M remain incomplete.

## The actual fixed-marking shear automorphism (2026-10-10)

The proved shear (P,Q) -> (P+mQ,Q), with m dividing n, now induces an actual
scheme automorphism of the original compatible Drinfeld fibre over the
unchanged base. Its inverse is constructed from (P,Q) -> (P+(n-m)Q,Q), and
both compositions are proved to be identities. The construction is natural
over every test algebra. Classification identifies the actual morphism with
those literal sections on every compatible basis.

The representing algebra map classifies the sheared original universal basis.
The lower-level forget square is derived from the basis and lowering laws;
both automorphisms then restrict to the existing fixed-marking pullback. No
shear-basis hypothesis, additional comparison map or assumed square is supplied.

Five new proof files and their focused endpoint verification passed with empty
proof logs under the unchanged single-thread, 6500 MB, 180-second and default
heartbeat limits. All six endpoint axiom reports contain only propext,
Classical.choice and Quot.sound. Source hashes and exact receipts are recorded
in verification/compatible-drinfeld-shear-automorphism-20261010.

The next direct consumer specializes coefficient three to the original
distinguished modular fibres and proves compatibility with their actual tower
transitions. The independently defined canonical generic Shimura model and its
prescribed action/reciprocity comparison remain open, as do arbitrary-family
presentations/descent and healthy-regular full-limit EP. The current operation
alone does not identify that independent canonical action. Finite quotients
retain smooth finite-type geometry and the specified extensible-pair property;
EP belongs to the full limit. M1 and Target M remain incomplete.

## A genuine marking-preserving shear over every test algebra (2026-10-10)

For every actual intrinsic upper basis (P,Q) with level n reducing to a prescribed
level-m basis, where m divides n, the literal pair (P+mQ,Q) is now constructed
as a genuine basis in the same compatible fibre. The theorem specializes to
the fixed original level-three marking and proves uniqueness with those exact
two sections, over arbitrary test algebras rather than only fields.

The proof reindexes the actual product of graph ideals using the invertible
coefficient permutation (a,b) -> (a,m*a+b). Torsion of the original second
section comes from the existing divisor-basis condition. The added term dies
after lowering because (n/m)*m*Q = n*Q = 0. No sheared-basis or marking-equality
hypothesis is supplied.

Three new proof sources and their focused signature/axiom verification passed
under unchanged resource bounds. All four endpoint axiom reports contain only
propext, Classical.choice and Quot.sound. Exact source hashes, receipts and
logs are in verification/compatible-drinfeld-shear-20261010.

Naturality, inverse formulas and the induced actual representing-fibre
automorphism are the next consumers. This is a concrete operation on the
current marked modular tower. The independent canonical generic Shimura model,
its prescribed action/reciprocity comparison, arbitrary-family presentations
and descent, and healthy-regular full-limit EP remain open. No full-limit
smooth finite-presentation or finite-level full EP is asserted. M1 and Target M
are not claimed complete.

## Finite-etale geometry of the constructed classified fibres (2026-10-10)

The actual input prescribed-marking fibres and their actual nested transitions
are now proved finite etale surjective. These conclusions transport the existing
original geometric results through the already constructed comparisons; no
input geometry, replacement comparison or new basis-locus theorem is assumed.

The transition proof identifies the intervening map as the literal pullback of
the original transition, then transfers morphism properties through the two
fixed fibre isomorphisms. This reuses exactly the original fibre and transition
producers published in 8f37556a and 2ea51e77. Their 34 missing required artifacts
were restored from pinned published sources in bounded batches; accepted
present artifacts were reused. Both new proofs and the focused endpoint
signatures passed with no proof-hole warnings under unchanged resource limits.
Exact source hashes, logs and prerequisite receipts are recorded in
verification/classified-compatible-geometry-20261010.

The next genuine action obligation is to construct marking-preserving changes
of actual upper bases over every test algebra. This concerns the current
modular tower. Its independent canonical generic Shimura comparison and
prescribed action/reciprocity, arbitrary-family presentations and descent,
and healthy-regular EP of the full inverse limit remain open. The finite/full
distinction is preserved: full EP belongs to the inverse limit, and no full-limit
smooth finite-presentation or finite-level full EP is asserted. M1 and Target M
are not claimed complete.

## Classified original prescribed-marking fibres (2026-10-10)

For a globally presented elliptic Weierstrass equation with invertible three
times the discriminant and an actual intrinsic Drinfeld three-point, the unique
original classifier now transports the entire marking to the coefficient pullback
of the proved original distinguished basis. The input representing packages are
constructed from the actual original finite tensor algebras and marked-change
natural equivalence. No package, comparison map or replacement marking is assumed.

The actual prescribed-marking fibre is isomorphic to the pullback of the existing
original modular fibre along that computed classifier. The comparison retains
its literal base projection. Finiteness of the actual input fibre is derived,
and the same constructed isomorphisms commute with the actual nested transitions.
The intrinsic endpoint extracts affine coordinates from the original basis.

Ten new proof sources, the report-free original basis source, and a focused
endpoint-signature check passed under the unchanged one-thread, 6500 MB,
180-second bounds. All exact accepted logs are free of proof-hole warnings.
The original basis declarations are byte-for-byte unchanged; only their optional
trailing axiom report was removed after it exceeded the existing memory bound.
The report-free proof body passed cleanly. No successful optional transitive
axiom report is claimed. Exact hashes, receipts and the reporting limitation
are recorded in verification/classified-intrinsic-fibre-20261010.

The existing finite-etale-surjective original fibres and transitions from
8f37556a and 2ea51e77 are the same objects used here. The next geometry attachment
reuses those producers through these comparisons; no new basis-locus proof is
needed. Independent canonical generic Shimura comparisons and prescribed
action/reciprocity, arbitrary-family local presentations/descent, and
healthy-regular full-tower EP remain open. Finite quotients carry smooth
finite-type geometry and the specified extensible-pair extension property;
full EP belongs to the inverse limit. M1 and Target M are not claimed complete.

## Actual coefficient base change of prescribed-marking fibres (2026-10-10)

The coefficient classifying maps now commute with actual level forgetting.
Their squares are proved cartesian from the constructed finite-level scheme
comparisons. The original lower basis is pulled back to the changed curve,
and its actual classifying section is proved compatible with that map.

These results construct a base-change isomorphism for the existing
prescribed-marking fibre and prove that the coefficient maps commute with
the nested-level transitions. No comparison map or replacement marking is
assumed. The explicit etale-torsion and existing represented-level inputs
remain in the statements.

Twelve new proof sources and the focused endpoint verification passed under
the unchanged bounds. The fibre isomorphism and transition endpoint axiom
reports contain only propext, Classical.choice and Quot.sound. Exact source
hashes, captured receipts and logs are in
verification/coefficient-compatible-fibre-20261010.

The next concrete gate is to attach this fibre comparison to the already
proved unique original marked-family classifier, yielding the pullback of
the original universal compatible fibre for each globally presented input.
The independent canonical generic Shimura comparison and prescribed
action/reciprocity, arbitrary-family presentations/descent, and
healthy-regular full-tower EP remain open. Finite quotients carry smooth
finite-type geometry and the specified extensible-pair extension; full EP
belongs to the inverse limit. M1 and Target M are not claimed complete.

## Original classifier retains the actual intrinsic marking (2026-10-10)

For a globally presented elliptic Weierstrass equation with invertible three
times the discriminant, an actual intrinsic Drinfeld three-point now yields
the unique original coordinate-ring classifier and unique marked admissible
variable change. The constructed natural point equivalence sends the same
input point to the original universal-family pullback's ordered marking.
The affine coordinate sections are extracted and identified with the input
sections; neither a coordinate predicate nor a target basis is supplied as an
extra hypothesis. The complete uniqueness and marking conclusion is named
OriginalMarkedDrinfeldClassification.

Six exact new sources passed Lean kernel checks under the unchanged bounds,
with no proof-hole diagnostics. An optional separate transitive axiom-report
traversal exceeded the same memory bound; no successful report is claimed for
this endpoint. Both successful source receipts and the unsuccessful reporting
log are recorded in verification/original-classified-drinfeld-20261010.

The coefficient-change comparison of represented finite levels is already
proved in the preceding milestone. Its compatibility with forgetting and
prescribed-marking fibres is the next geometric attachment. The canonical
generic Shimura comparison and prescribed action/reciprocity, arbitrary-family
presentations/descent, and healthy-regular full-tower EP remain open.
Finite quotients retain smooth finite-type geometry and only the specified
extensible-pair extension property; full EP belongs to the inverse limit.
Counterexample guards remain unchanged. No M1 or Target M completion is claimed.

## Actual finite-level coefficient base change (2026-10-10)

The coefficient-basis equivalence now gives a natural equivalence on actual
Drinfeld points over every test algebra. The coefficient-changed level functor
is represented by the literal tensor algebra B ⊗[A] P.B₀, with its actual
transported universal basis and proved unique classifiers. Finite-module base
change preserves finiteness of the original representing algebra.

Representing uniqueness constructs the algebra equivalence with any original
package for the coefficient-changed equation. Its spectrum is then identified
with the scheme-theoretic base change of the original representing scheme.
Both the base projection and the projection to the original level scheme are
proved explicitly. No algebra or scheme comparison is assumed.

Six new proof sources and two focused signature/axiom checks passed. All eight
new endpoint axiom reports contain only propext, Classical.choice, and
Quot.sound. Exact source hashes and captured compiler receipts are in
verification/coefficient-level-base-change-20261010.

The next gate proves that these coefficient comparisons commute with actual
level forgetting and preserve the original prescribed-marking fibres and
nested-level transitions. The separate unique marked-classifier attachment
is still being normalized within the existing compiler bounds.
The canonical generic Shimura comparison and prescribed action/reciprocity,
arbitrary-family presentations/descent, and healthy-regular full-tower EP
remain open. Finite quotients retain smooth finite-type geometry and only the
specified extensible-pair extension property; full EP belongs to the inverse
limit. Counterexample guards remain unchanged. No M1 or Target M completion
is claimed.

## Actual coefficient change preserves intrinsic Drinfeld bases (2026-10-10)

The actual intrinsic Drinfeld-basis predicate is now preserved and reflected
under every coefficient-ring map, at every natural level, on every test scheme.
This includes nonreduced test schemes. The proof constructs the section
bijection and the test-carrier pullback isomorphism, then transports the literal
indexed graph-product and torsion ideals. The coefficient map itself need not
be an isomorphism. No geometric comparison is supplied as an extra hypothesis.

Six new proof files and a focused signature/axiom check passed under unchanged
Lean 4.28 bounds. All five endpoint axiom reports contain only propext,
Classical.choice, and Quot.sound. Exact hashes and captured receipts are in
verification/coefficient-basis-base-change-20261010.

The next concrete gate constructs the natural actual point equivalence and
the tensor-product representing package. Its scheme pullback comparison must
then retain the original distinguished marking and nested-level transitions.
The separate attachment to the unique original marked-family classifier is
still being checked; it is not claimed complete in this checkpoint.

The canonical generic Shimura tower and prescribed action/reciprocity,
arbitrary-family presentations/descent, and healthy-regular EP for the full
inverse limit remain open. Finite quotients retain smooth finite-type geometry
and only the specified extensible-pair extension property; full EP belongs to
the inverse limit. Counterexample guards remain unchanged. No M1 or Target M
completion is claimed.

## Actual finite-level and prescribed-marking comparisons (2026-10-10)

The established carrier-induced natural equivalence of actual Drinfeld points
now constructs inverse classifying algebra maps and an isomorphism of the
original representing schemes over the coefficient base. The maps are derived
from the universal bases and their representing property.

Actual level lowering commutes with this equivalence, including the endpoint
that supplies étale torsion from invertible levels. The represented forgetting
square is proved. The resulting pullback map is an isomorphism of the literal
prescribed-marking fibres: the target retains the original lower basis b and
the source uses its inverse transported basis. These fibre comparisons commute
with the original nested-level transition maps, retaining the same b throughout.
No reducedness hypothesis is used; compatible levels retain the existing
étale-torsion hypotheses.

Seven new proof files and a focused endpoint-signature/axiom check passed under
the unchanged Lean 4.28 bounds. The four new endpoint axiom reports contain only
propext, Classical.choice, and Quot.sound. Exact accepted source hashes and
compiler receipts are in verification/carrier-compatible-levels-20261010.

The next geometric gate attaches these comparisons to the unique original
intrinsic marked-family classifier, with its actual distinguished marking.
A further base-change comparison must identify the represented fibre of the
original-pullback equation with the base change of the original modular fibre.
The independent canonical generic Shimura tower with prescribed action and
reciprocity, arbitrary-family presentations/descent, and healthy-regular EP for
the full inverse limit remain open. Finite quotients retain smooth finite-type
geometry and only the specified extensible-pair extension property. Full EP
belongs to the inverse limit. Counterexample guards remain unchanged; no M1 or
Target M completion is claimed.

## Actual Drinfeld-basis and level-point transport (2026-10-10)

The constructed general Weierstrass carrier isomorphism now preserves the
literal intrinsic Drinfeld-basis condition in both directions, for every
level and every test scheme over an arbitrary commutative coefficient ring.
The proof transports the actual torsion ideal and indexed graph-product
ideal. It adds no reducedness or level-invertibility assumption.

The resulting equivalence on original level points is also proved natural
under test-algebra maps. It uses literal section postcomposition and the
inverse of the same original projective isomorphism. These results reuse the
checked torsion, graph-ideal and basis-tuple transport foundations.

The generic representing-algebra construction from this milestone is now
specialized to the actual carriers, with the concrete forgetting, prescribed
fibre, and transition comparisons proved in the newer milestone above.
The original basis/point receipts remain recorded in
verification/carrier-basis-points-20261010/check-results.json.

The independent canonical generic Shimura tower with prescribed action and
reciprocity, arbitrary elliptic-family presentations/descent, and
healthy-regular EP for the full tower remain open. Finite quotients retain
smooth finite-type geometry and only the specified extensible-pair extension
property; full EP belongs to the inverse limit. The counterexample guards
are preserved. No M1 or Target M completion is claimed.

## Actual group-family comparison from the intrinsic basis (2026-10-10)

The constructed general variable-change isomorphism now preserves the
actual global projective addition, identity section, and every original
multiplication-by-n morphism over an arbitrary commutative ring. No group-law
comparison is supplied as a hypothesis. The proof transports the actual
secant localization and both sum coordinates, extends equality along the
already proved schematically dominant secant open, and derives identity
preservation by cancellation in the actual represented section group.

The final theorem existsUnique_originalIntrinsicMarkedGroupFamilyIso now
constructs the unique original B,C classifier and unique marked admissible
change together with an actual isomorphism of the original families. It
retains both input basis sections, the identity, the literal addition square,
all multiplication maps, and the cartesian square with the original universal
family. Uniqueness concerns the classifier and admissible marked change;
uniqueness among arbitrary scheme isomorphisms is not asserted.

This closes group-law compatibility for globally presented elliptic
Weierstrass equations. Existence and descent of suitable local presentations
for arbitrary elliptic families, the independent canonical generic Shimura
tower with compatible finite comparisons and prescribed action/reciprocity,
and healthy-regular EP for the full tower remain genuine open obligations.
The unrestricted basis cover remains auxiliary; the principal compatible
tower retains the distinguished level-three marking.

The corrected final target continues to impose smooth finite-type geometry
on finite quotients and EP on the full inverse limit. Finite quotients retain
only the specified extensible-pair extension property. The counterexample
guards are preserved; no arbitrary pro-etale EP descent, M1 completion, or
Target M completion is claimed. Twelve new proof files passed focused Lean
4.28 checks under the unchanged one-thread, 6500 MB, 180-second bounds;
accepted prerequisites were reused. Receipts and exact source hashes are in
verification/variable-change-group-20261010/source-manifest.json.


## Actual original-family comparison from the intrinsic basis (2026-10-10)

The intrinsic classifier now yields an actual projective scheme isomorphism
with the coefficient pullback of the original universal B,C family. It
carries both original input basis sections to the corresponding original
universal marking, lies over the original coefficient base, and proves the
resulting square with the original universal family cartesian. The algebra
map and marked admissible variable change remain unique. No arbitrary
scheme-isomorphism uniqueness is asserted.

This uses a genuine general variable-change construction, not only pure
scaling. Its homogeneous coordinate equivalence is proved over arbitrary
commutative rings. The actual image denominators cover the transformed
cubic, their localization maps glue, and local inverses give both global
inverse laws. Exact affine X/Y formulas preserve the ordered marking.
The two final consumers are existsUnique_originalMarkedFamilyIso and
existsUnique_originalIntrinsicMarkedFamilyIso.

General origin-section transport and compatibility with the entire scheme
group law have now been proved in the newer group-family milestone above.
Existence and descent of local Weierstrass presentations for arbitrary
elliptic families, independent canonical generic Shimura comparisons with
prescribed action/reciprocity, and healthy-regular full-tower EP remain open.
The finite quotients retain smooth finite-type geometry and only the specified
extensible-pair extension property; the full inverse limit carries EP. All
counterexample guards are preserved. No M1 or Target M completion is claimed.


## Intrinsic three-bases supply the coordinate marking (2026-10-10)

For an arbitrary elliptic Weierstrass equation over a commutative ring with
3 invertible, an intrinsic Drinfeld three-basis given by actual affine
sections now supplies all six coordinate level conditions. Both division
polynomial equations and both coordinate-independence units are derived.
No reducedness, supplied coordinate predicate, or unit tangent denominator
is assumed. Relative dimension one and invertible-torsion etaleness are
proved from the original Y/Z chart geometry of that same equation.

The division equations come from the literal scheme doubling law and its
actual tangent chart. Field tests are used only to detect units and open
containment, so no field-only equality is promoted to an equality over a
nonreduced ring. The pinned FLT polynomial identities and the already proved
original group-law and graph-cover infrastructure are reused.

General original basis sections are now proved to factor through the actual
affine chart: the complement of that chart is contained in the original
origin section, and intrinsic basis disjointness excludes it. The resulting
affine evaluation maps are identified exactly with the input sections.
The final theorem existsUnique_originalMarkedPullback_of_intrinsicThreeBasis
then constructs the unique algebra map from the original B,C coordinate ring
and the unique marked change of variables. Its inputs are only the globally
presented elliptic equation, invertible 3 times its discriminant, and the
original intrinsic basis. No affine factorization or coordinate predicate
is supplied by the caller.

This classifies intrinsically marked globally presented equations. Actual
scheme realization and group-law compatibility of general variable changes
are proved in the newer milestones above. Arbitrary elliptic-family local
Weierstrass presentations and descent, the independent canonical generic
tower with prescribed action/reciprocity, and healthy-regular extension for
the full tower remain open.

The corrected target continues to put smooth finite-type geometry on finite
quotients and EP on the full inverse limit. Finite quotients have only the
specified extensible-pair extension property. The regression guards remain
preserved; neither M1 nor Target M is claimed complete.


## Checked actual pro-etale cover realization (2026-10-10)

The prescribed-marking tower now has proved finite etale surjective
transitions. Each upper square is proved cartesian using the literal
level-three fibres and the original forgetting-map composition law.
Thus transition geometry is inherited by actual base change, with no
surjectivity or geometric-comparison parameter supplied by the caller.

The invertible levels divisible by three form a nonempty directed system:
the product of two levels gives an invertible common refinement. These
actual fibres and transitions instantiate the existing finite etale tower.
The original constructed inverseLimit, its exact projections and its exact
structure map are retained. Its cone over the coefficient base is proved
to be a limit cone. Reusing the published affine-tower faithful-flatness
theorem proves that every projection is flat and surjective, and that the
full structure map is flat and surjective. This constructs genuine
VasiuProEtaleCoverData for that existing limit map.

These conclusions remove the previous full-limit flatness/surjectivity
obligations for this concrete compatible-marking construction. They do not
identify it with the independent canonical generic Shimura tower. The next
substantive comparison still needs the genuine family fine-moduli result,
compatible finite generic isomorphisms and the prescribed action/reciprocity.
Existence and descent of local Weierstrass presentations for arbitrary
elliptic families, and healthy-regular EP for the full model, remain open.
No full-limit smooth finite presentation or finite-level EP is asserted;
the corrected finite/full distinction and counterexample guards remain.
No M1 or Target M completion is claimed.

Three new source files passed focused checks under the unchanged one-thread,
6500 MB and 180-second bounds. One missing, byte-exact published faithfully-flat
limit artifact was restored; accepted auxiliary proofs were reused.


## Checked prescribed-marking tower and its limit (2026-10-10)

The actual original level-three Drinfeld point now determines the literal
compatible-level fibre at every invertible level divisible by three. The
fibre represents genuine upper bases whose exact section-scaling reduction
is P = (0,0), Q = (C,B+C), naturally on all test algebras. The supplied
base-basis parameter has been removed from this concrete tower.

The existing unrestricted level-forgetting maps induce the actual fibre
transitions; their identity, composition, base compatibility and action on
all algebra-valued points are proved. Each fibre is affine and finite etale
surjective over the original coordinate base. Geometric nonemptiness uses
the published genuine lifting theorem for every prescribed lower basis,
including noncoprime level quotients. It does not choose a global upper basis.

The actual scheme diagram now has a constructed inverse limit, with its
projections, structure map and full unique-lifting universal property.
This is a limit of the prescribed-marking fibres, not an identification with
an independently defined canonical Shimura model. The actual compatible-transition pullback and surjectivity are now
proved, and the resulting affine pro-cover realization is recorded in the
newer milestone above. Flatness and surjectivity of this particular full
limit and its level projections are now derived from that construction.

The independent canonical generic tower, compatible finite scheme
comparisons and prescribed action/reciprocity remain open. So do existence
and descent of suitable local presentations for arbitrary elliptic families,
the resulting fine-moduli universal property, and healthy-regular EP for
the full tower. The corrected target still assigns smooth finite type
geometry to finite quotients and EP to the full limit; finite quotients have
only the weaker extensible-pair extension statement. The established
finite-EP and full-limit finite-presentation counterexample guards are
preserved. No arbitrary pro-etale EP descent or M1/Target M completion is
claimed.

All seven new source files were checked under the existing one-thread,
6500 MB, 180-second bounds, reusing accepted proofs. Optional diagnostic-only
axiom-reporting files are outside this tranche; the actual proof files and
matching successful source hashes are recorded in the verification manifest.


## Checked original marking and normalization (2026-10-10)

The prescribed sections P = (0,0) and Q = (C,B+C) now form a genuine
Drinfeld basis on the original universal group scheme over the original
coordinate ring, for every commutative coefficient ring. The proof retains
the global original multiplication-by-three equations, proves that the
original combinations enumerate the literal intrinsic geometric kernel,
and applies the accepted etale section-cover criterion to obtain the exact
graph-product torsion-ideal equality. This includes nonreduced bases.
The existing DrinfeldPoints functor now has a constructed point with
exactly these two section projections; no supplied basis or assumed
geometric comparison is part of this result.

The actual projective normalization isomorphism now preserves the origin
and both prescribed sections. Its affine transport is proved on the
original affine-equation quotient, using the actual projective chart map.
The new theorem is a marked projective-curve comparison. A separate
scheme-level group-law compatibility statement is not claimed here.

The constructed point is now connected to the actual compatible-level
representing fibres and their level-forgetting maps, as recorded in the
newer checked tower milestone above. The supplied base-marking parameter
has been removed from this specialization.
The unrestricted full basis cover remains auxiliary; the principal tower
must reduce to this fixed marking. Existence of compatible local
presentations for arbitrary elliptic families, descent and the fine-moduli
universal property, comparison with an independently defined canonical
generic Shimura tower and its prescribed action/reciprocity, and the
healthy-regular extension theorem remain genuine separate obligations.

The source-faithful target is unchanged: finite quotients are smooth of
finite type, while the full inverse limit carries EP. Finite quotients
have only the source's weaker extensible-pair extension statement.
The finite-level EP and full-limit finite-presentation counterexamples
remain preserved. No arbitrary pro-etale EP descent is used, and no
fatal flaw in the main theorem is inferred from the invalid general
descent remark. M1 and Target M remain open.


2026-10-10: user prioritizes Vasiu only and correction of the full-model versus
finite-level specification before more Néron work. Vasiu remains the main proof priority; DRR resumed under the same exclusive
compiler lane after its separately authorized Muse integration.

Current correction:
- FullPrimeToPSourceConclusion retains actual inverse-limit identification
  and finite-transition presentations of its own quotient projections.
- TargetMSourceFaithful is independent of the legacy spine. Full and finite
  generic objects are distinct; EP belongs to the full model and smooth
  finite type to finite quotients.
- FullPrimeToPSourceConstruction derives the finite-transition quotient
  presentations from the actual smooth tower and inverse-limit property.
  The public input no longer assumes them. Both changed sources passed
  session 1313, with four necessary existing artifacts reused after recovery.
- SourceFaithfulFiniteLevelTransferData retains actual finite generic and
  ambient comparisons. Finite extension is only for extensible pairs and
  remains conditional on the relevant descent theorem.
- The old conversion is archived as text, outside the corrected import path.

Published generic-tower tranche:
- FullPrimeToPTowerGeometry and FullPrimeToPFromFiniteQuotient derive full
  flatness, surjectivity and the pro-etale base projection from tower and
  finite-model geometry, before constructing the full carrier.
- GenericLevelLimit proves the actual generic fibre is the generic-base
  limit of its finite generic fibres.
- GenericLevelComparison constructs the unique comparison with an
  independently supplied generic limit, and TargetMFromGenericTower consumes
  it in the public endpoint with prescribed-action equivariance explicit.
- All five sources passed focused checks. No new missing artifact closure
  or accepted auxiliary audit was needed for them.

Remaining migration: remove full-level sourceComponent_smooth; replace T by
actual all-level cover and extensible-pair geometry; remove hcompact from
the corrected comparison; identify the finite quotient with its own target
normalization; prove exact generic, Hecke and reciprocity compatibility.
A conditional specification repair is not an unconditional M1 proof.

Preserved resumption receipts:
- 89262: original overlap exit124 at180.11s; affine frame descent exit0
  at7.556s, recovered from durable receipts.
- 62313: isolated identity-evaluation formula exit0 at3.759s.
- 55148: original overlap exit1 at14.371s, default heartbeat limit;
  dependents skipped. Bounds unchanged.
The saved frame-gluing and Néron sources are frozen.

Published specification correction: 87733303b3140dbcc98fff98b54077cbdad5bcd6.
Published quotient-presentation construction:
86d0db3f4e6ad603126528bd7deaea1c6daa81cf, branch
claude/vigilant-feynman-rglq6l. The generic-limit comparison and unbundled
full-tower geometry are published at
2f51f4f25da3d14ccb7ba1f68bfd625d1d5ff766. They retain the independently
constructed canonical tower, actual action compatibility and healthy-regular
extension obligations.

The geometric tranche published at e4a0628aa673156082d5ac8197543bcb9a3b7669
constructs the compatible-marking
subfunctor, its actual representing fibre, nested transitions and their
section-scaling point formula. The accepted basis swap is preserved only as
an auxiliary-cover result: it generally changes the prescribed lower marking.
The actual modular marking specialization and fine-moduli universal property
are the next geometry. The explicit normal-coordinate bridge and its natural
base-change theorem passed sessions 34928 and 86761 and are published at
7239532ee325d4597cbebecc81298d6d137c0562. The direct inverse ring comparison
now passed, with no arbitrary-family representation claim: actual algebra
maps of the original ring are naturally equivalent to all nondegenerate
normalized coefficient data, published at
7d65ca06d025f04d08c0aed89007186e7916d7ab. Unique normalization of arbitrary
globally presented marked Weierstrass equations has now passed, with its
direct unique-classifying-map application. The independently defined normal
algebra and explicit comparison also passed. This tranche is published at
4f3164c7e15054346aabc9fe9cd359e67797c2ba. The subsequent focused checks now
prove the actual orbit quotient classification, its arbitrary-base-change
naturality, and the original universal coordinate marking with identity
classifier. The next geometry connects the intrinsic Drinfeld marking;
arbitrary elliptic-family presentation/descent remains open.

Use narrow new checks only. Accepted auxiliary mathematics and existing
negative regression theorems remain unchanged. See the updated roadmap.

## Original universal family and local classifier gluing

The actual original B,C family now satisfies the full universal property for
globally presented coordinate-marked equations: there is a unique algebra
map and a unique admissible change carrying its pullback to the input marked
equation. The proof identifies the inverse representing map with that actual
original family, rather than an abstract normalized representative.

The ordered marking removes every coordinate stabilizer. Pairwise changes
between matching marked presentations are unique and therefore obey the
cocycle equation. The classifier itself now glues uniquely over an affine
open cover: on arbitrary affine covers of the actual pairwise overlaps,
coordinate equivalence forces equality of the restricted classifiers. The
glued morphism is over the given base. Overlaps need not be affine, and
neither equality of local classifiers nor a global comparison is assumed.

The gluing input still includes genuine local marked Weierstrass
presentations and actual restriction maps. Constructing those presentations
for arbitrary elliptic schemes, identifying the intrinsic Drinfeld marking,
and realizing/gluing the family isomorphisms remain necessary. This is not
yet arbitrary elliptic-family representability or the canonical Shimura
comparison.

## Actual projective normalization and geometric section descent

Pure scaling is now an actual isomorphism of the constructed projective
Weierstrass cubics over the original coefficient ring. The proof constructs
the graded coordinate-ring equivalence, transports homogeneous localization
maps, glues the two actual projective charts, and proves both inverse laws.
The genuine Z-chart restriction is explicit. Specializing to the proved unit
u = (B+C)/C gives an isomorphism from the normalized universal projective
curve to the original universal projective curve, over its original base.
The abstract graded-localization argument avoids the earlier kernel timeout
without increasing any proof resource bound.

Separately, GeometricSectionCoverDescent proves that global sections of an
etale morphism are disjoint and exhaustive when their evaluations bijectively
enumerate the actual sections over every algebraically closed field. The
proof uses open-immersion lifting and applies over arbitrary bases; it does
not assume reducedness, a global basis, or the desired graph-cover conclusion.
It supplies the missing geometric-to-global input to the existing exact
graph-product ideal criterion.

The next concrete marking task is to prove that the original sections
(0,0) and (C,B+C), with their literal scheme group law, satisfy that criterion.
Their [3]-annihilation and geometric-basis consumers are saved but have not
yet passed checks; only their necessary published dependency artifacts are
being restored. The projective normalization still needs the separate
origin and marked-section compatibility proofs. Arbitrary elliptic-family
local presentations and descent, the independent canonical generic tower
and its prescribed action, and healthy-regular extension remain open.
The full inverse limit carries EP; finite quotients carry smooth finite-type
geometry and only the specified extensible-pair extension statement.
M1 and Target M are not claimed complete.

## Global annihilation of the prescribed original marking

The distinguished coordinate sections P = (0,0) and Q = (C,B+C) now satisfy
[3]P = O and [3]Q = O as equalities of morphisms on the original constructed
projective group scheme. These are proved over the original coordinate ring
for every commutative coefficient ring, including nonreduced bases. The proof
uses the genuine tangent and opposite-section addition formulas and the
established unit tangent denominator. Both sections consequently lift to the
literal multiplication-by-three kernel. Geometric-point detection is not
used for these global equalities.

The new GeometricTorsionGraphCriterion separately proves that an annihilated
tuple of original sections has graph-product ideal equal to the original
torsion ideal whenever it bijectively enumerates the actual geometric kernel
sections and that kernel is etale. This derives the exact ideal condition
from the accepted open-section cover argument, rather than assuming the
desired global Drinfeld-basis condition. Its index universe supports finite
tuples on arbitrary base universes.

The remaining immediate marking obligation is the explicit geometric
enumeration by the original P and Q. The coordinate-independence, original
kernel comparison, and all-divisor cardinality producers are being combined;
their new consumers have not yet passed checks. Thus no global distinguished
Drinfeld basis or original compatible-marking tower is claimed from this
checkpoint alone. The normalization's origin and marked-section compatibility
remain separate obligations. Arbitrary elliptic-family local presentations
and descent, the independent canonical generic tower with its prescribed
action, and healthy-regular extension remain open. Full EP belongs to the
inverse limit; finite quotients retain smooth finite-type geometry and the
specified extensible-pair extension statement. M1 and Target M remain open.

## The prescribed points are independent on the original field fibres

The actual coefficient-pullback comparison now sends affine fibre points
injectively to sections of the original constructed projective group scheme.
It preserves zero, addition, and all natural multiples. It therefore
transfers the global original-section annihilation equations to the order
of the original coordinate points on every field fibre.

For the prescribed P = (0,0) and Q = (C,B+C), each fibre point has order three.
The unit C separates their x-coordinates and excludes Q from the cyclic
subgroup generated by P. The resulting homomorphism from Z/3 x Z/3 to the
actual affine fibre point group is proved injective and annihilated by three.
All these conclusions use the original coordinate marking and the original
scheme group law. No chosen replacement basis or assumed coefficient-group
comparison enters the statements.

Exhaustiveness in the original intrinsic geometric kernel remains the next
consumer. The accepted actual all-divisor cardinality theorem and the new
injectivity proof provide its inputs; only the necessary existing dependency
artifacts are being restored. The final exact Drinfeld-basis condition and
its use as the base marking of the compatible tower are not yet claimed.
Projective normalization origin/marking compatibility, arbitrary elliptic-
family presentations and descent, the independent canonical generic tower
with its prescribed action, and healthy-regular extension remain open.
The source-faithful full/finite distinction and counterexample guards are
preserved. M1 and Target M remain open.
