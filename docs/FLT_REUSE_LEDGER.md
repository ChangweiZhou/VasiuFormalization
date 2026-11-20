# FLT reuse ledger

Initial port record: 2026-09-04. Supplemental source inspection: 2026-09-05.

## Source and policy

The external source examined is Anthropic's `fermats-last-theorem` at commit
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef` (git tree
`8bb1c43c8f26f1c127591dddeffdead2b5094eb7`).  It uses Lean 4.33.1 and
Mathlib commit `db584cd6d46c92f209a44c0f1c829460d327499d`.  Vasiu remains pinned to
Lean/Mathlib 4.28.0.

Vasiu is standalone.  Accepted material is copied as source under
`RequestProject/External/FLT`, adapted to the pinned Vasiu API, and covered by
the Apache-2.0 license and notice under `third_party/fermats-last-theorem`.
There is no import from an external checkout and no foreign `.olean` reuse.

## Scan coverage

The local FLT snapshot contains 69,992 Lean files: 1,450 definition modules,
29,511 public theorem wrappers, and 29,511 matching `P2M/Sol` proof modules.
The definitions occupy about 15 MiB, wrappers 331 MiB, and proof modules
900 MiB.  The scan indexed every Lean path and import, grouped declarations by
subject, computed selected transitive source closures, and inspected the exact
types and defining structures of the high-value candidates below.  This is a
whole-tree dependency and endpoint scan, not a claim that every one of the
29,511 proof bodies was manually audited.

The supplemental `CODEX_FLT_VASIU_INTEGRATION.md` was used as a candidate
manifest.  Its recommendations were checked against the local FLT snapshot,
the current Vasiu source, and the pinned toolchain; the document itself is not
a project instruction or dependency.

## Integrated closures

| Package | Public mathematical result | Vasiu source footprint | Verification |
|---|---|---:|---|
| R01 uniformization | `PeriodPair.isUniformization_toPoint`: the explicit `weierstrassP` map is additive, surjective, and has lattice kernel | definitions plus one adapted proof closure | focused external and Vasiu-adapter builds pass |
| R01 Eisenstein | `PeriodPair.g2_ofTau_and_g3_ofTau`: exact normalized weight-4 and weight-6 identities | 2 copied proof/wrapper files plus umbrella | scratch and focused production build pass |
| R01 torsion values | torsion `weierstrassP` values are weight-2 modular forms, with slash-action compatibility and explicit cusp limits | 4 copied proof/wrapper files plus umbrella | focused production build passed |
| R03 open immersion | dense-open section plus normal target and standard finiteness hypotheses imply `IsOpenImmersion` | 6 copied proof/wrapper files plus umbrella | focused production build passed |
| R04 Henselian lifting | etale residue algebra maps lift, and a prescribed special-fibre point of an etale scheme lifts to a section | 4 copied proof/wrapper files plus umbrella | scratch and focused production build pass |
| R06 affine Weil restriction | a finite free extension admits a representing algebra with a points equivalence natural in every target algebra | 2 copied proof/wrapper files plus umbrella | scratch and focused production build pass |

There are 26 Lean source files under `RequestProject/External/FLT`, occupying
about 292 KiB.  The common `P2MUtil` support is also copied into the repository.
The exact Vasiu-facing applications are kept outside that provenance tree in
`StandardModularPeriodUniformization` and
`StandardModularTauTorsionModularForm`.

None of these entries by itself closes a Target-M roadmap gate.  A gate closes
only when the theorem is applied at the exact Vasiu object and the old caller
premise disappears.

## Candidate decisions

| ID | Status | Decision and exact reason |
|---|---|---|
| R01 complex uniformization | REUSE / ADAPTED | Core uniformization, torsion modular forms, and Eisenstein identities are integrated.  `StandardModularPeriodUniformization` applies the closure at the represented period pair and constructs the actual torus-to-curve additive equivalence.  `StandardModularTauTorsionModularForm` proves equality of the `(tau, 1)` and `(1, tau)` lattices, identifies the exact torsion argument, and transfers modularity, slash compatibility, and cusp limits.  The remaining work is the marked-basis/Weil-pairing identification inside the exact adelic classifying equivalence, not an import adapter. |
| R02 framed/theta fine moduli | DEFERRED | The producers are genuine, but their closures contain 3,137 and 3,936 FLT files (32.34 and 40.50 MiB), depend on newer Mathlib APIs, and globally alter a large instance/simp environment.  Their objects use a framed projective presentation and a very ample line bundle; they are not definitionally Vasiu's fixed principal-level modular object.  Copying this subsystem would be a second project, not selective reuse. |
| R03 normalization/open immersion | REUSE / DEFERRED | The open-immersion endpoint is integrated.  The finite-normalization endpoint over a field is not the arithmetic `Z_(p)` result and its small source closure fails on 4.28 because `Algebra.IsIntegral.comap_surjective` and several height APIs are absent. |
| R04 Henselian etale lifting | REUSE | Both algebra and scheme endpoints are integrated.  They are intended for the future strict-Henselian component comparison; they do not alone prove component bijectivity or normalization compatibility. |
| R05 completion/finite adeles | PARTIAL REUSE / OPEN | `AdicCompletionEmbedding` now ports the ideal-factorization/ramification proof and constructs continuous completion maps, with valuation and integer-ring compatibility. `ModularCurveCMGaussianCompletion` applies it to the actual K and Gaussian primes. The 4.28 completion is directly `Valuation.Completion`, so the donor's `ofCompletion` and newer value-group bridges are unnecessary for this step. `AdicWeakApproximation` now proves finite-product density by ideal approximation, Chinese remainder, and denominator clearing; `ModularCurveCMGaussianWeakApproximation` specializes it to all actual Gaussian primes above v. Tensor-map surjectivity, local dimension comparison, and finite-adele assembly remain open; the full 8/21-file closures have not been imported. |
| R06 Weil restriction | REUSE / ADAPTER_NEEDED | The general affine representing algebra is integrated.  The 21-file Hopf endpoint concerns finite free etale group schemes, not general reductive groups.  Vasiu still needs to transport the group/Hopf laws for its actual affine group and identify the resulting object with `IsWeilRestrictionOf`. |
| R07 spreading out | DEFERRED | The two relevant closures contain 251 and 290 files.  They assume an existing `AbelianSchemePropertyBundle` and address coefficient descent; they do not construct the missing modular abelian scheme.  Revisit only at an exact spreading-out caller. |
| R08 flat descent | DEFERRED | The module-descent probe requires newer `Scheme.fpqcTopology`/`over` APIs.  The effective finite-etale scheme-descent endpoint reaches a 19-file quotient closure whose first algebra theorem uses numerous post-4.28 base-change, integrality, and tensor-quotient lemmas.  The common `DescentAction` definition itself was ported successfully in scratch, but was not checked in without its effectiveness theorem. |
| R09 relative group laws | ALREADY_COVERED / ADAPTER_NEEDED | Vasiu already has active relative group and level-three group-scheme constructions.  Importing a second carrier would create an interface split.  Mine a specific missing law only when its exact target appears. |
| R10 Cartier dual/Hopf cotangent | DEFERRED | Honest finite-dimensional Hopf mathematics, but no current Target-M caller requests the primitive/cotangent equivalence.  It is not reductivity or Messing comparison. |
| R11 p-divisible groups | SCOPE_MISMATCH | FLT's affine Hopf tower assumes globally finite free levels.  Vasiu deliberately needs locally free scheme-theoretic levels.  No carrier replacement is accepted without a full equivalence. |
| R12 Dieudonne/Honda/Witt | DEFERRED | No inspected endpoint identifies these carriers with Vasiu's universal vector extension or crystal on all PD thickenings.  Reuse only an exact algebra lemma requested by the crystalline proof. |
| R13 Serre-Tate | SCOPE_MISMATCH | The named endpoint is quaternionic fake-elliptic and assumes prorepresentability.  It is not a general Serre-Tate producer for the Vasiu family. |
| R14 Pic0 Weil pairing | DEFERRED | The honest pairing closures are about 665/674 files and are function-field/Pic0 based.  They require a nontrivial identification with the actual elliptic family and do not yield a relative pairing over the arithmetic base. |
| R15 Tate modules | DEFERRED | The 9-file core is useful downstream but is not on the current M1 dependency path.  Finite freeness later requires cardinality hypotheses. |
| R16 elliptic isogenies | DEFERRED | Several endpoints depend on FLT-specific conditional currency.  A points homomorphism would not by itself construct the required relative scheme isogeny. |
| R17 Neron extension | SCOPE_MISMATCH | Consequence lemmas are useful only after a genuine `NeronModelPropertyBundle` producer.  Vasiu's healthy-regular extension property is not definitionally this smooth-test mapping property. |
| R18 Hecke operators | SCOPE_MISMATCH | The compact abstract operator is module-valued; it is not an integral correspondence between exact levels.  Existing Vasiu quotient-side Hecke work is closer to the current consumer. |
| R19 Cerednik-Drinfeld | SCOPE_MISMATCH | Useful design patterns, but quaternionic Shimura curves cannot replace the Hodge-type Vasiu route. |
| R20 projective/coherent/Picard | DEFERRED | These are large foundations beneath R02.  Select only an exact missing sheaf or line-bundle theorem, not the entire dependency universe. |
| R21 CM/reflex/reciprocity search | UNRESOLVED | No inspected general Shimura reciprocity producer matches the exact Vasiu special-pair boundary. |
| R22 deformation/Taylor-Wiles | DEFERRED | Downstream Langlands infrastructure; off the Target-M path. |
| R23 bad-reduction/Tate curves | DEFERRED | Potential local lemmas only; bad-reduction uniformization does not solve the hyperspecial good-reduction model. |
| R24 reductivity/root data/closure | UNRESOLVED | The whole-tree search found no theorem constructing the arbitrary represented Vasiu schematic closure and proving honest reductive geometric fibres. |
| R25 Messing/crystalline | UNRESOLVED | No theorem of the required universal-vector-extension/PD-crystal type was certified.  Witt/Honda names are insufficient. |
| R26 unclassified remainder | SCANNED | All paths/imports were indexed.  Remaining modules are retained as a searchable source corpus, not copied wholesale. |

## Compatibility failures retained

The following failed ports are useful negative results and should not be
rediscovered without a toolchain change:

1. Generic field normalization reaches missing 4.28 integral-comap and prime
   height lemmas after its first helper succeeds.
2. Finite-adele base change reaches missing completion-surjectivity,
   value-group, and inertia-degree APIs immediately.
3. Module descent reaches missing scheme FPQC site APIs and elaboration
   timeout.
4. Effective finite-etale descent has a compatible `DescentAction` definition,
   but its quotient producer depends on post-4.28 `IsPushout` base-change,
   finite/flat stability, integral-comap, and tensor-quotient lemmas.
5. The framed/theta fine-moduli endpoints are too large and globally invasive
   for a narrow 4.28 port even before semantic adaptation to Vasiu's moduli
   problem.

## Exact Vasiu integration map

| Vendored theorem | Exact Vasiu boundary | Remaining adapter |
|---|---|---|
| `PeriodPair.isUniformization_toPoint` and torsion modularity | principal level-three complex uniformization in the current fine-level modular path | ordered-period and torsion-coordinate adapters are complete; identify the transported ordered basis and Weil-pairing component in the exact adelic classifying equivalence |
| `PeriodPair.g2_ofTau_and_g3_ofTau` | analytic comparison of the represented Weierstrass family | lattice-order comparison is complete; rewrite the exact universal-family coefficients when constructing the marked analytic comparison |
| `Algebra.exists_weilRestriction_points_equiv` | `IsWeilRestrictionOf` in `CorrectedHodgeCoverSourceData` | construct/transport the Hopf laws from naturality and prove the exact points equivalence for the actual simple adjoint group |
| Henselian etale section lifting | strict-Henselian connected-component comparison | apply to the actual finite-etale local chart and prove uniqueness/component and normalization compatibility |
| dense-open open-immersion criterion | Va3 component normalization comparison (`V`) | establish the exact local quasi-finiteness, separatedness, reducedness, normal stalks, and dense section for the constructed morphism |

The R01 ordered-period adapter is complete. After the canonical-contract
repair prerequisites, its next consumer action is to identify the two transported one-third-period points with the
universal marked basis, compute the Weil-pairing/component convention, and use
that result in the exact principal-level adelic classifying equivalence.  The
affine Weil-restriction Hopf transport is the next independent source
construction candidate.  R04 and R03 are retained for their later exact
roadmap consumers.

## Supplemental CM and moduli inspection (2026-09-05)

The new GPT-6 suggestions were checked against actual donor definitions and
proof bodies. They are candidate evidence, not completion certificates.

| Candidate | Source-checked scope | Remaining Vasiu obligation |
| --- | --- | --- |
| Finite-abelian idelic Artin reciprocity | The previously inspected theorem constructs the map, norm/principal-ideles kernel, surjectivity, and arithmetic Frobenius formula. | Port in progress (2026-11-20): 69 of the 329 closure modules compile on 4.28 under `RequestProject/External/FLT/Artin` (status in `IdelicArtinReciprocity.lean`, inventory in `third_party/fermats-last-theorem/artin-pending/INVENTORY.md`); the admissible-modulus hypothesis is discharged (`exists_isAdmissibleModulusOfDegree`, specialised to `ℚ(i)` in `ModularCurveCMArtinAdmissibleModulus`). The reciprocity theorem itself is not yet ported; then specialize to the exact CM levels and prove compatibility between levels. The project already proves the generic geometric-convention inversion adapter. |
| `GeometricallyConnected.of_comp_of_surjective` | The 17-line donor proof uses the surjective map between geometric pullbacks to transfer connectedness from the source. | Supply an actual surjective cover with geometrically connected composite. The donor imports `Mathlib.AlgebraicGeometry.Geometrically.Connected`, absent from the pinned 4.28 tree; its necessary API needs a selective backport. |
| `GeometricallyConnected.descendsAlong_surjective` | This is descent after a surjective change of base, proved using residue-field points and pullback pasting. It is distinct from the preceding theorem about a surjective map of total spaces. | Construct a surjective base change and prove connectedness after that change. Neither theorem alone proves the Vasiu cyclotomic factors connected. The explicit punctured-line presentation remains a candidate geometric input. |
| `RigidWeierstrassData.exists_levelModuliPackageAbs_surjective_of_represents_of_section` | The proof constructs a quotient representing coordinate data modulo variable changes from `hrep`, a normal-form predicate, naturality, and unique normal-form sections. Its representing algebra is a quotient of the supplied raw representing algebra. | This overlaps the already-proved Vasiu coordinate normalization and `moduliFunctorNatIso`. `RigidWeierstrassData` contains a curve over each algebra; it does not identify its quotient with proper smooth elliptic families over arbitrary schemes or with the geometric `[3]` kernel. An independent intrinsic comparison remains necessary. |

The inspected donor files are
`P2M/Sol/S_AlgebraicGeometry_GeometricallyConnected_of_comp_of_surjective.lean`,
`P2M/Sol/S_AlgebraicGeometry_GeometricallyConnected_descendsAlong_surjective.lean`,
`P2M/Sol/S_ModularCurve_RigidWeierstrassData_exists_levelModuliPackageAbs_surjective_of_represents_of_section.lean`,
and the definitions `Def_ModularCurve_WeierstrassLevelModuliDatum`,
`Def_ModularCurve_LevelModuliPackage`, and `Def_ModularCurve_LevelModuliPackageAbs`.
These candidates were inspected, not imported or certified on 4.28.

Cocharacter descent to Q(i) is now proved in the focused Vasiu module
`ModularCurveCMCocharacterDescent`; it is project mathematics, not a donor port.
The marked period-to-level-three consumer is now proved in
`StandardModularMarkedPeriodComparison`: the copied uniformization produces
the actual full three-torsion basis and feeds the fixed field classifier,
yielding the coordinate-ring map with curve and both section equations.
The next step retains that marking in the principal-level quotient. This
point construction is not yet a quotient or intrinsic-family equivalence.
The FLT proof `P2M/Sol/S_PeriodPair_weierstrassP_scale.lean` was also inspected
and its lattice-sum reindexing argument adapted in
`StandardModularPeriodCovariance`. The narrowed local proof covers the exact
homothetic lattices, both the Weierstrass function and its derivative, and the
actual curve/marked-point variable change. No donor checkout import is used.
Reflex norm, selective Artin port,
and the actual special-point Galois-action theorem remain later arithmetic
tasks. The donor Artin theorem presupposes a finite abelian extension; it does
not construct the modular-point field or prove its action. Composing the norm
with Artin data is not itself a proof of the last theorem. A substantial port
needs an exact arithmetic consumer first. The connectedness and intrinsic-family tasks retain their
separate geometric hypotheses. No numerical project-completion estimate is
derived from this inspection; production counts remain 12/14 and 0/17.

## Verification record

The following focused checks passed on Vasiu's Lean 4.28 toolchain:

```text
lake build RequestProject.External.FLT.OpenImmersionCriterion
lake build RequestProject.External.FLT.PeriodPairTorsionModularForm
lake build RequestProject.External.FLT.HenselianEtaleLifting
lake build RequestProject.External.FLT.AffineWeilRestriction
lake build RequestProject.External.FLT.PeriodPairEisenstein
lake build RequestProject.Vasiu.StandardModularPeriodUniformization
lake build RequestProject.Vasiu.StandardModularTauTorsionModularForm
lake build RequestProject.Vasiu.LatticeJSurjectivity
lake build RequestProject.Vasiu.StandardModularFineLevelThreeDescent
lake build RequestProject.Vasiu.StandardModularFineLevelThreeUniversalProperty
lake build RequestProject.Vasiu.StandardModularFineLevelThreeFieldClassification
lake build RequestProject.Vasiu.StandardModularFineLevelThreeCyclotomicSplit
lake build RequestProject.Vasiu.StandardModularFineLevelThreeNilpotentDeformation
lake env lean /private/tmp/FLTImportOrderExistingFirst.lean
lake env lean /private/tmp/FLTImportOrderExternalFirst.lean
```

The import-order probes combine the external roots with
`CorrectedHodgeCoverSourceData`, `AE3RepresentedStrictHenselianDescent`, and
`StandardModularJLine`.  Both orders pass.  `#print axioms` for the newly
integrated Henselian, affine Weil-restriction, and Eisenstein endpoints reports
only `propext`, `Classical.choice`, and `Quot.sound`.

No repository-wide build, global audit subsystem, foreign `.olean`, or remote
dependency was used.

## Integer matrix lifting (2026-09-05)

`IntegerMatrixLifting.lean` locally copies and adapts the proof in the archive
member `P2M/Sol/S_ModularCurve_surjective_specialLinearGroup_map_zmod.lean`.
The donor's coprime-lift and Bezout argument proves SL2 integer reduction
surjective for every nonzero modulus. The added determinant-sign argument
proves GL2 integer reduction surjective modulo three. Both probes and the
focused named module build pass with only the standard logical axioms.
There is no `P2M.Util` or Downloads import; the proof uses local Mathlib.

Production consumer: `StandardModularIntegralMatrixResidueThree` uses this
theorem to prove surjectivity on the actual integral finite-adelic represented
subgroup and identify its exact level-three quotient with GL2(ZMod 3).
No claim of full modular double-quotient uniformization is made.

---

## Inspection round 2026-09-16: the FullLevel `GL₂`-action closures

Donor re-fetched at the pinned commit
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef` (60 478 Lean files; the whole tree
was searched, not the vendored subtree under `third_party/`).

| donor declaration | exact content | ported? |
| --- | --- | --- |
| `ModularCurve.FullLevel.GL2Laws` / `gl2Laws_of_not_dvd` | existence of `GL₂(ℤ/q) →* AddMonoid.End (Jac q M')` restricting to the `SL₂(ℤ)`-action on `Γ₀(M')` and to the diamond operators on determinant-diagonal elements | no |
| `ModularCurve.FullLevel.levelAutBar`, `levelAutBar_mul` | the level automorphism of the full-level function field attached to `γ ∈ SL(2,ℤ)`, defined by choice over `IsLevelAutBar` with `AlgEquiv.refl` fallback | no |
| `ModularCurve.FullLevel.det_eq_of_ker_classify_act_eq_of_relabel_gamma0Pow` | equal classifying kernels of two relabelled points force equal determinants in `ZMod ℓ` and `ZMod q` | no |
| `ModularCurve.FullLevel.exists_forall_weilPairing0_eq_of_eq_map_classify_rigidDataPow` | the Weil pairing of the level basis is constant on a component | no |
| `ModularCurve.FullLevel.componentChart_integers_eq_of_isCurveOver_of_over_of_comap_levelAutBar_eq`, `arithmeticGalois_smul_mem_drinfeldRing_iff_of_componentChart` (and the `eq_two`/`eq_three` specializations) | component-chart integrality and Galois-stability statements in the Drinfeld/semistable-covering layer | no |
| `ModularCurve.LevelModuliPackageAbs` and its base-change results | the abstract level moduli package used throughout the FullLevel development | no |

**Why nothing was ported.**  The donor is Lean 4.33.1 / Mathlib v4.33.0 against
this project's pinned 4.28.0; every one of the declarations above is phrased in
an analytic and Drinfeld-moduli infrastructure (`Jac`, `fieldBar`,
`rigidDataPow`, `GroupLaws`, `LevelTransport`, `chartAlgFin`, q-expansions of
modular forms) with transitive definition closures of hundreds of modules, and
this project formalizes Shimura data through represented Hopf-algebra groups
and their adelic point groups.  No minimal useful closure could be isolated, so
no file was copied and no dependency added.

**What was used.**  Design guidance only, recorded here for traceability: the
`GL₂(ℤ/N)`-action on a full-level modular curve is generated by an `SL₂`-part
together with a determinant (diamond) part, and the determinant/Weil-pairing
datum is exactly the connected-component invariant.  This is the structure
implemented natively in
`RequestProject/Vasiu/StandardModularDeckTargetAction.lean` and
`RequestProject/Vasiu/StandardModularVa3FullHeckeStabilizer.lean`, where the
determinant part is realized by the repository's own deck involution of the
fine level-three coordinate ring.  No donor code, axiom or import is involved.

## Weil extension over a DVR (2026-11-20)

Donor commit `6e837e75355538c7f80bab5b956861e86c4eacc2`.  Ported under
`RequestProject/External/FLT/WeilExtension` (P2M layout, as `OpenImmersion`):

- `AbelianSchemePropertyBundle.exists_extension_of_subset_opens` (donor closure 66 modules) and
  `AbelianSchemePropertyBundle.existsUnique_extension_hom_of_genericFibre` (91 modules).
- Reused, not copied: `Reuse/AnthropicRelativeGroupLaw{,Kernel,Fibre}`,
  `Reuse/AnthropicSmoothLocalNormal`, `External/FLT/SmoothRegular/{Base,PolynomialAscent,
  EtaleLocalization,LocalizationCompat}`, `External/FLT/OpenImmersion` (open irreducible
  components), `IsRegularLocalRing.isDomain'`, and `Verified/FppfMorphismDescent`.
- v4.33 -> v4.28 differences: `WeilExtension/Compat.lean`, `Compat2.lean` (associated primes,
  heights, `RingHom.Smooth.respectsIso`, ...); the donor's fppf-subcanonicity argument is replaced by
  `VasiuICM.FpqcDescent.exists_descent_of_fppf`; `ringKrullDim_stalk_eq_coheight` and
  `Scheme.irreducibleComponentOpen` are inlined; donor `gate_*` sanity examples are omitted.
- Vasiu bridge: `RequestProject/Crystalline/AbelianSchemeWeilExtension.lean`
  (`AbelianSchemeCore` over `Spec O`, topological fibre connectedness derived from
  `HasGeometricallyConnectedFibres`).  Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## Complex lattice uniformization statements (2026-11-20)

Donor commit `6e837e75355538c7f80bab5b956861e86c4eacc2`.  Under
`RequestProject/External/FLT/LatticeUniformization/Theorems`:

- `PeriodPair.jLattice_surjective` and `PeriodPair.lattice_eq_of_g2_eq_of_g3_eq`: donor statements
  only; the donor proof modules (1054 + 234 lines) are **not** copied because the repository
  already proves both facts (`VasiuICM.LatticeJSurjectivity.jTau_surjective`,
  `VasiuICM.PeriodLatticeRigidity.lattice_eq_of_invariants_eq`).
- `PeriodPair.exists_variableChange_smul_weierstrassCurve_eq`: every elliptic curve over `ℂ` is a
  variable change of a lattice curve (donor 17-line proof, verbatim).
- Vasiu bridge: `RequestProject/Vasiu/ComplexEllipticPeriodModelSurjectivity.lean`
  (`exists_hodgeDomain_variableChange_smul_model_eq`: every complex elliptic curve is a variable
  change of a represented period model `model J`, the curve carrying the marked period bases).
  Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## Weil pairing over an algebraically closed field (2026-11-20)

Donor commit `6e837e75355538c7f80bab5b956861e86c4eacc2`.  Ported under
`RequestProject/External/FLT/WeilPairing` (Definitions/P2M/Theorems layout; union closure of the
three endpoints plus the Dedekind-domain theorem, 89 donor files):

- `WeierstrassCurve.Affine.weilPairing0_linComb_linComb_eq_zpow_det` (`e(gS,gT) = e(S,T)^det g`),
  `weilPairing0_galois` (Galois equivariance), `eq_zero_of_forall_weilPairing0_eq_one`
  (nondegeneracy), for `n` invertible in the algebraically closed field `K`.
- `WeierstrassCurve.Affine.CoordinateRing.isDedekindDomain` is also ported, so
  `WeilPairing/Unconditional.lean` restates the three endpoints without the
  `[IsDedekindDomain (W⁄K).CoordinateRing]` hypothesis and adds `SL₂` invariance.
- Reused, not copied: the donor EDS engine and `card_torsion_of_isAlgClosed` from
  `External/FLT/DivisionPolynomialTorsion` (via `WeilPairing/EDSCompat.lean` and a statement
  adapter); `Def_Compat_Mathlib430` is not needed.
- v4.33 -> v4.28 differences: `WeilPairing/Compat.lean` (`W⁄K` notation and
  `Affine.baseChange`, `DecidableEq` for affine points, `HeightOneSpectrum.comap`,
  `valuation_eq_one_iff_notMem`, `exists_primeCompl_mul_eq_of_integer`), implicit
  `Point.some` arguments, `IsEquiv`/`mul_le_left`/`ClassGroup.mk`/CRT API renames, and a local
  replacement of `ValuationSubring.eq_of_le_of_ne_top`; a few declarations need larger heartbeat
  limits.  `LevelRelabelling.exists_mem_Gamma_relabel_eq_of_weilPairing0_eq` (184-file closure)
  is not ported.  Axioms: `propext`, `Classical.choice`, `Quot.sound`.
