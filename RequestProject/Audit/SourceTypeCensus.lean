import RequestProject.Audit.Attributes
import RequestProject.Conditional.HodgeCoverTheory
import RequestProject.Conditional.GoodHodgeCoverData
import RequestProject.Conditional.GoodHodgeCoverClassicalCases
import RequestProject.Conditional.PreabelianCorrectedPassage
import RequestProject.Conditional.CorrectedHodgeCoverSourceData
import RequestProject.Conditional.CorrectedPreabelianTransferSourceData
import RequestProject.Conditional.AffineAmalgamatedGroup
import RequestProject.Conditional.DerivedCentreReductivity
import RequestProject.Conditional.VasiuAE3ActualSourceData
import RequestProject.Conditional.AE3PiLocalizedGroup
import RequestProject.Conditional.AE3ConstructedPiClosure
import RequestProject.Conditional.AE3ComponentGroups
import RequestProject.Conditional.AE3OverlapGroups
import RequestProject.Conditional.AE3GlobalAmalgamation

/-!
# Machine-readable source-type census of the semantic signatures

Gate G3 answers "is this caller-selected field *disclosed*?".  It does not
answer "can the Lean type of this field denote the source object it is named
after?".  A G3 justification therefore means **known and disclosed**, not
**source-type faithful**.

This module records the second answer as governance metadata, using

```lean
@[moonenv_source_type_status STATUS "…reason…"]
```

with `STATUS` one of `Moonenv.sourceTypeStatuses`.  One status is attached per
signature: the **governing** (worst) status of its fields, under the ordering

```text
TYPE_EXACT
  < TYPE_FAITHFUL_BLUEPRINT
  < STRUCTURALLY_REAL_BUT_WRONG_BASE
  < SOURCE_INDEXED_BUT_UNDER_TYPED
  < DETACHED_SEMANTIC_PREDICATE
  < BARE_PROP_PLACEHOLDER, CONCLUSION_EQUIVALENT_INTERFACE
```

The field-by-field classification, which is what actually matters, is the
document `GLOBAL_SOURCE_TYPE_CENSUS.md`; the reasons below name the field group
that determines the governing status and point at that document.  The statuses
are rendered by `Moonenv.sourceTypeCensusSection`; the generated
`AUDIT/gate_report.md` they used to be published in was retired with the audit
subsystem.

This is *not* mathematics and *not* a gate result: nothing here proves or
disproves anything, and no status downgrades or upgrades a gate finding.
-/

namespace Moonenv.Registry

/-! ## Hodge-cover cluster -/

attribute [moonenv_source_type_status SOURCE_INDEXED_BUT_UNDER_TYPED
  "Governing defect: the group-theoretic layer. `ShimuraDatum` is an arbitrary \
type; `AdjointGroup`/`DerivedGroup` are operations on bare `Type u` + `Group`, \
i.e. on abstract groups of points, and `IsIsogeny`/`IsCentralExtension` are \
predicates on `G →* H` for such groups, which cannot determine an isogeny of \
ℚ-groups (SL2 → PGL2 on ℚ-points is neither surjective nor of finite kernel). \
Repaired parts: the reflex-field codomain and compositum are now actual \
intermediate fields of one `AlgebraicClosure ℚ`; the good-lattice notion is \
indexed by `GoodLatticeSourceContext`; perfect alternation is the global \
Mathlib-based definition. Field-by-field breakdown in \
GLOBAL_SOURCE_TYPE_CENSUS.md §2."]
  VasiuICM.HodgeCoverTheory

attribute [moonenv_source_type_status SOURCE_INDEXED_BUT_UNDER_TYPED
  "Field side repaired (cheap cluster): `field : TotallyRealUnramifiedField p` \
is an actual `NumberField` carrying Mathlib's `NumberField.IsTotallyReal` \
instance together with `IsUnramifiedNumberFieldAt F p`, so `F` is no longer an \
arbitrary type and total reality / unramifiedness are no longer caller-chosen \
predicates. Residual defect: the group side. \
`SimpleAdjointGroupOverF` is a bare `Type u` + `Group`, \
`IsAbsolutelySimpleAdjointOverF` is a predicate on such a group, and \
`weilRestriction : Type u → Type u` is an operation of the structure rather \
than the actual `Res_{F/ℚ}`; all three are blocked on the algebraic-group \
carrier (cluster 4). See GLOBAL_SOURCE_TYPE_CENSUS.md §4 and \
ARCHITECTURE_INVERSION_CHEAP_CLUSTER_REPORT.md."]
  VasiuICM.GoodHodgeCoverWeilRestrictionSource

attribute [moonenv_source_type_status DETACHED_SEMANTIC_PREDICATE
  "Governing defect: `IsReductiveIntegralGroup : Type u → Prop` is a predicate \
on a bare type, so it cannot express reductivity of an integral group scheme. \
The PEL centralizer itself is honest — `PELGroup` is the actual subtype of `H` \
commuting with the chosen endomorphisms and carries a `Group` structure — but \
`Endomorphism` and `commutesWith` are still caller-chosen. See \
GLOBAL_SOURCE_TYPE_CENSUS.md §5."]
  VasiuICM.ATypePELRefinementData

/-! ## Residual preabelian cluster -/

attribute [moonenv_source_type_status BARE_PROP_PLACEHOLDER
  "Governing defect: the four identification fields \
(`SourceReflexFieldIdentification`, `SourceHyperspecialIdentification`, and \
their target counterparts) are bare `Prop`s stored with their own witnesses, so \
they assert nothing about any object. Independently, the carriers \
`SourceNormalization`, `TargetNormalization`, `FiniteLevel`, \
`LowerIntegralModel` are arbitrary types with no scheme, normalization or \
model structure, so `IsProEtale…`, `IsRegularFormallySmooth`, \
`Has…ExtensionProperty` and `Is…IntegralCanonicalModel` are detached \
predicates rather than external-but-faithful ones. See \
GLOBAL_SOURCE_TYPE_CENSUS.md §6."]
  VasiuICM.CorrectedPreabelianSourceData

attribute [moonenv_source_type_status CONCLUSION_EQUIVALENT_INTERFACE
  "Governing defect: the structure contains `CanonicalWittLiftDensity : Prop` \
and `ZariskiNagataPurity : Prop` together with their witnesses, plus a field \
that maps those witnesses directly to finite étaleness of every transition \
map — the conclusion the endpoint derives. The package therefore supplies the \
result rather than the input. See GLOBAL_SOURCE_TYPE_CENSUS.md §7."]
  VasiuICM.GSTActualFiniteLevelSupplierTheorem

attribute [moonenv_source_type_status BARE_PROP_PLACEHOLDER
  "Governing defect: `SourceCenterCondition`, `ReflexFieldCondition` and \
`CompatibleHyperspecial` are bare `Prop`s paired with their own witnesses; \
`IntermediateHasSameDerivedGroup` is a caller-chosen relation between two \
arbitrary datum types. Only `n : ℕ` and `4 ≤ n` are typed source data. See \
GLOBAL_SOURCE_TYPE_CENSUS.md §8."]
  VasiuICM.GSTResidualDnHActualSourceData

/-! ## AE.3 affine descent cluster -/

attribute [moonenv_source_type_status TYPE_EXACT
  "Migrated (public AE.3, step 1). `LocalAffineGroup i` is now an actual \
`VasiuICM.AffineGroupHopf D.R`, i.e. a commutative finite-type Hopf algebra, and \
`localCoordEquiv` is an actual `D.R`-algebra equivalence between the diagram's \
local coordinate algebra and the affine group's own coordinate algebra. The \
former `LocalAffineGroup : Type uG` / `localGroup : Group _` / \
`localCoordinateRing` / `localCoordinateRing_eq` fields are gone, and the \
ordinary group is derived as `AffineGroupHopf.Points`. Residual caveat: the \
identification is an `AlgEquiv` rather than a `BialgEquiv` because the ambient \
`FiniteAffineAmalgamDiagram` is typed at the algebra level and its `D.Local i` \
carries no coalgebra structure to compare with. See \
PUBLIC_AE3_LOCAL_GROUP_MIGRATION_REPORT.md and GLOBAL_SOURCE_TYPE_CENSUS.md §9."]
  VasiuICM.FiniteAffineAmalgamDiagram.LocalAffineGroupDescentData

attribute [moonenv_source_type_status TYPE_EXACT
  "Migrated (public AE.3, step 2). `DescendedAffineGroup` is now an actual \
`VasiuICM.AffineGroupHopf D.R` and `coordinateEquiv` is an actual \
`D.R`-algebra equivalence between the compatible-family equalizer \
`D.Equalizer` and its coordinate algebra, so effectivity of the descent is \
expressed: the Hopf structure and the finite-type property are carried by the \
object and cannot be omitted. The local pullbacks are affine-group morphisms \
`AffineGroupHopf.Hom (L.LocalAffineGroup i) DescendedAffineGroup`, and \
`localPullback_coord` pins their underlying algebra map to the actual \
evaluation `D.equalizerEval i`. The former `DescendedAffineGroup : Type uG`, \
`descendedGroup : Group _`, `coordinateRing` and `coordinateRing_eq` fields are \
gone, and no detached `IsRepresentable`/`IsAffine`/`IsFiniteType` replaced \
them. See PUBLIC_AE3_DESCENDED_GROUP_MIGRATION_REPORT.md and \
GLOBAL_SOURCE_TYPE_CENSUS.md §9."]
  VasiuICM.FiniteAffineAmalgamDiagram.AffineGroupDescentEffectivity

attribute [moonenv_source_type_status TYPE_FAITHFUL_BLUEPRINT
  "Smoothness is now exact: `localSmooth` and the descended conclusion use \
`AffineGroupHopf.IsSmooth`, definitionally `Algebra.Smooth` on the actual \
coordinate algebra. `IsReductiveAffineGroup` remains a caller-selected \
predicate on represented affine groups, and both local-to-global descent \
theorems remain supplied standard interfaces. Hence the structure is still a \
TYPE_FAITHFUL_BLUEPRINT rather than TYPE_EXACT. See \
GLOBAL_SOURCE_TYPE_CENSUS.md §9."]
  VasiuICM.FiniteAffineAmalgamDiagram.QuotientCoverDescentTheorems

attribute [moonenv_source_type_status TYPE_EXACT
  "Repaired by the public AE.3 schematic-closure migration. The former \
`SchematicClosure : Set AmbientGL` (a subset of an arbitrary type), the bare \
`embedding`, and the two set inclusions `closureMinimality` / \
`flatGenericDensity` are gone. The ambient object is an actual \
`VasiuICM.AffineGroupHopf D.R`; the amalgamated group is an actual closed \
subgroup of it (a `VasiuICM.HopfIdeal` of the ambient coordinate algebra) \
identified with the descended affine group by a *bialgebra* equivalence \
(`≃ₐc[R]`, so the identification is one of affine groups and not merely of the \
underlying affine schemes; the algebra-level equivalence is derived from it); \
the generic fibre is the constructed base change and the generic-fibre \
subgroup an actual Hopf ideal of its coordinate algebra; and flatness over the \
base is `Module.Flat`. The schematic closure is no longer a datum but the \
contracted ideal, and the endpoint equality is proved rather than assumed. \
Scope caveat: TYPE_EXACT here means every object and property is properly \
typed. It does **not** mean flat schematic closure is proved from \
first principles: the package still *supplies* the hard geometric inputs \
(`descendedIdeal`, i.e. an actual Hopf closed-subgroup realization of the \
descended group, its flatness `descendedFlat`, and the generic-fibre identity \
`genericFibre_eq_original`), and the theorem derives the equality with the \
schematic closure from them by extension–contraction and saturation. Coideal \
descent likewise is not proved from contraction alone; it is supplied through \
the actual descended Hopf ideal and transported across the proved closure \
equality. See GLOBAL_SOURCE_TYPE_CENSUS.md §9 and \
PUBLIC_AE3_SCHEMATIC_CLOSURE_MIGRATION_REPORT.md."]
  VasiuICM.FiniteAffineAmalgamDiagram.AmalgamatedEmbeddingClosureData

attribute [moonenv_source_type_status SOURCE_INDEXED_BUT_UNDER_TYPED
  "Mixed signature. Its base layer is genuinely typed with Mathlib notions \
(noetherian local integral `R₀`, a reduced strict-henselian extension spelled out as \
`HenselianLocalRing` + `IsSepClosed` residue field + `IsLocalHom`, a finite \
free module, an idempotent endomorphism and its range, an actual nilpotent \
ideal, and an actual coordinate-algebra descent diagram): those fields are \
TYPE_EXACT. Partly repaired by the public AE.3 adapter round: \
`LocalReductiveClosureGroup i` is now an actual \
`VasiuICM.AffineGroupHopf.{u, u} R`, and `localGroupCoordEquiv` is an actual \
`R`-algebra equivalence with `LocalCoordinateAlgebra i`, so the former bare \
type plus the unrelated `localGroupCoordinateRing` and its type equality are \
gone. Prompt-4 deconflation removes `IsDomain R`, `Frac(R)`, the generic Hopf \
ideal, contraction, and field-level radicality from this package; that genuine \
mathematics now lives only in the standalone \
`VasiuICM.IntegralFractionFieldClosure` namespace for Vasiu §4.3.7(3). \
The source package instead records `IsReduced R`. The remaining governing defect is \
the `AUT^{ss}` layer: `AUTss` is still a bare \
type with a caller-chosen `Group` structure and a caller-chosen action on the \
projector Lie submodule. Base correction (2026-08-10): the earlier audit \
conclusion that the component and overlap base is `R` described this formal \
package, not Vasiu §4.3.6(3), which puts the local reductive closures `H'_i` \
over `R/I_i` and compares their base changes over `R_12 = R/(I_1+I_2)`. So \
`quotientIdeal`, `LocalCoordinateAlgebra`, `LocalReductiveClosureGroup`, the \
overlap and triple-overlap algebras and the global `nilradical` are \
STRUCTURALLY_REAL_BUT_WRONG_BASE rather than TYPE_EXACT: real objects over the \
wrong base. The Set-to-ClosedSubgroup migration of the overlap groups is not \
retracted. See AE3_COMPONENT_OVERLAP_BASE_SOURCE_CORRECTION.md and \
GLOBAL_SOURCE_TYPE_CENSUS.md §10, §10.1."]
  VasiuICM.VasiuAE3ActualSourceData

attribute [moonenv_source_type_status TYPE_FAITHFUL_BLUEPRINT
  "Prompt-5 source-facing carrier. `Ambient0` is an actual finite-type affine \
group over `R₀[1/π]`, and `H0Prime` is an actual closed subgroup. The ambient \
over `R[1/π]`, `HPrime`, the localized modules, and the projector interfaces are \
definitions obtained by affine-group, closed-subgroup, tensor, and linear-map \
base change; none is caller-selected. This remains a faithful blueprint rather \
than TYPE_EXACT because the project has no coordinate-Hopf constructor for \
`GL(M)`, so `Ambient0` is source data, and no scheme-theoretic reductivity \
predicate is formalized. See GLOBAL_SOURCE_TYPE_CENSUS.md §10.6 and \
AE3_PI_LOCALIZED_GROUP_IMPLEMENTATION_REPORT.md."]
  VasiuICM.PiLocalizedAE3Group.SourceData

attribute [moonenv_source_type_status TYPE_FAITHFUL_BLUEPRINT
  "Finite-free represented variant of the Prompt-5 carrier. `Index`, `basis0`, \
and the determinant-localized coordinate Hopf algebra construct the ambient \
`GL_Index/R₀[1/π]`; `H0Prime` is an actual closed subgroup, and every \
`R[1/π]` object is obtained by base change. This remains a faithful blueprint \
rather than a completed source theorem because reductivity of `H0Prime` and its \
projector/Lie compatibility are not proved by this carrier. See \
GLOBAL_SOURCE_TYPE_CENSUS.md §10.6 and \
AE3_PI_LOCALIZED_GROUP_IMPLEMENTATION_REPORT.md."]
  VasiuICM.PiLocalizedAE3Group.FreeSourceData

attribute [moonenv_source_type_status TYPE_FAITHFUL_BLUEPRINT
  "The π-localized generic subgroup is no longer caller-selected: its Hopf \
ideal is transported from the constructed `HPrime`, and the schematic-closure \
ideal is its actual contraction. The sole field is an actual bialgebra \
equivalence comparing the constructed localized `GL` ambient with the retained \
legacy `VasiuAE3ActualSourceData.AmbientGroup`; because that comparison remains \
supplied, the adapter is a faithful blueprint. Coideal descent, flatness, and \
reductivity remain explicit downstream obligations. See \
GLOBAL_SOURCE_TYPE_CENSUS.md §10.6 and \
AE3_CONSTRUCTED_PI_CLOSURE_IMPLEMENTATION_REPORT.md."]
  VasiuICM.AE3ConstructedPiClosureData

attribute [moonenv_source_type_status TYPE_FAITHFUL_BLUEPRINT
  "Prompt-6 source-facing component closure carrier. The load-bearing \
`ComponentIdealFamily` supplies the actual chart ideals, their concrete \
codimension-zero condition, and `⨅ I_i = ⊥`. `LocalAmbient i` and `HLocal i` \
are actual represented affine-group objects over the quotient `R/I_i`; their \
coordinate algebra is therefore automatically based over `R/I_i`. The generic \
component is constructed from `H'` by base change to `(R/I_i)[1/π]`. This is a \
faithful blueprint rather than TYPE_EXACT because the integral local closure, \
the ambient comparison after localization, and equality of the transported \
Hopf ideals are supplied Target-O inputs rather than constructed from a \
formalized `GL(M)` and Zariski closure. See GLOBAL_SOURCE_TYPE_CENSUS.md §10.7 \
and AE3_COMPONENT_GROUPS_IMPLEMENTATION_REPORT.md."]
  VasiuICM.ComponentAE3Groups.ComponentClosureData

attribute [moonenv_source_type_status TYPE_FAITHFUL_BLUEPRINT
  "Prompt-7 overlap carrier. The ring is literally `R/(I_i+I_j)`, the two \
component groups are constructed closed-subgroup base changes, and reduction is \
base change to the quotient by the actual nilradical. Nilpotence is derived from \
noetherianity. The common-ambient comparison and the SGA 3 thickening recovery \
remain named Target-O inputs indexed by the actual represented objects."]
  VasiuICM.OverlapAE3Groups.CommonAmbientData

attribute [moonenv_source_type_status TYPE_FAITHFUL_BLUEPRINT
  "Named SGA 3 nilpotent-thickening theorem indexed by the actual overlap \
nilradical, reduction map, and represented groups. It carries no caller-chosen \
nilradical, exponent, or nilpotence proof; reduced equality is a separate input."]
  VasiuICM.OverlapAE3Groups.NilpotentThickeningRecoveryTheorem

attribute [moonenv_source_type_status TYPE_FAITHFUL_BLUEPRINT
  "Prompt-8 corrected global amalgamation. The Prompt-7 equality is load-bearing; \
local groups are tied to the Prompt-6 component closures; effectivity and \
smooth/reductive descent remain named standard-theorem interfaces. H'_R is a \
definition from the effectivized group and no fraction-field closure occurs."]
  VasiuICM.CorrectedAE3Global.GlobalAmalgamationData

attribute [moonenv_source_type_status TYPE_FAITHFUL_BLUEPRINT
  "Explicit faithfully-flat/strict-henselian Target-O boundary. It carries an \
actual closure of H₀' over R₀, identifies its localized ideal with H₀', identifies \
its pullback to R with the constructed H'_R, and isolates only reductivity descent \
as external mathematics."]
  VasiuICM.CorrectedAE3Global.StrictHenselianDescentBoundary

/-! ## Derived-centre cluster -/

attribute [moonenv_source_type_status TYPE_FAITHFUL_BLUEPRINT
  "Repaired by the derived-centre architecture inversion (2026-08-15). The \
former bare `GroupScheme : Type uG`, `Morphism`, `product`, `quotient`, \
`Isomorphism`, `FiniteFlatCentralSubgroup`, `FiniteClosedImmersion`, \
`SameGenericImage` and `IsCentralQuotient` fields are gone. The base is now \
`DerivedCentreBase`: an actual `CommRing` + `IsDomain` + \
`Module.FaithfullyFlat` over the actual `VasiuICM.IntLocalizedAt p` \
(TYPE_EXACT). The groups are actual `VasiuICM.AffineGroupHopf` objects, the \
closures actual `AffineGroupHopf.ClosedSubgroup`s, the product the constructed \
`AffineGroupHopf.directProduct`, the kernel the constructed \
`AffineGroupHopf.Hom.kernel`; centrality is the actual functor-of-points \
condition `ClosedSubgroup.IsCentral`, finiteness and flatness are Mathlib\'s \
`Module.Finite`/`Module.Flat` for the actual coordinate algebra, closed \
immersion / schematic dominance / isomorphism are actual surjectivity / \
injectivity / bijectivity of the actual coordinate map, and the isomorphism \
step of the source proof is proved rather than assumed (with the inverse \
morphism and the induced isomorphism on `A`-points constructed). What remains \
external, and governs this status, is the vocabulary the pinned Mathlib cannot \
express: `IsProper`, `IsFibrewiseClosedImmersion` and `IsCharacterKernel` — \
each now a predicate on the actual represented group, the actual morphism or \
the actual closed subgroup plus the actual character map.  Reductivity and \
fppf surjectivity are no longer boundary fields: they are the actual \
definitions `AffineGroupHopf.IsReductive` and \
`AffineGroupHopf.Hom.IsFppfSurjective`. Not claimed: identification of the ambient \
group with `GL(M)`, existence of the quotient group scheme, and Vasiu \
3.1.2.1 c) / 3.1.2.2 3) themselves. See \
DERIVED_CENTRE_ARCHITECTURE_INVERSION_REPORT.md and \
GLOBAL_SOURCE_TYPE_CENSUS.md §11."]
  VasiuICM.DerivedCentreGeometry

/-! ## Corrected source-facing carriers (Hodge cover, preabelian transfer) -/

attribute [moonenv_source_type_status TYPE_FAITHFUL_BLUEPRINT
  "Corrected source-facing carrier of Vasiu §6.5.1.1 (good Hodge cover). The \
groups `G`, `G₁`, `G^s` and every abelian-type realization are actual \
`VasiuICM.AffineGroupHopf` objects; `G₁ → G` and the derived isogenies are \
actual `AffineGroupHopf.Hom`s; the centre and the derived groups are actual \
`AffineGroupHopf.ClosedSubgroup`s; the isogeny notion is the shared \
`AffineGroupHopf.Hom.IsCentralIsogeny` (actual finite flat central kernel \
plus actual fppf surjectivity); `F` is an actual \
`TotallyRealUnramifiedField`; the reflex fields and their compositum are actual \
`ReflexNumberField`s; the good-lattice datum is the actual \
`GoodLatticeSourceContext` on the actual group `G₁(ℚ)` of rational points; the \
integral model at `p` is an actual represented `ℤ_(p)`-group with an actual \
isomorphism from its actual base change to `ℚ`; the hyperspecial levels are \
actual subgroups of actual point groups and level compatibility is an actual \
containment. Remaining external boundaries: the single Shimura-datum boundary \
(`ShimuraDatumBoundary`), the two §§5.8.1/5.8.3 conditions \
(`GoodEmbeddingBoundary`), and the single Weil-restriction construction \
boundary (`IsWeilRestrictionOf`). See \
HODGE_COVER_ARCHITECTURE_INVERSION_REPORT.md."]
  VasiuICM.CorrectedGoodHodgeCoverSourceData

attribute [moonenv_source_type_status TYPE_FAITHFUL_BLUEPRINT
  "The single Weil-restriction construction boundary of Vasiu §6.5.1 \
(`G = Res_{F/ℚ} G^s`). It is indexed by an actual finite algebra extension, an \
actual represented group over the extension and an actual represented group \
over the base, and its content is the actual adjunction on actual point \
groups; it is not a caller-chosen type-valued function. Pinned Mathlib has no \
Weil restriction of affine group schemes, so the datum itself stays external."]
  VasiuICM.IsWeilRestrictionOf

attribute [moonenv_source_type_status TYPE_FAITHFUL_BLUEPRINT
  "Integral models at `p` and hyperspecial levels on actual carriers: an \
actual represented `ℤ_(p)`-group, an actual isomorphism from its actual base \
change to `ℚ`, and the actual subgroup of integral points inside the actual \
group of rational points. Reductivity of the integral model is the actual \
definition `AffineGroupHopf.IsReductive`, no longer an external field."]
  VasiuICM.IntegralModelAtP

attribute [moonenv_source_type_status TYPE_FAITHFUL_BLUEPRINT
  "The one quarantined Shimura-theoretic boundary: Shimura data `X`, Deligne's \
axioms, Hodge/abelian type and the values `E(G,X)`, `E(toric)`. Even here the \
group side of every predicate is an actual represented `ℚ`-group and the \
reflex-field side is the actual `VasiuICM.ReflexNumberField`; what remains \
external is exactly the datum `X` itself, which this repository does not \
formalize."]
  VasiuICM.ShimuraDatumBoundary

attribute [moonenv_source_type_status TYPE_FAITHFUL_BLUEPRINT
  "Corrected source-facing carrier of GST §8.2.4 (preabelian transfer). No \
field is a bare `Prop` with a witness. The reflex fields are actual \
`VasiuICM.ReflexNumberField`s and the two identifications of the source are an \
actual equality `E(G₁,X₁) = E(G,X)` and an actual inclusion \
`E(G,X) ≤ E(G₂,X₂)` of actual subfields of one `AlgebraicClosure ℚ`; `v`, `v₂` \
are actual prime ideals of the actual rings of integers and `v₂ ∣ v` is the \
actual contraction of actual ideals; `O_(v)`, `O_(v₂)` are actual \
`Localization.AtPrime`s with the actual induced local homomorphism; `M`, `M₁` \
are actual `AlgebraicGeometry.Scheme`s over the actual `Spec O_(v)`, \
`M_{O_(v₂)}` is the actual pullback, smoothness is Mathlib's actual \
`AlgebraicGeometry.Smooth` and `open closed subscheme` is Mathlib's actual \
`IsOpenImmersion` + `IsClosedImmersion`; the finite-level tower has actual \
`AlgebraicGeometry.Etale` transitions; the groups `G`, `G₁`, `G₂` and the \
isogeny `G₂^der → G^der` are actual `AffineGroupHopf` objects, actual \
`ClosedSubgroup`s and an actual `AffineGroupHopf.Hom` with the shared \
`AffineGroupHopf.Hom.IsCentralIsogeny`; the hyperspecial levels are actual \
subgroups of actual point groups and `H_{2p} ↦ H_p` is an actual containment. \
Remaining external: the three predicates of `ModelGeometryBoundary` \
(pro-étaleness, scheme normalization, the integral-canonical-model property), \
each indexed by actual objects and constrained by two honest implications, the \
inherited Shimura/embedding boundaries, and the single \
named transfer theorem `Va3Lemma623TransferTheorem`. The anti-vacuity model \
interprets the three external predicates restrictively (étale + surjective, \
`IsIso`, and equality with the affine base model) and those interpretations \
are proved non-trivial. See \
PREABELIAN_TRANSFER_ARCHITECTURE_INVERSION_REPORT.md."]
  VasiuICM.CorrectedPreabelianTransferData


end Moonenv.Registry
