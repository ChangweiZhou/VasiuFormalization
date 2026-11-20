import RequestProject.Conditional.FullPrimeToPSourceConclusion
import RequestProject.Conditional.Va3ComponentNormalization
import RequestProject.Vasiu.ActualHodgeSiegelCarrier
import RequestProject.Audit.Attributes

/-!
# Target-M dependency spine (legacy, superseded)

**Superseded.** The public Target-M specification is now
`RequestProject/Vasiu/TargetMSourceFaithful.lean`; this file is kept as the
historical R0 spine and is not the M1 endpoint (its `TargetMConclusion`
places the extension property at a finite level, see below).

This was the authoritative R0 endpoint.  It deliberately imports the corrected
Hodge-cover and preabelian carriers only; older semantic interfaces are not in
the dependency cone.  The Va3 transfer theorem is derived from
`Va3Lemma623SourceData`, whose fields are the source-shaped component,
descent, quotient, and continuation inputs indexed by the actual objects in
`CorrectedPreabelianTransferData`; no transfer conclusion is a spine input.

R0 status:

* preferred carriers: corrected Hodge cover, corrected preabelian transfer,
  actual integral-model geometry and actual finite-level towers;
* endpoint edge: `targetMSpine` below;
* residual boundaries: the Shimura vocabulary, good-embedding conditions,
  model geometry, and the cited source clauses retained in the Va3 source
  data.
-/

namespace VasiuICM

universe v

open CategoryTheory AlgebraicGeometry

/-! ## The endpoint and its residual boundary -/

structure TargetMResidualBoundary where
  shimuraDatum : ShimuraDatumBoundary.{v}
  embeddingBoundary : GoodEmbeddingBoundary.{v}

namespace TargetMResidualBoundary

noncomputable def ofActual (D : ActualShimuraDatum.{v})
    (E : GoodEmbeddingBoundary.{v}) : TargetMResidualBoundary.{v} where
  shimuraDatum := D.toBoundary
  embeddingBoundary := E

end TargetMResidualBoundary

structure TargetMSpineInput (p : ℕ) (hp : p.Prime)
    (R : TargetMResidualBoundary.{v})
    (B : ModelGeometryBoundary.{v} R.shimuraDatum) where
  data : CorrectedPreabelianTransferData p hp R.shimuraDatum
    R.embeddingBoundary B
  sourceData :
    Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData data

/-! The R1-facing input is indexed only by the actual Shimura datum.  Its
boundary and model geometry are therefore determined by that datum rather than
chosen independently by the caller.  The cover equality also prevents a caller
from validating one cover while sending an unrelated cover down the Target-M
spine. -/
structure ActualTargetMSpineInput (p : ℕ) (hp : p.Prime)
    (D : ActualShimuraDatum.{v}) (E : GoodEmbeddingBoundary.{v})
    (B : ModelGeometryBoundary.{v} D.toBoundary) where
  hodgeCover : ActualCorrectedHodgeCover p hp D.toBoundary D E
  data : CorrectedPreabelianTransferData p hp D.toBoundary E B
  hodgeCover_eq : data.hodgeCover = hodgeCover.source
  sourceData :
    Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData data

namespace ActualTargetMSpineInput

noncomputable def ofCorrected {p : ℕ} {hp : p.Prime}
    {S : ShimuraDatumBoundary.{v}} {E : GoodEmbeddingBoundary.{v}}
    {B : ModelGeometryBoundary.{v} S}
    (data : CorrectedPreabelianTransferData p hp S E B)
    (sourceData :
      Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData data) :
    ActualTargetMSpineInput p hp
      (ActualShimuraDatum.ofCorrected data.hodgeCover) E B where
  hodgeCover := ActualCorrectedHodgeCover.ofCorrected data.hodgeCover
  data := data
  hodgeCover_eq := rfl
  sourceData := sourceData

@[simp] theorem ofCorrected_data {p : ℕ} {hp : p.Prime}
    {S : ShimuraDatumBoundary.{v}} {E : GoodEmbeddingBoundary.{v}}
    {B : ModelGeometryBoundary.{v} S}
    (data : CorrectedPreabelianTransferData p hp S E B)
    (sourceData :
      Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData data) :
    (ofCorrected data sourceData).data = data := rfl

def residualBoundary {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}} {E : GoodEmbeddingBoundary.{v}}
    {B : ModelGeometryBoundary.{v} D.toBoundary}
    (_ : ActualTargetMSpineInput p hp D E B) : TargetMResidualBoundary.{v} where
  shimuraDatum := D.toBoundary
  embeddingBoundary := E

@[simp] theorem residualBoundary_shimuraDatum {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}} {E : GoodEmbeddingBoundary.{v}}
    {B : ModelGeometryBoundary.{v} D.toBoundary}
    (I : ActualTargetMSpineInput p hp D E B) :
    I.residualBoundary.shimuraDatum = D.toBoundary := rfl

@[simp] theorem residualBoundary_embeddingBoundary {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}} {E : GoodEmbeddingBoundary.{v}}
    {B : ModelGeometryBoundary.{v} D.toBoundary}
    (I : ActualTargetMSpineInput p hp D E B) :
    I.residualBoundary.embeddingBoundary = E := rfl

noncomputable def toSpineInput {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}} {E : GoodEmbeddingBoundary.{v}}
    {B : ModelGeometryBoundary.{v} D.toBoundary}
    (I : ActualTargetMSpineInput p hp D E B) :
    TargetMSpineInput p hp I.residualBoundary B :=
  ⟨I.data, I.sourceData⟩

theorem data_hodge_group_eq {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}} {E : GoodEmbeddingBoundary.{v}}
    {B : ModelGeometryBoundary.{v} D.toBoundary}
    (I : ActualTargetMSpineInput p hp D E B) :
    I.data.hodgeCover.adjointGroup = D.group := by
  rw [I.hodgeCover_eq]
  exact I.hodgeCover.group_consistent

end ActualTargetMSpineInput

noncomputable def TargetMSpineInput.ofActual (p : ℕ) (hp : p.Prime)
    (D : ActualShimuraDatum.{v}) (E : GoodEmbeddingBoundary.{v})
    (B : ModelGeometryBoundary.{v} D.toBoundary)
    (data : CorrectedPreabelianTransferData p hp D.toBoundary E B)
    (sourceData :
      Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData data) :
    TargetMSpineInput p hp (TargetMResidualBoundary.ofActual D E) B :=
  ⟨data, sourceData⟩

/-! ## Honest M1 anti-vacuity data -/

/-- An actual nonzero root subgroup of a represented rational group, together
with the split-torus weight relation.  This asks only for one genuine root; it
does not reuse the insufficient weighted-root-generation predicate as a
surrogate for reductivity. -/
structure NonemptyRootSubgroupWitness
    (G : AffineGroupHopf.{0, v} ℚ) where
  rank : ℕ
  torusEmb : AffineGroupHopf.Hom (splitTorus ℚ rank) G
  root : Fin rank → ℤ
  root_ne_zero : root ≠ 0
  rootEmb :
    AffineGroupHopf.Hom (AdditiveGroupCoordinate.affineGroup ℚ) G
  rootEmb_surjective :
    Function.Surjective (rootEmb : G.Coord → Polynomial ℚ)
  root_weight :
    AffineGroupHopf.torusConjugationMap torusEmb rootEmb =
      AffineGroupHopf.rootWeightMap root rootEmb

/-- A finite-level tower is nonconstant when it has an actual transition that
is not an isomorphism.  In particular, `FiniteLevelTower.const` cannot satisfy
this condition. -/
def FiniteLevelTower.IsNonconstant
    {O : Type} [CommRing O] {M : IntegralModelScheme O}
    (F : FiniteLevelTower O M) : Prop :=
  ∃ (i j : F.Level) (hij : i ≤ j), ¬ IsIso (F.transition hij)

namespace Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData

/-- The source-shaped Va3 construction has nontrivial transfer output when
its constructed normalization-to-compact-quotient projection is not an
isomorphism. -/
def HasNontrivialTransfer
    {p : ℕ} {hp : p.Prime}
    {S : ShimuraDatumBoundary.{v}} {E : GoodEmbeddingBoundary.{v}}
    {B : ModelGeometryBoundary.{v} S}
    {D : CorrectedPreabelianTransferData p hp S E B}
    (X : Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData D) : Prop :=
  ¬ IsIso
    (X.Q.targetNormalizationCompactQuotientProjection
      X.I X.A X.K X.H X.R X.P X.J X.V X.F)

end Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData

/-- The strengthened input required for an honest M1 claim.  Every clause is
indexed by the actual objects sent down the Target-M spine.  It rules out the
zero-dimensional datum, a trivial symplectic action, an empty root system,
unverified levels, a constant tower, and identity-only transfer output. -/
structure HonestM1Witness (p : ℕ) (hp : p.Prime)
    (D : ActualShimuraDatum.{v}) (E : GoodEmbeddingBoundary.{v})
    (B : ModelGeometryBoundary.{v} D.toBoundary) where
  input : ActualTargetMSpineInput p hp D E B
  positiveDimension :
    0 < Module.finrank ℚ
      input.data.hodgeCover.goodLatticeContext.embedding.space.W
  nonemptyRootSystem :
    NonemptyRootSubgroupWitness
      input.data.hodgeCover.coverGroup
  symplecticRepresentation_nontrivial :
    ∃ g : input.data.hodgeCover.coverGroup.Points ℚ,
      input.data.hodgeCover.goodLatticeContext.embedding.f g ≠ 1
  coverPAdicLevel_isCompactOpen :
    input.data.hodgeCover.coverPAdicLevel.IsCompactOpen
  adjointPAdicLevel_isCompactOpen :
    input.data.hodgeCover.adjointPAdicLevel.IsCompactOpen
  targetPAdicLevel_isCompactOpen :
    input.data.targetPAdicLevel.IsCompactOpen
  coverAwayFromPLevel_isCompactOpen :
    input.data.hodgeCover.coverAwayFromPLevel.IsCompactOpen
  adjointAwayFromPLevel_isCompactOpen :
    input.data.hodgeCover.adjointAwayFromPLevel.IsCompactOpen
  targetAwayFromPLevel_isCompactOpen :
    input.data.targetAwayFromPLevel.IsCompactOpen
  coverFiniteAdelicLevel_isCompactOpen :
    input.data.hodgeCover.coverFiniteAdelicLevel.IsCompactOpen
  adjointFiniteAdelicLevel_isCompactOpen :
    input.data.hodgeCover.adjointFiniteAdelicLevel.IsCompactOpen
  targetFiniteAdelicLevel_isCompactOpen :
    input.data.targetFiniteAdelicLevel.IsCompactOpen
  tower_nonconstant : input.data.baseTower.IsNonconstant
  transfer_nontrivial : input.sourceData.HasNontrivialTransfer

/-- **The finite-adelic-level Target-M conclusion.**

This is a *finite-level* statement: `B.IsIntegralCanonicalModel` is applied at
`I.data.targetFiniteAdelicLevel`, and the final clause is Mathlib
`Smooth M₂.structureMorphism`, which is the correct notion for a finite-type
quotient.  It is **not** valid finite-level geometry: `IsIntegralCanonicalModel`
includes the extension property, which the source places on the all-level object
only ([Va3, 3.2.3 1), 6)]; a finite quotient gets it only over extensible pairs,
[Va3, 3.2.3.2 a)]).  The extension property fails at every finite level of a
non-compact modular curve (`StandardModularLevelThreeNoExtensionProperty`), so this
conclusion is false for the real modular target (audit item 1 of
`docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md`).  The corrected statement is
`TargetMConclusionSourceFaithful` (`RequestProject.Vasiu.TargetMSourceFaithful`);
no theorem in the repository derives it from this legacy conclusion (the two are
stated over different input structures).

The full-object statement — full generic object, equivariant generic
identification, prime-to-`p` action, compact-open quotient system and a good
base level with its smooth tower — is
`VasiuICM.ICMGeometry.FullPrimeToPSourceConclusion`, which deliberately does
*not* assert Mathlib `Smooth` of the infinite-level structure morphism.  Neither
statement implies the other as they stand. -/
abbrev TargetMConclusion {p : ℕ} {hp : p.Prime}
    {R : TargetMResidualBoundary.{v}}
    {B : ModelGeometryBoundary.{v} R.shimuraDatum}
    (I : TargetMSpineInput p hp R B) : Prop :=
  (R.shimuraDatum.reflexField I.data.hodgeCover.coverDatum).field ≤
      (R.shimuraDatum.reflexField I.data.targetDatum).field ∧
    ∃ (M₂ : IntegralModelScheme I.data.targetPrime.localRing) (U : Scheme.{0})
      (i : U ⟶ I.data.baseModelOverTargetPrime.carrier)
      (n : M₂.carrier ⟶ U)
      (g : GenericToModelMap I.data.targetGenericShimuraVariety.carrier
        I.data.baseModelOverTargetPrime.carrier),
      IsOpenImmersion i ∧ IsClosedImmersion i ∧
        ProEtale.IsVasiuProEtaleCover n ∧
        SchemeNormalization.IsNormalizationOfIn g.hom (n ≫ i) ∧
        B.IsIntegralCanonicalModel I.data.targetGroup
          I.data.targetFiniteAdelicLevel I.data.targetDatum
          (R.shimuraDatum.reflexField I.data.targetDatum) I.data.targetPrime M₂ ∧
        Smooth M₂.structureMorphism

/-! ## R0/R7 master edge -/

theorem targetMSpine (I : TargetMSpineInput p hp R B) :
    TargetMConclusion I := by
  exact gst_8_2_4_preabelian_transfer I.data I.sourceData.toTransferTheorem

theorem targetMSpine_five_le (I : TargetMSpineInput p hp R B) : 5 ≤ p :=
  I.data.five_le_p

theorem conditionalActualTargetMSpine
    (I : ActualTargetMSpineInput p hp D E B) :
    TargetMConclusion I.toSpineInput :=
  targetMSpine I.toSpineInput

theorem conditionalActualTargetMSpine_five_le
    (I : ActualTargetMSpineInput p hp D E B) : 5 ≤ p :=
  targetMSpine_five_le I.toSpineInput

/-- The public actual Target-M edge is gated by the full M1 anti-vacuity
certificate. -/
theorem actualTargetMSpine
    (W : HonestM1Witness p hp D E B) :
    TargetMConclusion W.input.toSpineInput :=
  conditionalActualTargetMSpine W.input

theorem actualTargetMSpine_five_le
    (W : HonestM1Witness p hp D E B) : 5 ≤ p :=
  conditionalActualTargetMSpine_five_le W.input

end VasiuICM
