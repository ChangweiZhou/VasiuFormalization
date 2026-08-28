import RequestProject.Vasiu.TargetMAE3Attachment
import RequestProject.Conditional.AE3QuotientIndexedGlobalAmalgamation
import RequestProject.Concrete.AffineGroupMorphismProperties
import RequestProject.Concrete.GeneralLinearBaseChange
import RequestProject.Open.FlatSchematicClosureTarget

/-!
# Quotient-indexed represented AE.3 bridge to the Target-M spine

`RequestProject/Vasiu/TargetMAE3RepresentedBridge.lean` attaches the *legacy*
one-base represented pilot `AE3RepresentedAmalgamPilot`, whose descent input
`EqualizerHopfDescent` is supplied by the caller.

The source-correct AE.3 line of the project is the quotient-indexed reduced
two-chart diagram: its charts stay over their actual component bases `R/I_i`,
its overlap over `R/(I_i+I_j)`, and its descended affine group over `R` is
*constructed* from the coordinate equalizer, with flatness as the only
algebraic input.  Before this module that chain had no edge into
`RequestProject/Vasiu/TargetMSpine.lean` at all.

This module supplies that edge.  It does not construct the source-specific
comparison with the Hodge-carried integral model; that comparison remains the
declared R2A boundary.
-/

namespace VasiuICM

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups OverlapAE3Groups

/-- The quotient-indexed reduced AE.3 situation, pinned to the Target-M
integral base `ℤ_(p)` by an actual ring equivalence.

Every field is actual mathematical data of the source-ordered chain: a discrete
valuation ring with a uniformizer, the source group data, the component ideal
family, the actual Hopf closures, the reduced two-chart diagram (which carries
the reduced big-cell evidence and the nilpotent-thickening theorem), and the
descent effectivity package (which reduces to flatness of the coordinate
equalizer). -/
structure IntegralQuotientIndexedAE3Data (p : ℕ) (hp : p.Prime) where
  /-- The discrete valuation ring of the AE.3 situation. -/
  O : Type
  [commRingO : CommRing O]
  [isDomainO : IsDomain O]
  [dvrO : IsDiscreteValuationRing O]
  /-- The uniformizer. -/
  π : O
  /-- Irreducibility of the uniformizer. -/
  hπ : Irreducible π
  /-- The intermediate base. -/
  R₀ : Type
  [commRingR₀ : CommRing R₀]
  [algebraOR₀ : Algebra O R₀]
  /-- The global base of the two-chart diagram. -/
  R : Type
  [commRingR : CommRing R]
  [algebraOR : Algebra O R]
  [algebraR₀R : Algebra R₀ R]
  [towerOR₀R : IsScalarTower O R₀ R]
  [reducedR : IsReduced R]
  [noetherianR : IsNoetherianRing R]
  [faithfullyFlatOR : Module.FaithfullyFlat O R]
  /-- The source module. -/
  M₀ : Type
  [addCommGroupM₀ : AddCommGroup M₀]
  [moduleR₀M₀ : Module R₀ M₀]
  /-- The actual free source data of the `π`-localized AE.3 group. -/
  G : PiLocalizedAE3Group.FreeSourceData O π R₀ M₀
  /-- The chart index type. -/
  Chart : Type
  /-- The actual component ideal family cutting out the charts. -/
  I : ComponentIdealFamily R Chart
  /-- Each chart has an actual Hopf closure. -/
  h : ∀ i, AE3RepresentedComponentPiClosure.HasHopfClosure O π hπ R₀ R M₀ G Chart I i
  /-- The source-ordered reduced two-chart diagram. -/
  D : AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram
    O π hπ R₀ R M₀ G Chart I h
  /-- The quotient-indexed affine-group descent effectivity. -/
  E : AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.QuotientIndexedAffineGroupDescentEffectivity
    O π hπ R₀ R M₀ G Chart I h D
  /-- A genuine ring identification with the Target-M integral base.  Equality
  of carrier types would not transport the dependent `CommRing` structure. -/
  baseRingEquiv : R ≃+* IntLocalizedAt p hp

namespace IntegralQuotientIndexedAE3Data

attribute [instance] commRingO isDomainO dvrO commRingR₀ algebraOR₀ commRingR
  algebraOR algebraR₀R towerOR₀R reducedR noetherianR faithfullyFlatOR
  addCommGroupM₀ moduleR₀M₀

variable {p : ℕ} {hp : p.Prime}

/-- The AE.3 descended affine group over the diagram's own global base `R`. -/
noncomputable def descendedAffineGroupOverBase
    (X : IntegralQuotientIndexedAE3Data p hp) : AffineGroupHopf.{0, 0} X.R :=
  AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.QuotientIndexedAffineGroupDescentEffectivity.DescendedAffineGroup
    X.O X.π X.hπ X.R₀ X.R X.M₀ X.G X.Chart X.I X.h X.D X.E

/-- The Target-M integral base viewed as an `R`-algebra through the ring
identification. -/
noncomputable def integralBaseAlgebra (X : IntegralQuotientIndexedAE3Data p hp) :
    Algebra X.R (IntLocalizedAt p hp) :=
  X.baseRingEquiv.toRingHom.toAlgebra

/-- The AE.3 descended affine group transported to `ℤ_(p)`. -/
noncomputable def descendedGroup (X : IntegralQuotientIndexedAE3Data p hp) :
    AffineGroupHopf.{0, 0} (IntLocalizedAt p hp) := by
  letI := X.integralBaseAlgebra
  exact X.descendedAffineGroupOverBase.baseChange (IntLocalizedAt p hp)

/-- The coordinate algebra of the AE.3 descended group over `R` is the actual
reduced coordinate equalizer of the two-chart diagram. -/
theorem descendedAffineGroupOverBase_coord
    (X : IntegralQuotientIndexedAE3Data p hp) :
    X.descendedAffineGroupOverBase.Coord = X.D.coordinateEqualizer
      X.O X.π X.hπ X.R₀ X.R X.M₀ X.G X.Chart X.I X.h :=
  AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.QuotientIndexedAffineGroupDescentEffectivity.descendedAffineGroup_coord
    X.O X.π X.hπ X.R₀ X.R X.M₀ X.G X.Chart X.I X.h X.D X.E

/-- Flatness of the quotient-indexed descended group over its diagram base is
exactly the flatness proved by the descent-effectivity package for the
coordinate equalizer. -/
theorem descendedAffineGroupOverBase_isFlat
    (X : IntegralQuotientIndexedAE3Data p hp) :
    X.descendedAffineGroupOverBase.IsFlat := by
  change Module.Flat X.R
    (X.D.coordinateEqualizer X.O X.π X.hπ X.R₀ X.R X.M₀ X.G X.Chart X.I X.h)
  exact X.E.flat

/-- The actual AE.3 integral model over `ℤ_(p)` is flat.  This is base-change
stability applied to the flat descended equalizer, rather than a new source
assumption. -/
theorem descendedGroup_isFlat
    (X : IntegralQuotientIndexedAE3Data p hp) :
    X.descendedGroup.IsFlat := by
  letI := X.integralBaseAlgebra
  exact X.descendedAffineGroupOverBase_isFlat.baseChange (IntLocalizedAt p hp)

/-- **What the AE.3 chain actually proves about the group this bridge
attaches.**

Given the quotient-indexed cover-descent package, the descended affine group
over `R` — the very group transported to `ℤ_(p)` by `descendedGroup` — is
smooth and reductive.  This is `H_RPrime_smooth_reductive` of the
quotient-indexed global amalgamation, restated on the bridge carrier so the
AE.3 endpoint and the Target-M attachment provably speak about the same
object. -/
theorem descendedAffineGroupOverBase_smooth_reductive
    (X : IntegralQuotientIndexedAE3Data p hp)
    (S : CorrectedAE3Global.QuotientIndexedReduced.QuotientIndexedCoverDescentTheorems
      X.O X.π X.hπ X.R₀ X.R X.M₀ X.G X.Chart X.I X.h X.D X.E) :
    X.descendedAffineGroupOverBase.IsSmooth ∧
      S.GlobalIsReductiveAffineGroup X.descendedAffineGroupOverBase :=
  CorrectedAE3Global.QuotientIndexedReduced.H_RPrime_smooth_reductive
    X.O X.π X.hπ X.R₀ X.R X.M₀ X.G X.Chart X.I X.h X.D X.E S

/-- The integral general-linear ambient in which the reduced AE.3 equalizer is
the schematic closure, transported along the chosen identification
`R ≃ ℤ_(p)`. -/
noncomputable def integralAmbientGroup
    (X : IntegralQuotientIndexedAE3Data p hp) :
    AffineGroupHopf.{0, 0} (IntLocalizedAt p hp) := by
  letI := X.integralBaseAlgebra
  exact
    (AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.globalIntegralAmbient
      X.O X.π X.R₀ X.R X.M₀ X.G).baseChange
        (IntLocalizedAt p hp)

/-- The Hodge lattice `GL` and the transported AE.3 ambient `GL` are
canonically isomorphic after choosing the source's identification of their
finite coordinate indices.  This constructs the common ambient map that was
previously left bundled into the R2A comparison input. -/
noncomputable def hodgeLatticeAmbientToIntegralAmbient
    (X : IntegralQuotientIndexedAE3Data p hp)
    (C : CorrectedGoodHodgeCoverSourceData.{0} p hp S L)
    (indexEquiv : X.G.Index ≃
      Fin (Module.finrank (IntLocalizedAt p hp)
        C.goodLatticeContext.lattice)) :
    AffineGroupHopf.Hom
      (ActualHodgeSiegelCarrier.latticeIntegralLinearAmbient C)
      X.integralAmbientGroup := by
  letI := X.integralBaseAlgebra
  letI : HopfAlgebra X.R
      (GeneralLinearCoordinate.Coordinate X.G.Index X.R) :=
    GeneralLinearCoordinate.hopfAlgebra X.G.Index X.R
  letI : HopfAlgebra (IntLocalizedAt p hp)
      (GeneralLinearCoordinate.Coordinate X.G.Index (IntLocalizedAt p hp)) :=
    GeneralLinearCoordinate.hopfAlgebra X.G.Index (IntLocalizedAt p hp)
  letI : HopfAlgebra (IntLocalizedAt p hp)
      (GeneralLinearCoordinate.Coordinate
        (Fin (Module.finrank (IntLocalizedAt p hp)
          C.goodLatticeContext.lattice)) (IntLocalizedAt p hp)) :=
    GeneralLinearCoordinate.hopfAlgebra
      (Fin (Module.finrank (IntLocalizedAt p hp)
        C.goodLatticeContext.lattice)) (IntLocalizedAt p hp)
  exact
    ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        X.G.Index X.R (IntLocalizedAt p hp)).trans
      (GeneralLinearCoordinate.coordinateReindexBialgEquiv
        (Fin (Module.finrank (IntLocalizedAt p hp)
          C.goodLatticeContext.lattice))
        (IntLocalizedAt p hp) X.G.Index indexEquiv).symm).toBialgHom

/-- The common-ambient coordinate change is an actual isomorphism of
represented affine groups. -/
theorem hodgeLatticeAmbientToIntegralAmbient_isIsomorphism
    (X : IntegralQuotientIndexedAE3Data p hp)
    (C : CorrectedGoodHodgeCoverSourceData.{0} p hp S L)
    (indexEquiv : X.G.Index ≃
      Fin (Module.finrank (IntLocalizedAt p hp)
        C.goodLatticeContext.lattice)) :
    (X.hodgeLatticeAmbientToIntegralAmbient C indexEquiv).IsIsomorphism := by
  letI := X.integralBaseAlgebra
  letI : HopfAlgebra X.R
      (GeneralLinearCoordinate.Coordinate X.G.Index X.R) :=
    GeneralLinearCoordinate.hopfAlgebra X.G.Index X.R
  letI : HopfAlgebra (IntLocalizedAt p hp)
      (GeneralLinearCoordinate.Coordinate X.G.Index (IntLocalizedAt p hp)) :=
    GeneralLinearCoordinate.hopfAlgebra X.G.Index (IntLocalizedAt p hp)
  letI : HopfAlgebra (IntLocalizedAt p hp)
      (GeneralLinearCoordinate.Coordinate
        (Fin (Module.finrank (IntLocalizedAt p hp)
          C.goodLatticeContext.lattice)) (IntLocalizedAt p hp)) :=
    GeneralLinearCoordinate.hopfAlgebra
      (Fin (Module.finrank (IntLocalizedAt p hp)
        C.goodLatticeContext.lattice)) (IntLocalizedAt p hp)
  exact
    ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        X.G.Index X.R (IntLocalizedAt p hp)).trans
      (GeneralLinearCoordinate.coordinateReindexBialgEquiv
        (Fin (Module.finrank (IntLocalizedAt p hp)
          C.goodLatticeContext.lattice))
        (IntLocalizedAt p hp) X.G.Index indexEquiv).symm).bijective

/-- The actual closed immersion of the AE.3 descended group into its integral
`GL` ambient.  Its coordinate map is the constructed reduced equalizer map,
base-changed from `R` to `ℤ_(p)`. -/
noncomputable def descendedToIntegralAmbient
    (X : IntegralQuotientIndexedAE3Data p hp) :
    AffineGroupHopf.Hom X.descendedGroup X.integralAmbientGroup := by
  letI := X.integralBaseAlgebra
  letI : Module.Flat X.R
      (X.D.coordinateEqualizer X.O X.π X.hπ X.R₀ X.R X.M₀ X.G X.Chart X.I X.h) :=
    X.E.flat
  let φ : AffineGroupHopf.Hom X.descendedAffineGroupOverBase
      (AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.globalIntegralAmbient
        X.O X.π X.R₀ X.R X.M₀ X.G) :=
    AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.ambientCoordinateBialgHom
      X.O X.π X.hπ X.R₀ X.R X.M₀ X.G X.Chart X.I X.h X.D
      (AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.ambientGlobalEffectivity
        X.O X.π X.hπ X.R₀ X.R X.M₀ X.G X.Chart X.I X.h X.D).chartCompatibility
  exact φ.baseChange (IntLocalizedAt p hp)

/-- The AE.3 map into the common integral ambient is a closed immersion. -/
theorem descendedToIntegralAmbient_isClosedImmersion
    (X : IntegralQuotientIndexedAE3Data p hp) :
    X.descendedToIntegralAmbient.IsClosedImmersion := by
  letI := X.integralBaseAlgebra
  letI : Module.Flat X.R
      (X.D.coordinateEqualizer X.O X.π X.hπ X.R₀ X.R X.M₀ X.G X.Chart X.I X.h) :=
    X.E.flat
  let φ : AffineGroupHopf.Hom X.descendedAffineGroupOverBase
      (AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.globalIntegralAmbient
        X.O X.π X.R₀ X.R X.M₀ X.G) :=
    AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.ambientCoordinateBialgHom
      X.O X.π X.hπ X.R₀ X.R X.M₀ X.G X.Chart X.I X.h X.D
      (AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.ambientGlobalEffectivity
        X.O X.π X.hπ X.R₀ X.R X.M₀ X.G X.Chart X.I X.h X.D).chartCompatibility
  have hφ : Function.Surjective φ :=
    (AE3RepresentedComponentPiClosure.QuotientIndexedTwoChartReducedDiagram.ambientGlobalEffectivity
      X.O X.π X.hπ X.R₀ X.R X.M₀ X.G X.Chart X.I X.h X.D).ambientCoordinateBialgHom_surjective
        X.O X.π X.hπ X.R₀ X.R X.M₀ X.G X.Chart X.I X.h X.D
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul s a =>
      obtain ⟨b, rfl⟩ := hφ a
      exact ⟨s ⊗ₜ[X.R] b, AffineGroupHopf.Hom.baseChange_tmul
        (IntLocalizedAt p hp) φ s b⟩
  | add a b ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' + b', map_add _ _ _⟩

/-- The Hopf ideal cutting out the descended AE.3 group inside its transported
integral ambient. -/
noncomputable def descendedAmbientKernel
    (X : IntegralQuotientIndexedAE3Data p hp) :
    HopfIdeal (IntLocalizedAt p hp) X.integralAmbientGroup.Coord :=
  HopfIdeal.kerOfSurjective X.descendedToIntegralAmbient
    X.descendedToIntegralAmbient_isClosedImmersion

/-- A common rational subgroup of the integral ambient, packaged in the exact
form required by uniqueness of flat schematic closure over `ℤ_(p)`. -/
noncomputable abbrev genericClosureData
    (X : IntegralQuotientIndexedAE3Data p hp)
    (J : HopfIdeal ℚ (X.integralAmbientGroup.genericFibre ℚ).Coord) :
    GenericFibreSubgroupData where
  R := IntLocalizedAt p hp
  K := ℚ
  ambient := X.integralAmbientGroup
  genericIdeal := J

end IntegralQuotientIndexedAE3Data

namespace TargetMAE3Attachment

variable {p : ℕ} {hp : p.Prime}
  {Dat : ActualShimuraDatum.{0}} {Emb : GoodEmbeddingBoundary.{0}}
  {B : ModelGeometryBoundary.{0} Dat.toBoundary}
  {I : ActualTargetMSpineInput p hp Dat Emb B}

/-- Compose the source's integral action on the good Hodge lattice with the
constructed coordinate change from the lattice `GL` to AE.3's transported
ambient `GL`. -/
noncomputable def hodgeModelToIntegralAmbientOfLatticeAction
    (X : IntegralQuotientIndexedAE3Data p hp)
    (indexEquiv : X.G.Index ≃
      Fin (Module.finrank (IntLocalizedAt p hp)
        I.data.hodgeCover.goodLatticeContext.lattice))
    (hodgeToLatticeAmbient : AffineGroupHopf.Hom
      I.data.hodgeCover.coverIntegralModel.model
      (ActualHodgeSiegelCarrier.latticeIntegralLinearAmbient
        I.data.hodgeCover)) :
    AffineGroupHopf.Hom
      I.data.hodgeCover.coverIntegralModel.model X.integralAmbientGroup :=
  AffineGroupHopf.Hom.comp
    (X.hodgeLatticeAmbientToIntegralAmbient I.data.hodgeCover indexEquiv)
    hodgeToLatticeAmbient

/-- A closed Hodge action on the good lattice remains a closed immersion after
the constructed change to AE.3's integral ambient. -/
theorem hodgeModelToIntegralAmbientOfLatticeAction_isClosedImmersion
    (X : IntegralQuotientIndexedAE3Data p hp)
    (indexEquiv : X.G.Index ≃
      Fin (Module.finrank (IntLocalizedAt p hp)
        I.data.hodgeCover.goodLatticeContext.lattice))
    (hodgeToLatticeAmbient : AffineGroupHopf.Hom
      I.data.hodgeCover.coverIntegralModel.model
      (ActualHodgeSiegelCarrier.latticeIntegralLinearAmbient
        I.data.hodgeCover))
    (hodgeToLatticeAmbient_closed :
      hodgeToLatticeAmbient.IsClosedImmersion) :
    (hodgeModelToIntegralAmbientOfLatticeAction
      (I := I) X indexEquiv hodgeToLatticeAmbient).IsClosedImmersion := by
  change Function.Surjective (fun x =>
    hodgeToLatticeAmbient
      (X.hodgeLatticeAmbientToIntegralAmbient I.data.hodgeCover indexEquiv x))
  exact Function.Surjective.comp hodgeToLatticeAmbient_closed
    (X.hodgeLatticeAmbientToIntegralAmbient_isIsomorphism
      I.data.hodgeCover indexEquiv).2

/-- **The quotient-indexed represented AE.3 attachment.**

The represented integral group is the actual descended affine group of the
source-ordered reduced two-chart diagram, transported to `ℤ_(p)`.  Nothing
about it is supplied as a proposition: it is constructed from the coordinate
equalizer of the actual chart quotients.

The only remaining input is the source-specific comparison with the
Hodge-carried integral model — the declared R2A boundary. -/
noncomputable def ofQuotientIndexedReduced
    (X : IntegralQuotientIndexedAE3Data p hp)
    (comparison : AffineGroupHopf.Hom X.descendedGroup
      I.data.hodgeCover.coverIntegralModel.model)
    (comparison_isIso : comparison.IsIsomorphism) :
    TargetMAE3Attachment I where
  representedIntegralGroup := X.descendedGroup
  comparison := comparison
  comparison_isIso := comparison_isIso

/-- **Source-shaped R2A attachment by equality of schematic closures.**

The Hodge integral model is embedded into the same integral `GL` as the
constructed AE.3 group.  Once the source-specific theorem identifies the two
Hopf kernels, the comparison is no longer supplied by the caller: the first
isomorphism theorem constructs it canonically. -/
noncomputable def ofQuotientIndexedSameIntegralClosure
    (X : IntegralQuotientIndexedAE3Data p hp)
    (hodgeToAmbient : AffineGroupHopf.Hom
      I.data.hodgeCover.coverIntegralModel.model X.integralAmbientGroup)
    (hodgeToAmbient_closed : hodgeToAmbient.IsClosedImmersion)
    (sameClosure :
      RingHom.ker
          (X.descendedToIntegralAmbient :
            X.integralAmbientGroup.Coord →ₐ[IntLocalizedAt p hp]
              X.descendedGroup.Coord).toRingHom =
        RingHom.ker
          (hodgeToAmbient :
            X.integralAmbientGroup.Coord →ₐ[IntLocalizedAt p hp]
              I.data.hodgeCover.coverIntegralModel.model.Coord).toRingHom) :
    TargetMAE3Attachment I := by
  let hAE := X.descendedToIntegralAmbient_isClosedImmersion
  let comparison : AffineGroupHopf.Hom X.descendedGroup
      I.data.hodgeCover.coverIntegralModel.model :=
    AffineGroupHopf.Hom.comparisonOfClosedImmersionsWithSameKernel
      X.descendedToIntegralAmbient hodgeToAmbient hAE hodgeToAmbient_closed sameClosure
  exact ofQuotientIndexedReduced X comparison
    (AffineGroupHopf.Hom.comparisonOfClosedImmersionsWithSameKernel_isIsomorphism
      X.descendedToIntegralAmbient hodgeToAmbient hAE hodgeToAmbient_closed sameClosure)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **R2A attachment from equality on the generic fibre.**

Two reductive/flat closed subgroup models in the same integral ambient are the same
schematic closure as soon as their Hopf kernels extend to the same ideal on
the generic fibre.  Thus the caller no longer supplies equality of the
integral closure ideals: it supplies the source-level rational comparison and
flatness of both models is derived: on the Hodge side from the reductivity
already carried by `IntegralModelAtP`, and on the AE.3 side from the
quotient-indexed descent package. -/
noncomputable def ofQuotientIndexedSameGenericFibre
    (X : IntegralQuotientIndexedAE3Data p hp)
    (hodgeToAmbient : AffineGroupHopf.Hom
      I.data.hodgeCover.coverIntegralModel.model X.integralAmbientGroup)
    (hodgeToAmbient_closed : hodgeToAmbient.IsClosedImmersion)
    (J : HopfIdeal ℚ (X.integralAmbientGroup.genericFibre ℚ).Coord)
    (ae3_generic_fibre :
      Ideal.map (X.genericClosureData J).toGeneric
          X.descendedAmbientKernel.toIdeal = J.toIdeal)
    (hodge_generic_fibre :
      Ideal.map (X.genericClosureData J).toGeneric
          (HopfIdeal.kerOfSurjective hodgeToAmbient
            hodgeToAmbient_closed).toIdeal = J.toIdeal) :
    TargetMAE3Attachment I := by
  let KAE := X.descendedAmbientKernel
  let KH := HopfIdeal.kerOfSurjective hodgeToAmbient hodgeToAmbient_closed
  have hodgeModel_flat : I.data.hodgeCover.coverIntegralModel.model.IsFlat :=
    I.data.hodgeCover.coverIntegralModel.modelReductive.isFlat
  letI : Module.Flat (IntLocalizedAt p hp)
      (X.integralAmbientGroup.Coord ⧸ KAE.toIdeal) :=
    AffineGroupHopf.Hom.quotientKer_flat_of_closedImmersion
      X.descendedToIntegralAmbient X.descendedToIntegralAmbient_isClosedImmersion
        X.descendedGroup_isFlat
  letI : Module.Flat (IntLocalizedAt p hp)
      (X.integralAmbientGroup.Coord ⧸ KH.toIdeal) :=
    AffineGroupHopf.Hom.quotientKer_flat_of_closedImmersion
      hodgeToAmbient hodgeToAmbient_closed hodgeModel_flat
  have hAE : KAE.toIdeal = (X.genericClosureData J).contractedIdeal :=
    (X.genericClosureData J).eq_contractedIdeal_of_flat KAE.toIdeal ae3_generic_fibre
  have hHodge : KH.toIdeal = (X.genericClosureData J).contractedIdeal :=
    (X.genericClosureData J).eq_contractedIdeal_of_flat KH.toIdeal hodge_generic_fibre
  apply ofQuotientIndexedSameIntegralClosure X hodgeToAmbient hodgeToAmbient_closed
  simpa [KAE, KH, IntegralQuotientIndexedAE3Data.descendedAmbientKernel,
    HopfIdeal.kerOfSurjective_toIdeal] using hAE.trans hHodge.symm

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **R2A attachment from the source's rational comparison diagram.**

Suppose the Hodge model and the quotient-indexed AE.3 model are flat closed
subgroups of the same integral ambient.  It is enough to identify their
generic fibres by an isomorphism compatible with the two generic-fibre
immersions.  Right-exactness identifies each generic kernel with the extension
of its integral Hopf kernel, and compatibility plus injectivity of the
comparison identifies the two generic kernels.  The common rational Hopf ideal
and both extension equalities required by
`ofQuotientIndexedSameGenericFibre` are therefore constructed, not supplied. -/
noncomputable def ofQuotientIndexedCompatibleGenericFibre
    (X : IntegralQuotientIndexedAE3Data p hp)
    (hodgeToAmbient : AffineGroupHopf.Hom
      I.data.hodgeCover.coverIntegralModel.model X.integralAmbientGroup)
    (hodgeToAmbient_closed : hodgeToAmbient.IsClosedImmersion)
    (genericComparison : AffineGroupHopf.Hom
      (X.descendedGroup.baseChange ℚ)
      (I.data.hodgeCover.coverIntegralModel.model.baseChange ℚ))
    (genericComparison_isIso : genericComparison.IsIsomorphism)
    (genericComparison_compatible :
      AffineGroupHopf.Hom.comp (hodgeToAmbient.baseChange ℚ) genericComparison =
        X.descendedToIntegralAmbient.baseChange ℚ) :
    TargetMAE3Attachment I := by
  let hAE := X.descendedToIntegralAmbient_isClosedImmersion
  let hAEQ := hAE.baseChange ℚ
  let J : HopfIdeal ℚ (X.integralAmbientGroup.genericFibre ℚ).Coord :=
    HopfIdeal.kerOfSurjective (X.descendedToIntegralAmbient.baseChange ℚ) hAEQ
  apply ofQuotientIndexedSameGenericFibre X hodgeToAmbient hodgeToAmbient_closed
    J
  · simpa [J, IntegralQuotientIndexedAE3Data.genericClosureData,
      IntegralQuotientIndexedAE3Data.descendedAmbientKernel,
      HopfIdeal.kerOfSurjective_toIdeal] using
        (AffineGroupHopf.Hom.ker_baseChange_of_isClosedImmersion
          X.descendedToIntegralAmbient hAE ℚ).symm
  · have hbaseHodge :=
      AffineGroupHopf.Hom.ker_baseChange_of_isClosedImmersion
        hodgeToAmbient hodgeToAmbient_closed ℚ
    have hgenericKernel :=
      AffineGroupHopf.Hom.ker_eq_of_comp_isomorphism
        (X.descendedToIntegralAmbient.baseChange ℚ)
        (hodgeToAmbient.baseChange ℚ) genericComparison genericComparison_isIso
          genericComparison_compatible
    simpa [J, IntegralQuotientIndexedAE3Data.genericClosureData,
      HopfIdeal.kerOfSurjective_toIdeal] using
        hbaseHodge.symm.trans hgenericKernel.symm

/-- **R2A attachment from an AE.3 generic-fibre identification with the
existing rational Hodge group.**

The Hodge integral model already carries an isomorphism from its generic fibre
to `coverGroup`.  Hence the genuinely new rational datum is only an
isomorphism from the AE.3 generic fibre to that same represented Hodge group.
Composing it with the inverse of the existing Hodge comparison constructs the
generic comparison used by `ofQuotientIndexedCompatibleGenericFibre`. -/
noncomputable def ofQuotientIndexedGenericFibreToHodgeGroup
    (X : IntegralQuotientIndexedAE3Data p hp)
    (hodgeToAmbient : AffineGroupHopf.Hom
      I.data.hodgeCover.coverIntegralModel.model X.integralAmbientGroup)
    (hodgeToAmbient_closed : hodgeToAmbient.IsClosedImmersion)
    (ae3GenericToHodge : AffineGroupHopf.Hom
      (X.descendedGroup.baseChange ℚ) I.data.hodgeCover.coverGroup)
    (ae3GenericToHodge_isIso : ae3GenericToHodge.IsIsomorphism)
    (genericCompatibility :
      AffineGroupHopf.Hom.comp (hodgeToAmbient.baseChange ℚ)
          (AffineGroupHopf.Hom.comp
            I.data.hodgeCover.coverIntegralModel.genericFibreComparison_isIso.inv
            ae3GenericToHodge) =
        X.descendedToIntegralAmbient.baseChange ℚ) :
    TargetMAE3Attachment I := by
  let hHodge :=
    I.data.hodgeCover.coverIntegralModel.genericFibreComparison_isIso
  let genericComparison : AffineGroupHopf.Hom
      (X.descendedGroup.baseChange ℚ)
      (I.data.hodgeCover.coverIntegralModel.model.baseChange ℚ) :=
    AffineGroupHopf.Hom.comp hHodge.inv ae3GenericToHodge
  apply ofQuotientIndexedCompatibleGenericFibre X hodgeToAmbient
    hodgeToAmbient_closed genericComparison
  · exact hHodge.inv_isIsomorphism.comp ae3GenericToHodge_isIso
  · exact genericCompatibility

@[simp] theorem ofQuotientIndexedReduced_representedIntegralGroup
    (X : IntegralQuotientIndexedAE3Data p hp)
    (comparison : AffineGroupHopf.Hom X.descendedGroup
      I.data.hodgeCover.coverIntegralModel.model)
    (comparison_isIso : comparison.IsIsomorphism) :
    (ofQuotientIndexedReduced (I := I) X comparison
        comparison_isIso).representedIntegralGroup = X.descendedGroup := rfl

/-- The Target-M endpoint together with reductivity of the constructed
quotient-indexed AE.3 group.  This is the visible edge from the source-ordered
AE.3 chain into `TargetMSpine`. -/
theorem quotientIndexed_handoff_keeps_target_endpoint
    (X : IntegralQuotientIndexedAE3Data p hp)
    (comparison : AffineGroupHopf.Hom X.descendedGroup
      I.data.hodgeCover.coverIntegralModel.model)
    (comparison_isIso : comparison.IsIsomorphism) :
    TargetMConclusion I.toSpineInput ∧
      AffineGroupHopf.IsReductive X.descendedGroup :=
  ⟨conditionalActualTargetMSpine I,
    (ofQuotientIndexedReduced (I := I) X comparison comparison_isIso).representedReductive⟩

/-- **The source-shaped quotient-indexed handoff to Target M.**

Unlike `quotientIndexed_handoff_keeps_target_endpoint`, this theorem does not
take an integral comparison isomorphism.  The Hodge and AE.3 models are placed
in one integral linear ambient, and the source supplies only the rational
identification with the already-carried Hodge group together with compatibility
of the generic-fibre immersions.  Uniqueness of flat schematic closure then
constructs the integral comparison used by the Target-M attachment. -/
theorem quotientIndexed_genericFibre_handoff_keeps_target_endpoint
    (X : IntegralQuotientIndexedAE3Data p hp)
    (hodgeToAmbient : AffineGroupHopf.Hom
      I.data.hodgeCover.coverIntegralModel.model X.integralAmbientGroup)
    (hodgeToAmbient_closed : hodgeToAmbient.IsClosedImmersion)
    (ae3GenericToHodge : AffineGroupHopf.Hom
      (X.descendedGroup.baseChange ℚ) I.data.hodgeCover.coverGroup)
    (ae3GenericToHodge_isIso : ae3GenericToHodge.IsIsomorphism)
    (genericCompatibility :
      AffineGroupHopf.Hom.comp (hodgeToAmbient.baseChange ℚ)
          (AffineGroupHopf.Hom.comp
            I.data.hodgeCover.coverIntegralModel.genericFibreComparison_isIso.inv
            ae3GenericToHodge) =
        X.descendedToIntegralAmbient.baseChange ℚ) :
    TargetMConclusion I.toSpineInput ∧
      AffineGroupHopf.IsReductive X.descendedGroup :=
  ⟨conditionalActualTargetMSpine I,
    (ofQuotientIndexedGenericFibreToHodgeGroup (I := I) X hodgeToAmbient
      hodgeToAmbient_closed ae3GenericToHodge ae3GenericToHodge_isIso
      genericCompatibility).representedReductive⟩

/-- **R2A handoff from the source's good-lattice action.**

The caller no longer places the Hodge model into AE.3's ambient `GL`.  It gives
the mathematically source-shaped data: a closed integral action on the actual
good Hodge lattice and an identification of that lattice's finite basis with
AE.3's coordinate index.  Reindexing invariance of represented `GL` and base
change construct the common integral ambient map; uniqueness of flat
schematic closure then gives the Target-M comparison exactly as in the generic
fibre handoff above. -/
theorem quotientIndexed_hodgeLatticeAction_handoff_keeps_target_endpoint
    (X : IntegralQuotientIndexedAE3Data p hp)
    (indexEquiv : X.G.Index ≃
      Fin (Module.finrank (IntLocalizedAt p hp)
        I.data.hodgeCover.goodLatticeContext.lattice))
    (hodgeToLatticeAmbient : AffineGroupHopf.Hom
      I.data.hodgeCover.coverIntegralModel.model
      (ActualHodgeSiegelCarrier.latticeIntegralLinearAmbient
        I.data.hodgeCover))
    (hodgeToLatticeAmbient_closed :
      hodgeToLatticeAmbient.IsClosedImmersion)
    (ae3GenericToHodge : AffineGroupHopf.Hom
      (X.descendedGroup.baseChange ℚ) I.data.hodgeCover.coverGroup)
    (ae3GenericToHodge_isIso : ae3GenericToHodge.IsIsomorphism)
    (genericCompatibility :
      AffineGroupHopf.Hom.comp
          ((hodgeModelToIntegralAmbientOfLatticeAction
            (I := I) X indexEquiv hodgeToLatticeAmbient).baseChange ℚ)
          (AffineGroupHopf.Hom.comp
            I.data.hodgeCover.coverIntegralModel.genericFibreComparison_isIso.inv
            ae3GenericToHodge) =
        X.descendedToIntegralAmbient.baseChange ℚ) :
    TargetMConclusion I.toSpineInput ∧
      AffineGroupHopf.IsReductive X.descendedGroup :=
  quotientIndexed_genericFibre_handoff_keeps_target_endpoint
    (I := I) X
    (hodgeModelToIntegralAmbientOfLatticeAction
      (I := I) X indexEquiv hodgeToLatticeAmbient)
    (hodgeModelToIntegralAmbientOfLatticeAction_isClosedImmersion
      (I := I) X indexEquiv hodgeToLatticeAmbient
      hodgeToLatticeAmbient_closed)
    ae3GenericToHodge ae3GenericToHodge_isIso genericCompatibility

end TargetMAE3Attachment

end VasiuICM

#print axioms VasiuICM.TargetMAE3Attachment.ofQuotientIndexedReduced
#print axioms VasiuICM.TargetMAE3Attachment.ofQuotientIndexedSameIntegralClosure
#print axioms VasiuICM.TargetMAE3Attachment.ofQuotientIndexedSameGenericFibre
#print axioms VasiuICM.TargetMAE3Attachment.ofQuotientIndexedCompatibleGenericFibre
#print axioms VasiuICM.TargetMAE3Attachment.ofQuotientIndexedGenericFibreToHodgeGroup
#print axioms VasiuICM.TargetMAE3Attachment.quotientIndexed_handoff_keeps_target_endpoint
#print axioms VasiuICM.TargetMAE3Attachment.quotientIndexed_genericFibre_handoff_keeps_target_endpoint
#print axioms VasiuICM.TargetMAE3Attachment.quotientIndexed_hodgeLatticeAction_handoff_keeps_target_endpoint
#print axioms VasiuICM.IntegralQuotientIndexedAE3Data.descendedGroup
#print axioms VasiuICM.IntegralQuotientIndexedAE3Data.hodgeLatticeAmbientToIntegralAmbient_isIsomorphism
#print axioms VasiuICM.IntegralQuotientIndexedAE3Data.descendedToIntegralAmbient_isClosedImmersion
#print axioms VasiuICM.IntegralQuotientIndexedAE3Data.descendedAffineGroupOverBase_smooth_reductive
