import RequestProject.Vasiu.ModularCurveLiteralSemantics
import RequestProject.Vasiu.ModularCurveCMReciprocity
import RequestProject.Vasiu.ModularCurveToricTarget
import RequestProject.Vasiu.StandardModularGroupModels
import RequestProject.Vasiu.StandardModularIntegralModels
import RequestProject.Vasiu.StandardModularPAdicLevel
import RequestProject.Vasiu.StandardModularFixedPAdicCompatibility
import RequestProject.Vasiu.StandardModularFiniteAdeleLevel
import RequestProject.Vasiu.StandardModularPointTopology
import RequestProject.Vasiu.StandardModularGL2FiniteAdeleLevel
import RequestProject.Vasiu.StandardModularToricTargetFiniteAdeleLevel
import RequestProject.Vasiu.StandardModularAdjointLevels
import RequestProject.Vasiu.StandardModularGL2PAdicCompactness
import RequestProject.Vasiu.StandardModularToricTargetPAdicCompactness
import RequestProject.Vasiu.StandardModularGL2FiniteAdeleCompactness
import RequestProject.Vasiu.StandardModularToricTargetFiniteAdeleCompactness
import RequestProject.Vasiu.StandardModularGL2AwayFromPCompactness
import RequestProject.Vasiu.StandardModularToricTargetAwayFromPCompactness
import RequestProject.Vasiu.StandardModularM1Nondegeneracy
import RequestProject.Vasiu.GL2AdjointFppfSurjective
import RequestProject.Vasiu.StandardModularGoodEmbedding

/-!
# M1 production root

This is the only module permitted to claim progress toward an honest M1
instance. It roots the actual modular objects and assembles the twelve proved
anti-vacuity clauses at their exact dependent indices. It does not construct
the Va3 source package, a nonconstant tower, or nontrivial transfer, and hence
does not declare an unconditional M1 theorem.

Adding an import here is not enough to retire a dependency. A future
declaration must use the imported mathematics to remove a named input from the
forward constructor ending at `actualTargetMSpine`.
-/

namespace VasiuICM
namespace M1Production

/-- The represented rational group of the current modular witness. -/
noncomputable abbrev modularGroup := ModularCurveShimura.rationalGroup

/-! The exact field-valued represented closure now has an object-level
source-faithful rank-one certificate.  This is a concrete producer for the
mathematical obligation; the arbitrary boundary predicate below remains a
separate, unresolved source interface. -/
noncomputable def modularClosureSourceFaithfulRankOneData
    (p : ℕ) (hp : p.Prime)
    (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K] :
    letI : Algebra (StandardModularZariskiClosure.input p hp).R K := by
      change Algebra (IntLocalizedAt p hp) K
      infer_instance
    SourceFaithfulSplitRankOne.Data
      ((StandardModularZariskiClosure.closureData p hp).closureGroup.baseChange K) :=
  by
    letI : Algebra (StandardModularZariskiClosure.input p hp).R K := by
      change Algebra (IntLocalizedAt p hp) K
      infer_instance
    exact StandardModularReductivity.exactData p hp K

/-! The complete source-faithful rank-one criterion is exposed at the same
exact represented determinant-one fibre.  This is a concrete producer for the
remaining Gate 3A mathematics; it is intentionally not coerced into the
boundary's reductivity premise. -/
noncomputable def modularClosureSourceFaithfulSplitRankOneCriterion
    (p : ℕ) (hp : p.Prime)
    (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K] :
    letI : Algebra (StandardModularZariskiClosure.input p hp).R K := by
      change Algebra (IntLocalizedAt p hp) K
      infer_instance
    SourceFaithfulSplitRankOne.Criterion
      (StandardModularZariskiClosure.closureFibreSpecialLinear p hp K).toAffineGroup :=
  by
    letI : Algebra (StandardModularZariskiClosure.input p hp).R K := by
      change Algebra (IntLocalizedAt p hp) K
      infer_instance
    exact StandardModularReductivity.exactRankOneCriterion p hp K

/-- The M1 cover group is the literal standard represented `GL_2`, certified
by an actual coordinate Hopf-algebra isomorphism rather than by the defective
weighted-root-generation predicate.  This does not yet certify the adjoint
group or replace the integral-model carrier. -/
noncomputable def modularGroupStandardModel :
    StandardModularModelIdentification modularGroup :=
  StandardModularModelIdentification.generalLinearTwo ℚ

/-- The standard modular cover model over `Z_(p)`, constructed without the
legacy reductivity predicate. -/
noncomputable def modularCoverIntegralModel (p : ℕ) (hp : p.Prime) :
    FixedStandardIntegralModelAtP p hp modularGroup :=
  FixedStandardIntegralModelAtP.generalLinearTwo p hp

/-- The standard distinct target model `GL_2 x G_m` over `Z_(p)`, likewise
constructed without the legacy reductivity predicate. -/
noncomputable def modularTargetIntegralModel (p : ℕ) (hp : p.Prime) :
    FixedStandardIntegralModelAtP p hp ModularCurveToricTarget.group :=
  FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative p hp

/-- The actual cover level `GL_2(Z_p) <= GL_2(Q_p)`. -/
noncomputable def modularCoverPAdicLevel (p : ℕ) [Fact p.Prime] :
    PAdicLevel p (Fact.out) modularGroup :=
  ⟨(modularCoverIntegralModel p (Fact.out)).padicIntegralLevel p⟩

/-- The actual target level `(GL_2 x G_m)(Z_p) <=
(GL_2 x G_m)(Q_p)`. -/
noncomputable def modularTargetPAdicLevel (p : ℕ) [Fact p.Prime] :
    PAdicLevel p (Fact.out) ModularCurveToricTarget.group :=
  ⟨(modularTargetIntegralModel p (Fact.out)).padicIntegralLevel p⟩

/-- The canonical modular cover level at `p` is compact open. -/
theorem modularCoverPAdicLevel_isCompactOpen
    (p : ℕ) [Fact p.Prime] :
    (modularCoverPAdicLevel p).IsCompactOpen := by
  simpa [modularCoverPAdicLevel, modularCoverIntegralModel] using
    VasiuICM.fixedCoverPAdicLevel_isCompactOpen p (Fact.out)

/-- The canonical modular target level at `p` is compact open. -/
theorem modularTargetPAdicLevel_isCompactOpen
    (p : ℕ) [Fact p.Prime] :
    (modularTargetPAdicLevel p).IsCompactOpen := by
  simpa [modularTargetPAdicLevel, modularTargetIntegralModel] using
    VasiuICM.fixedTargetPAdicLevel_isCompactOpen p (Fact.out)

/-- The fixed target p-adic level maps into the fixed cover p-adic level under
the first projection. -/
theorem modularTargetPAdicLevel_mapsTo_cover
    (p : ℕ) [Fact p.Prime] :
    (modularTargetPAdicLevel p).MapsTo (modularCoverPAdicLevel p)
      ModularCurveToricTarget.toCover := by
  simpa [modularTargetPAdicLevel, modularCoverPAdicLevel,
    modularTargetIntegralModel, modularCoverIntegralModel] using
    fixedTargetPAdicLevel_mapsTo_cover p (Fact.out)

/-- The actual adjoint p-adic level, obtained as the image of the fixed cover
level under `GL_2 -> PGL_2`. -/
noncomputable def modularAdjointPAdicLevel (p : ℕ) [Fact p.Prime] :
    PAdicLevel p (Fact.out) ModularCurveShimura.adjointGroup :=
  standardModularAdjointPAdicLevel p (Fact.out)

/-- The canonical modular adjoint level at `p` is compact open. -/
theorem modularAdjointPAdicLevel_isCompactOpen
    (p : ℕ) [Fact p.Prime] :
    (modularAdjointPAdicLevel p).IsCompactOpen := by
  simpa [modularAdjointPAdicLevel] using
    standardModularAdjointPAdicLevel_isCompactOpen p (Fact.out)

/-- The fixed cover p-adic level maps onto the fixed adjoint image level. -/
theorem modularCoverPAdicLevel_mapsTo_adjoint
    (p : ℕ) [Fact p.Prime] :
    (modularCoverPAdicLevel p).MapsTo (modularAdjointPAdicLevel p)
      GL2Adjoint.adjointQuotient := by
  simpa [modularCoverPAdicLevel, modularAdjointPAdicLevel] using
    standardModularCoverPAdicLevel_mapsTo_adjoint p (Fact.out)

/-- The actual finite adele ring of the modular reflex field `Q`. -/
noncomputable abbrev modularFiniteAdeleRing := RationalFiniteAdeleRing

/-- The ring-level integral finite-adele locus `\prod_v Z_v` inside `A_f`.

This is not yet the compact-open subgroup of represented group points
`G(A_f)`: it is the finite-adele ring-level object that the next point-space
topology construction must transport through the fixed standard group models. -/
noncomputable def modularIntegralFiniteAdeleSet :
    Set modularFiniteAdeleRing :=
  rationalFiniteAdeleIntegralSet

theorem modularIntegralFiniteAdeleSet_isOpen :
    IsOpen modularIntegralFiniteAdeleSet :=
  rationalFiniteAdeleIntegralSet_isOpen

/-- The explicit evaluation topology on modular cover finite-adele points. -/
noncomputable def modularCoverFiniteAdelePointTopology :
    TopologicalSpace (modularGroup.Points modularFiniteAdeleRing) :=
  AffineGroupHopf.Points.evaluationTopology modularGroup modularFiniteAdeleRing

/-- The explicit evaluation topology on modular target finite-adele points. -/
noncomputable def modularTargetFiniteAdelePointTopology :
    TopologicalSpace (ModularCurveToricTarget.group.Points modularFiniteAdeleRing) :=
  AffineGroupHopf.Points.evaluationTopology
    ModularCurveToricTarget.group modularFiniteAdeleRing

theorem modularCoverFiniteAdelePoint_eval_continuous
    (x : modularGroup.Coord) :
    @Continuous (modularGroup.Points modularFiniteAdeleRing) modularFiniteAdeleRing
      modularCoverFiniteAdelePointTopology _ (fun f => f x) :=
  AffineGroupHopf.Points.evaluation_continuous modularGroup
    modularFiniteAdeleRing x

/-- The actual integral finite-adelic level of the modular cover, identified
with `GL_2(A_f)` through the standard represented model. -/
noncomputable def modularCoverFiniteAdelicLevel :
    FiniteAdelicLevel modularGroup :=
  ⟨generalLinearTwoFiniteAdeleIntegralLevel⟩

theorem modularCoverFiniteAdelicLevel_isOpen :
    @IsOpen (modularGroup.Points modularFiniteAdeleRing)
      modularCoverFiniteAdelePointTopology
      (modularCoverFiniteAdelicLevel.subgroup :
        Set (modularGroup.Points modularFiniteAdeleRing)) :=
  generalLinearTwoFiniteAdeleIntegralLevel_isOpen

/-- The canonical modular cover level in finite-adelic points is compact
open. -/
theorem modularCoverFiniteAdelicLevel_isCompactOpen :
    modularCoverFiniteAdelicLevel.IsCompactOpen := by
  simpa [modularCoverFiniteAdelicLevel] using
    generalLinearTwoFiniteAdelicLevel_isCompactOpen

/-- The actual integral finite-adelic level of the distinct target
`GL_2 x G_m`. -/
noncomputable def modularTargetFiniteAdelicLevel :
    FiniteAdelicLevel ModularCurveToricTarget.group :=
  toricTargetFiniteAdelicLevel

theorem modularTargetFiniteAdelicLevel_isOpen :
    @IsOpen (ModularCurveToricTarget.group.Points modularFiniteAdeleRing)
      modularTargetFiniteAdelePointTopology
      (modularTargetFiniteAdelicLevel.subgroup :
        Set (ModularCurveToricTarget.group.Points modularFiniteAdeleRing)) :=
  toricTargetFiniteAdelicLevel_isOpen

/-- The canonical modular target level in finite-adelic points is compact
open. -/
theorem modularTargetFiniteAdelicLevel_isCompactOpen :
    modularTargetFiniteAdelicLevel.IsCompactOpen := by
  simpa [modularTargetFiniteAdelicLevel] using
    toricTargetFiniteAdelicLevel_isCompactOpen

/-- The constructed target finite-adelic level maps into the constructed cover
level under the first projection. -/
theorem modularTargetFiniteAdelicLevel_mapsTo_cover :
    modularTargetFiniteAdelicLevel.MapsTo modularCoverFiniteAdelicLevel
      ModularCurveToricTarget.toCover := by
  simpa [modularTargetFiniteAdelicLevel, modularCoverFiniteAdelicLevel] using
    toricTargetFiniteAdelicLevel_mapsTo_cover

/-- The actual adjoint full finite-adelic level, obtained as the image of the
fixed cover level under `GL_2 -> PGL_2`. -/
noncomputable def modularAdjointFiniteAdelicLevel :
    FiniteAdelicLevel ModularCurveShimura.adjointGroup :=
  standardModularAdjointFiniteAdelicLevel

/-- The canonical full finite-adelic adjoint level is compact open. -/
theorem modularAdjointFiniteAdelicLevel_isCompactOpen :
    modularAdjointFiniteAdelicLevel.IsCompactOpen := by
  simpa [modularAdjointFiniteAdelicLevel] using
    standardModularAdjointFiniteAdelicLevel_isCompactOpen

/-- The fixed cover finite-adelic level maps onto the fixed adjoint image
level. -/
theorem modularCoverFiniteAdelicLevel_mapsTo_adjoint :
    modularCoverFiniteAdelicLevel.MapsTo modularAdjointFiniteAdelicLevel
      GL2Adjoint.adjointQuotient := by
  simpa [modularCoverFiniteAdelicLevel, modularAdjointFiniteAdelicLevel] using
    standardModularCoverFiniteAdelicLevel_mapsTo_adjoint

/-- The direct integral cover level away from `p`. -/
noncomputable def modularCoverAwayFromPLevel
    (p : ℕ) (hp : p.Prime) :
    AwayFromPLevel p hp modularGroup :=
  standardModularCoverAwayFromPLevel p hp

/-- The direct integral target level away from `p`. -/
noncomputable def modularTargetAwayFromPLevel
    (p : ℕ) (hp : p.Prime) :
    AwayFromPLevel p hp ModularCurveToricTarget.group :=
  toricTargetAwayFromPLevel p hp

/-- The adjoint image of the direct integral cover level away from `p`. -/
noncomputable def modularAdjointAwayFromPLevel
    (p : ℕ) (hp : p.Prime) :
    AwayFromPLevel p hp ModularCurveShimura.adjointGroup :=
  standardModularAdjointAwayFromPLevel p hp

/-- The canonical adjoint level away from `p` is compact open. -/
theorem modularAdjointAwayFromPLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) :
    (modularAdjointAwayFromPLevel p hp).IsCompactOpen := by
  simpa [modularAdjointAwayFromPLevel] using
    standardModularAdjointAwayFromPLevel_isCompactOpen p hp

/-- The direct integral cover level away from `p` is compact open. -/
theorem modularCoverAwayFromPLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) :
    (modularCoverAwayFromPLevel p hp).IsCompactOpen := by
  simpa [modularCoverAwayFromPLevel,
    standardModularCoverAwayFromPLevel] using
    standardModularCoverAwayFromPIntegralLevel_isCompactOpen p hp

/-- The direct integral target level away from `p` is compact open. -/
theorem modularTargetAwayFromPLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) :
    (modularTargetAwayFromPLevel p hp).IsCompactOpen := by
  simpa [modularTargetAwayFromPLevel, toricTargetAwayFromPLevel] using
    toricTargetAwayFromPIntegralLevel_isCompactOpen
      (ell := p) (hell := hp)

/-- The direct target level away from `p` maps into the direct cover level. -/
theorem modularTargetAwayFromPLevel_mapsTo_cover
    (p : ℕ) (hp : p.Prime) :
    (modularTargetAwayFromPLevel p hp).MapsTo
      (modularCoverAwayFromPLevel p hp) ModularCurveToricTarget.toCover := by
  simpa [modularTargetAwayFromPLevel, modularCoverAwayFromPLevel] using
    toricTargetAwayFromPLevel_mapsTo_cover p hp

/-- The direct cover level maps onto its fixed adjoint image level. -/
theorem modularCoverAwayFromPLevel_mapsTo_adjoint
    (p : ℕ) (hp : p.Prime) :
    (modularCoverAwayFromPLevel p hp).MapsTo
      (modularAdjointAwayFromPLevel p hp) GL2Adjoint.adjointQuotient := by
  simpa [modularCoverAwayFromPLevel, modularAdjointAwayFromPLevel] using
    standardModularCoverAwayFromPLevel_mapsTo_adjoint p hp

theorem modularTargetFiniteAdelePoint_eval_continuous
    (x : ModularCurveToricTarget.group.Coord) :
    @Continuous (ModularCurveToricTarget.group.Points modularFiniteAdeleRing)
      modularFiniteAdeleRing modularTargetFiniteAdelePointTopology _
      (fun f => f x) :=
  AffineGroupHopf.Points.evaluation_continuous
    ModularCurveToricTarget.group modularFiniteAdeleRing x

/-- The already constructed full point-set Shimura tower. This is not the
complex Shimura scheme required by the canonical-model stage. -/
abbrev modularPointSetTower := ModularCurveShimura.ComplexShimuraTowerPoints

/-- The standard CM point currently available on the point-set tower. -/
noncomputable def standardCMPoint : modularPointSetTower :=
  ModularCurveShimura.standardSpecialTowerPoint

theorem standardCMPoint_isSpecial :
    ModularCurveShimura.IsSpecialTowerPoint standardCMPoint :=
  ModularCurveShimura.standardSpecialTowerPoint_isSpecial

/-- The standard modular symplectic space has positive dimension. -/
theorem modularPositiveDimension (p : ℕ) (hp : p.Prime) :
    0 < Module.finrank ℚ (ModularCurveGoodLattice.space p hp).W :=
  StandardModularM1Nondegeneracy.positiveDimension p hp

/-- The standard modular cover has a genuine nonzero root subgroup. -/
noncomputable def modularNonemptyRootSystem :
    NonemptyRootSubgroupWitness modularGroup :=
  StandardModularM1Nondegeneracy.nonemptyRootSystem

/-- The standard modular symplectic representation is nontrivial. -/
theorem modularSymplecticRepresentation_nontrivial
    (p : ℕ) (hp : p.Prime) :
    ∃ g : modularGroup.Points ℚ,
      (ModularCurveGoodLattice.embedding p hp).f g ≠ 1 :=
  StandardModularM1Nondegeneracy.symplecticRepresentation_nontrivial p hp

/-! ## Indexed M1 assembly -/

open CategoryTheory AlgebraicGeometry
open ModularCurveLiteralSemantics

variable {p : ℕ} {hp : p.Prime}
variable (E : GoodEmbeddingBoundary.{0})
variable (B : ModelGeometryBoundary boundary)
variable (five_le_p : 5 ≤ p)
variable (theorem6511b : VasiuTheorem6511b)
variable (corollary586 : VasiuCorollary586
  (StandardModularGoodEmbedding.sourceFaithfulBoundary E))
variable (standardDerivedCentralIsogeny :
  ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny)
variable (baseModel : IntegralModelScheme (basePrime p hp).localRing)
variable (baseModel_isICM : B.IsIntegralCanonicalModel
  ModularCurveShimura.adjointGroup
  standardModularAdjointFiniteAdelicLevel
  (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) baseModel)
variable (baseTower : FiniteLevelTower (basePrime p hp).localRing baseModel)
variable (coverModel : IntegralModelScheme (basePrime p hp).localRing)
variable (coverGenericToBaseModel : GenericToModelMap
  (B.genericShimuraVariety ModularCurveShimura.rationalGroup
    standardModularCoverFiniteAdelicLevel
    (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).carrier
  baseModel.carrier)
variable (coverNormalization : coverModel.carrier ⟶ baseModel.carrier)
variable (coverNormalization_over :
  coverNormalization ≫ baseModel.structureMorphism =
    coverModel.structureMorphism)
variable (coverNormalization_isNormalization :
  SchemeNormalization.IsNormalizationOfIn coverGenericToBaseModel.hom
    coverNormalization)
variable (coverModel_proEtale :
  ProEtale.IsVasiuProEtaleCover coverNormalization)
variable (coverModel_isICM : B.IsIntegralCanonicalModel
  ModularCurveShimura.rationalGroup
  standardModularCoverFiniteAdelicLevel
  (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) coverModel)

/-- The canonical modular transfer carrier, with all proved group, integral
model, and adelic-level fields fixed.  Its arguments are exactly the remaining
model-geometry and source-theorem inputs. -/
noncomputable def modularTransferData :
    CorrectedPreabelianTransferData p hp boundary
      (StandardModularGoodEmbedding.sourceFaithfulBoundary E) B :=
  correctedPreabelianTransferData E B five_le_p theorem6511b corollary586
    standardDerivedCentralIsogeny baseModel
    baseModel_isICM baseTower coverModel coverGenericToBaseModel
    coverNormalization coverNormalization_over
    coverNormalization_isNormalization coverModel_proEtale coverModel_isICM

/-- Assemble the twelve proved modular M1 clauses at the exact objects sent
down the Target-M spine.  The only anti-vacuity inputs left are a nonconstant
base tower and nontriviality of the constructed Va3 transfer; the full Va3
source package remains explicit and is not repackaged as a conclusion. -/
noncomputable def modularHonestM1Witness
    (sourceData :
      Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData
        (modularTransferData E B five_le_p theorem6511b corollary586
          standardDerivedCentralIsogeny baseModel
          baseModel_isICM baseTower coverModel coverGenericToBaseModel
          coverNormalization coverNormalization_over
          coverNormalization_isNormalization
          coverModel_proEtale coverModel_isICM))
    (tower_nonconstant :
      (modularTransferData E B five_le_p theorem6511b corollary586
        standardDerivedCentralIsogeny baseModel
        baseModel_isICM baseTower coverModel coverGenericToBaseModel
        coverNormalization coverNormalization_over
        coverNormalization_isNormalization
        coverModel_proEtale coverModel_isICM).baseTower.IsNonconstant)
    (transfer_nontrivial : sourceData.HasNontrivialTransfer) :
    HonestM1Witness p hp
      (ActualShimuraDatum.ofCorrected
        (modularTransferData E B five_le_p theorem6511b corollary586
          standardDerivedCentralIsogeny baseModel
          baseModel_isICM baseTower coverModel coverGenericToBaseModel
          coverNormalization coverNormalization_over
          coverNormalization_isNormalization
          coverModel_proEtale coverModel_isICM).hodgeCover)
      (StandardModularGoodEmbedding.sourceFaithfulBoundary E) B where
  input := ActualTargetMSpineInput.ofCorrected _ sourceData
  positiveDimension := modularPositiveDimension p hp
  nonemptyRootSystem := modularNonemptyRootSystem
  symplecticRepresentation_nontrivial :=
    modularSymplecticRepresentation_nontrivial p hp
  coverPAdicLevel_isCompactOpen :=
    @modularCoverPAdicLevel_isCompactOpen p ⟨hp⟩
  adjointPAdicLevel_isCompactOpen :=
    @modularAdjointPAdicLevel_isCompactOpen p ⟨hp⟩
  targetPAdicLevel_isCompactOpen :=
    @modularTargetPAdicLevel_isCompactOpen p ⟨hp⟩
  coverAwayFromPLevel_isCompactOpen :=
    modularCoverAwayFromPLevel_isCompactOpen p hp
  adjointAwayFromPLevel_isCompactOpen :=
    modularAdjointAwayFromPLevel_isCompactOpen p hp
  targetAwayFromPLevel_isCompactOpen :=
    modularTargetAwayFromPLevel_isCompactOpen p hp
  coverFiniteAdelicLevel_isCompactOpen :=
    modularCoverFiniteAdelicLevel_isCompactOpen
  adjointFiniteAdelicLevel_isCompactOpen :=
    modularAdjointFiniteAdelicLevel_isCompactOpen
  targetFiniteAdelicLevel_isCompactOpen :=
    modularTargetFiniteAdelicLevel_isCompactOpen
  tower_nonconstant := tower_nonconstant
  transfer_nontrivial := transfer_nontrivial

end M1Production
end VasiuICM
