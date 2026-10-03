import RequestProject.Conditional.Va3ComponentNormalization

/-!
# The genuine compact quotient has an actual all-level cover with EP

Va3 §3.2.3(2)-(3) and §6.2.3 put smoothness at the compact quotient and
the extension property at the all-level object. This file constructs that
pair from the actual descended component and its actual compact quotient.

The finite-stage presentation retained by `Va3CompactQuotientProFinite`
gives finite transition maps: a map between two finite schemes over the
same base is finite. The coproduct projection is the already constructed
pullback of the single quotient projection, so its actual finite-transition
presentation is retained by base change and the explicit pullback isomorphism.
The EP proof stays on the component-induced all-level scheme throughout.

No finite-quotient EP descent `T`, all-level smoothness, ambient action `P/J`,
or old-to-source-faithful conversion is used by these constructions.

The final conditional finite-level theorem is carried by the actual compact
quotient, not by `D.targetNormalizationModel`, which the existing comparison
identifies with the all-level component coproduct. Identification of this
finite quotient's generic fibre with the specified finite-level Shimura
variety remains an explicit scheme isomorphism input; it is not proved here.
-/

noncomputable section
namespace VasiuICM
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe v
variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
  {Lb : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} S}
  {D : CorrectedPreabelianTransferData p hp S Lb B}
  {E : Va3FiniteGaloisBase D.targetPrime.localRing}
  {C : Va3GenericComponentComparison D E}

namespace Va3EffectiveGaloisComponentDescent
variable (I : Va3SourceIntegralComponent D E C) (A : E.SourceExtensionData)
  (K : I.BaseChangeCompatibility)
  (Q : Va3EffectiveGaloisComponentDescent (I.galoisComponentDescentDatum A K))
  (H : Va3TargetComponentStabilizerData D E C)
  (R : Va3TargetComponentCompactQuotientData I A K Q H)

/-- Retain the actual finite étale stages from `F` and prove the finiteness
of their transition maps by cancellation over the separated finite target. -/
def Va3CompactQuotientProFinite.projectionPresentation
    (F : Va3CompactQuotientProFinite I A K Q H R) :
    ProEtale.FiniteTransitionProEtaleCoverData R.quotient.proj := by
  let P := Classical.choose F.finitePresentation
  have hP := Classical.choose_spec F.finitePresentation
  refine { toVasiuProEtaleCoverData := P, transition_finite := ?_ }
  intro i j h
  letI : IsFinite (P.tower.toBase i) := hP i
  letI : IsFinite (P.tower.toBase j) := hP j
  haveI : IsFinite (P.tower.transition h ≫ P.tower.toBase i) := by
    rw [P.tower.transition_over h]
    infer_instance
  exact IsFinite.of_comp (P.tower.transition h) (P.tower.toBase i)

/-- The actual descended component, with its actual retained tower and EP,
is an all-level cover of the single finite compact quotient. -/
def compactQuotientAllLevelCover
    (F : Va3CompactQuotientProFinite I A K Q H R) :
    ICMGeometry.AllLevelCoverWithEP D.targetGenericShimuraVariety.testClass
      R.quotient.structMor where
  carrier := Q.descendedComponent.carrier
  proj := R.quotient.proj
  projPresentation := F.projectionPresentation I A K Q H R
  extensionProperty := by
    rw [R.projection_over]
    exact I.descendedComponent_extensionProperty A K Q

/-- The actual component-induced projection retains finite transition maps
through its explicit pullback and source isomorphism. -/
def componentInducedCompactQuotientProjectionPresentation
    (F : Va3CompactQuotientProFinite I A K Q H R) :
    ProEtale.FiniteTransitionProEtaleCoverData
      (Q.componentInducedCompactQuotientProjection I A K H R) := by
  let P := (F.projectionPresentation I A K Q H R).of_isPullback
    (IsPullback.of_hasPullback (compactQuotientFold H R) R.quotient.proj).flip
  exact P.ofIso (Q.componentInducedProjectionPullbackIso I A K H R)

/-- The genuine finite component-induced compact quotient has the actual
component-induced all-level cover with EP. No EP is asserted on the quotient. -/
def componentInducedCompactQuotientAllLevelCover
    (N : ICMGeometry.NormalFlatGenericClopenExtensionTheorem
      D.targetGenericShimuraVariety.testClass)
    (F : Va3CompactQuotientProFinite I A K Q H R) :
    ICMGeometry.AllLevelCoverWithEP D.targetGenericShimuraVariety.testClass
      (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism where
  carrier := (Q.componentInducedTargetModel I A K H).carrier
  proj := Q.componentInducedCompactQuotientProjection I A K H R
  projPresentation := Q.componentInducedCompactQuotientProjectionPresentation I A K H R F
  extensionProperty := by
    rw [Q.componentInducedCompactQuotientProjection_over I A K H R]
    exact Q.componentInducedTargetModel_extensionProperty I A K H N

/-- Once the actual finite quotient's generic identification is supplied,
the existing source-faithful finite-level predicate holds at that quotient.
This leaves the generic-identification problem explicit and does not identify
the all-level target normalization with a finite model. -/
theorem componentInducedCompactQuotientModel_isFiniteLevelOfICM
    (N : ICMGeometry.NormalFlatGenericClopenExtensionTheorem
      D.targetGenericShimuraVariety.testClass)
    (SFF : Va3SelectedSourceComponentFaithfulFlatness I)
    (F : Va3CompactQuotientProFinite I A K Q H R)
    (e : ICMGeometry.genericFibre
      (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism ≅
      D.targetGenericShimuraVariety.carrier)
    (he : e.hom ≫ D.targetGenericShimuraVariety.structureMorphism =
      ICMGeometry.genericFibreStruct
        (Q.componentInducedCompactQuotientModel I A K H R).structureMorphism) :
    B.IsFiniteLevelOfICM D.targetGroup D.targetFiniteAdelicLevel D.targetDatum
      (S.reflexField D.targetDatum) D.targetPrime
      (Q.componentInducedCompactQuotientModel I A K H R) := by
  refine ⟨⟨e, ?_⟩, ⟨Q.componentInducedCompactQuotientAllLevelCover I A K H R N F⟩⟩
  exact
    { smooth := Q.componentInducedCompactQuotientModel_smooth I A K H R
      surjective := Q.componentInducedCompactQuotientModel_surjective I A K H R SFF
      genericIso_over := he }

end Va3EffectiveGaloisComponentDescent
end VasiuICM
#print axioms VasiuICM.Va3EffectiveGaloisComponentDescent.compactQuotientAllLevelCover
#print axioms VasiuICM.Va3EffectiveGaloisComponentDescent.componentInducedCompactQuotientAllLevelCover
#print axioms VasiuICM.Va3EffectiveGaloisComponentDescent.componentInducedCompactQuotientModel_isFiniteLevelOfICM
