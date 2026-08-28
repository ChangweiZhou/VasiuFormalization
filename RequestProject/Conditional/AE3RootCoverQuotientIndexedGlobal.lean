import RequestProject.Conditional.AE3RepresentedRootCoverQuotientDescent
import RequestProject.Conditional.AE3QuotientIndexedGlobalAmalgamation

/-!
# Root-cover input for quotient-indexed corrected AE.3 global amalgamation

This module connects the checked root-cover reduced two-chart effectivity
constructor to the quotient-indexed global corrected-AE.3 endpoint.
-/

namespace VasiuICM

universe u

namespace AE3RepresentedComponentPiClosure

open scoped TensorProduct PiLocalizationBase
open PiLocalizationBase PiLocalizedAE3Group QuotientBaseGeometry
  ComponentAE3Groups OverlapAE3Groups
open H0PrimeRootBigCell

variable (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable (pi : O) (hpi : Irreducible pi)
variable (R0 : Type u) [CommRing R0] [Algebra O R0]
variable (R : Type u) [CommRing R] [Algebra O R] [Algebra R0 R]
variable [IsScalarTower O R0 R] [IsReduced R] [IsNoetherianRing R]
variable [Module.FaithfullyFlat O R] [IsLocalRing R]
variable (M0 : Type u) [AddCommGroup M0] [Module R0 M0]
variable (G : PiLocalizedAE3Group.FreeSourceData O pi R0 M0)
variable (Chart : Type u)
variable (I : ComponentIdealFamily R Chart)

/-- Root-cover reduced quotient-indexed Vasiu endpoint.  The effectivity
package is not a hypothesis: it is constructed from the source certificate,
root-cover component closures, represented reduced SGA 3 big-cell data,
`ReducedBigCellIdentifications`, and the nilpotent-thickening theorem. -/
theorem vasiu_corrected_AE3_reductive_closure_of_reducedRootCover
    [IsNoetherianRing (R0PiLocalization O pi R0)]
    (source : Certificate O pi R0 M0 G)
    {p s : ℕ} (covers : RootCoverFamily O pi hpi R0 R M0 G Chart I p s)
    (left right : Chart)
    (exhaustive : ∀ k : Chart, k = left ∨ k = right)
    {primeBound rootBound : ℕ}
    (rootData : AE3NormalizedRootRecoveryData primeBound rootBound
      (ReducedOverlapRing R Chart I left right) G.Index)
    (bigCell : SGA3RepresentedBigCellData rootData)
    (ids : ReducedBigCellIdentifications O pi hpi R0 R M0 G Chart I
      (rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers)
      rootData bigCell)
    (thickening :
      NilpotentThickeningRecoveryTheorem O pi R0 R M0 Chart I
        G.toSourceData
        (toComponentClosureData O pi hpi R0 R M0 G Chart I
          (rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers))
        (commonAmbientData O pi hpi R0 R M0 G Chart I
          (rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers)
          left right))
    (S :
      let h := rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers
      let D :=
        reducedTwoChartDiagramOfRootCoverFamilyIdentifications
          O pi hpi R0 R M0 G Chart I source covers left right exhaustive
          rootData bigCell ids thickening
      let E :=
        quotientIndexedAffineGroupDescentEffectivityOfReducedRootCoverFamilyIdentifications
          O pi hpi R0 R M0 G Chart I source covers left right exhaustive
          rootData bigCell ids thickening
      CorrectedAE3Global.QuotientIndexedReduced.QuotientIndexedCoverDescentTheorems
        O pi hpi R0 R M0 G Chart I h D E)
    (B :
      let h := rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers
      let D :=
        reducedTwoChartDiagramOfRootCoverFamilyIdentifications
          O pi hpi R0 R M0 G Chart I source covers left right exhaustive
          rootData bigCell ids thickening
      let E :=
        quotientIndexedAffineGroupDescentEffectivityOfReducedRootCoverFamilyIdentifications
          O pi hpi R0 R M0 G Chart I source covers left right exhaustive
          rootData bigCell ids thickening
      CorrectedAE3Global.QuotientIndexedReduced.StrictHenselianDescentBoundary
        O pi R0 R M0 G
        (CorrectedAE3Global.QuotientIndexedReduced.H_RPrime
          O pi hpi R0 R M0 G Chart I h D E)
        S.GlobalIsReductiveAffineGroup)
    (sourceExtension : StrictHenselianSourceExtension R0 R)
    (strictLayer : StrictHenselianRLayer R) :
    let h := rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers
    let D :=
      reducedTwoChartDiagramOfRootCoverFamilyIdentifications
        O pi hpi R0 R M0 G Chart I source covers left right exhaustive
        rootData bigCell ids thickening
    let E :=
      quotientIndexedAffineGroupDescentEffectivityOfReducedRootCoverFamilyIdentifications
        O pi hpi R0 R M0 G Chart I source covers left right exhaustive
        rootData bigCell ids thickening
    CorrectedAE3Global.QuotientIndexedReduced.CorrectedGlobalConclusion
      O pi hpi R0 R M0 G Chart I h D E S B := by
  let h := rootCoverHopfClosures O pi hpi R0 R M0 G Chart I source covers
  let D :=
    reducedTwoChartDiagramOfRootCoverFamilyIdentifications
      O pi hpi R0 R M0 G Chart I source covers left right exhaustive
      rootData bigCell ids thickening
  let E :=
    quotientIndexedAffineGroupDescentEffectivityOfReducedRootCoverFamilyIdentifications
      O pi hpi R0 R M0 G Chart I source covers left right exhaustive
      rootData bigCell ids thickening
  exact
    CorrectedAE3Global.QuotientIndexedReduced.vasiu_corrected_AE3_reductive_closure_quotientIndexed
      O pi hpi R0 R M0 G Chart I h D E S B sourceExtension strictLayer

end AE3RepresentedComponentPiClosure

end VasiuICM

#print axioms VasiuICM.AE3RepresentedComponentPiClosure.vasiu_corrected_AE3_reductive_closure_of_reducedRootCover
