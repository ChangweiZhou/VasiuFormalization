import RequestProject.Verified.EtaleFaithfullyFlatDescent
import RequestProject.Conditional.CompletedLocalBase
import RequestProject.Conditional.SourceDerivedCompletedLocalTheorem

/-!
# Comparison of a local branch with its completed selected branch

This file gives the geometric comparison interface between an original local
branch and the selected factor after completed faithfully-flat base change.  The
interface stores only the comparison isomorphism, never an étaleness or
finiteness conclusion.
-/

namespace VasiuICM.Conditional

open VasiuICM.Verified
open RawCompletedTwoGroupStageSystem

noncomputable section

universe u₀ u uE v uGroup uStage uFactor

/-- **Completed-branch comparison from the completed-local construction in the
source.**  It identifies completed base change of the original local branch
with the selected completed factor.  This is geometric construction data, not
an étaleness assertion. -/
structure CompletedSelectedBranchComparison
    (R₀ : Type u₀) (R : Type u) (E₀ : Type uE) (Ê : Type*)
    [CommRing R₀] [CommRing R] [CommRing E₀] [CommRing Ê]
    [Algebra R₀ R] [Algebra R₀ E₀] [Algebra R Ê] where
  /-- The completed branch is the scalar extension of the original branch. -/
  comparison : TensorProduct R₀ R E₀ ≃ₐ[R] Ê

/-- **Formal-étale descent from the completed selected branch to the original
local branch.**  This transports formal étaleness through the completed branch
comparison and descends it faithfully flatly, with no finite-presentation
hypothesis on the local branch. -/
theorem formallyEtale_of_completed_branch
    {R₀ : Type u₀} {R : Type u} {E₀ : Type uE} {Ê : Type*} {V : Type v}
    [CommRing R₀] [CommRing R] [CommRing E₀] [CommRing Ê] [CommRing V]
    [Algebra R₀ E₀] [Algebra R Ê]
    (P : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{u₀, uE, u})
    (Dbase : GSTCompletedLocalBaseData R₀ R V)
    (C : letI : Algebra R₀ R := Dbase.baseMap.toAlgebra
      CompletedSelectedBranchComparison R₀ R E₀ Ê)
    (hÊ : Algebra.FormallyEtale R Ê) :
    Algebra.FormallyEtale R₀ E₀ := by
  letI : Algebra R₀ R := Dbase.baseMap.toAlgebra
  have hTensor : Algebra.FormallyEtale R (TensorProduct R₀ R E₀) :=
    Algebra.FormallyEtale.of_equiv C.comparison.symm
  exact Algebra.FormallyEtale.of_tensorProduct_of_faithfullyFlat P
    Dbase.baseMap_faithfullyFlat hTensor

/-- **Adapter from an original local cover branch to the raw completed tower in
the source.**  It contains exactly the final completed-factor comparison and no
étaleness, quadratic, parity, or first-bad-stage conclusion. -/
structure CompletedLocalCoverAdapter
    {R₀ : Type u₀} {R : Type u} {V : Type v}
    [CommRing R₀] [CommRing R] [CommRing V]
    (Dbase : GSTCompletedLocalBaseData R₀ R V)
    (E₀ : Type uE) [CommRing E₀] [Algebra R₀ E₀]
    [IsLocalRing R] [HenselianLocalRing R] [Algebra R V] [IsLocalRing V]
    (T : RawCompletedTwoGroupStageSystem.{u, v, uGroup, uStage, uFactor} R V) where
  /-- The final selected completed factor is completed base change of `E₀`. -/
  finalComparison :
    letI : Algebra R₀ R := Dbase.baseMap.toAlgebra
    letI := T.stageCommRing T.length
    letI := T.stageAlgebra T.length
    let Pstage := T.stageDecomposition T.length
    letI := Pstage.factor_commRing
      (selectedFactorIndex (P := Pstage) (T.stageSection T.length))
    letI := Pstage.factor_algebra
      (selectedFactorIndex (P := Pstage) (T.stageSection T.length))
    CompletedSelectedBranchComparison R₀ R E₀ (T.SelectedCompletedStage T.length)

/-- **Actual uncompleted local-cover theorem from the source's completed
first-bad-stage argument.**  The completed theorem is invoked once and its final
selected-factor conclusion is descended faithfully flatly; no quadratic or
parity argument is repeated here. -/
theorem sectioned_finite_twoGroup_localCover_isFormallyEtale
    {V : Type v} {R₀ : Type u₀} {R : Type u} {E₀ : Type uE}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing R₀] [CommRing R] [CommRing E₀] [Algebra R₀ E₀]
    [IsDomain R] [IsLocalRing R] [HenselianLocalRing R]
    [UniqueFactorizationMonoid R] [Algebra R V] [IsLocalRing V]
    (Pdesc : Algebra.FaithfullyFlatFormallyEtaleDescentPackage.{u₀, uE, u})
    (Dbase : GSTCompletedLocalBaseData R₀ R V)
    (T : RawCompletedTwoGroupStageSystem.{u, v, uGroup, uStage, uFactor} R V)
    (C : CompletedLocalCoverAdapter Dbase E₀ T)
    (Dall : ∀ i, i < T.length → RelativeAdjacentStandardData T i)
    (H : StrictHenselianEtaleLocalTrivialityPackage.{u, uFactor} R)
    (D : CompletedTowerQuadraticBaseData V R)
    (hTwoR : IsUnit (2 : R))
    (Linv : LocalizationTameInvariantPackage.{uStage, uStage, uGroup})
    (Ftame : TameFiniteEtaleInvariantPackage.{u, uStage, uGroup})
    (Lprod : ∀ i,
      letI := T.stageCommRing i
      letI := T.stageAlgebra i
      let Pstage := T.stageDecomposition i
      letI := Pstage.indexFintype
      letI := fun j => Pstage.factor_commRing j
      letI := fun j => Pstage.factor_algebra j
      FiniteProductLocalizationPackage R Pstage.Index Pstage.Factor D.uniformizer)
    (Eprod : ∀ i,
      letI := T.stageCommRing i
      letI := T.stageAlgebra i
      let Pstage := T.stageDecomposition i
      letI := Pstage.indexFintype
      letI := fun j => Pstage.factor_commRing j
      letI := fun j => Pstage.factor_algebra j
      letI := fun j =>
        (Localization.awayMap (algebraMap R (Pstage.Factor j)) D.uniformizer).toAlgebra
      FiniteProductEtaleFactorPackage (Localization.Away D.uniformizer) Pstage.Index
        (fun j => Localization.Away
          (algebraMap R (Pstage.Factor j) D.uniformizer)))
    (hFinalRaw :
      letI := T.stageCommRing T.length
      letI := T.stageAlgebra T.length
      EtaleAwayFromUniformizer R (T.SemilocalStage T.length) D.uniformizer) :
    Algebra.FormallyEtale R₀ E₀ := by
  have hCompleted := sectioned_finite_twoGroup_completedCover_isEtale_actual
    T Dall H D hTwoR Linv Ftame Lprod Eprod hFinalRaw
  letI := T.stageCommRing T.length
  letI := T.stageAlgebra T.length
  let Pstage := T.stageDecomposition T.length
  letI := Pstage.factor_commRing
    (selectedFactorIndex (P := Pstage) (T.stageSection T.length))
  letI := Pstage.factor_algebra
    (selectedFactorIndex (P := Pstage) (T.stageSection T.length))
  exact formallyEtale_of_completed_branch Pdesc Dbase C.finalComparison hCompleted.formallyEtale

namespace Historical

/-- **Historical strong local-ring conclusion.**  Unlike the preferred theorem,
this compatibility result explicitly assumes finite presentation of the local
branch, which is exactly the additional input needed to assemble `Algebra.Etale`. -/
theorem sectioned_finite_twoGroup_localCover_isEtale
    {R₀ E₀ : Type*} [CommRing R₀] [CommRing E₀] [Algebra R₀ E₀]
    [Algebra.FinitePresentation R₀ E₀]
    (h : Algebra.FormallyEtale R₀ E₀) : Algebra.Etale R₀ E₀ :=
  ⟨h, inferInstance⟩

end Historical

end

end VasiuICM.Conditional
