import RequestProject.Vasiu.ActualLocalizedRefinedHomFamily
import RequestProject.Reuse.GenericFixedOperationReadbacks

/-! The original three operations descend at one genuine localized refinement.
Compatibility is produced, not assumed; no group laws enter this endpoint. -/
set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
open StandardModularUniversalProjectiveCurve AbelianSchemeCore
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (s : actualStageRing R i) (j : Under i) (k : Under j.right)
local instance localizedOperationsFullAlgebra :
    Algebra (actualLocalizedLaterRing R i s j k) (actualLocalizedFullRing R i s) :=
  actualLocalizedLaterFullAlgebra R i s j k
variable (A : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s))))
  {X : Scheme} (p : X ⟶ Spec (.of (actualLocalizedLaterRing R i s j k)))
  (e : pullback p (actualLocalizedFullProjection R i s j k) ≅ A.carrier)
  (he : e.inv ≫ pullback.snd _ _ = A.hom)

theorem exists_actualLocalized_compatibleOperations
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation p] :
    ∃ l : Under k.right,
      Nonempty (GenericCompatibleOperations.CompatibleOperations A
        (pullback.snd p (actualLocalizedRefinedProjection R i s j k l))
        (actualLocalizedFullToRefined R i s j k l)
        (GenericFixedOperationReadbacks.originalToStage p
          (actualLocalizedRefinedProjection R i s j k l) A e
          (actualLocalizedFullToRefined R i s j k l)
          (actualLocalizedFullToRefined_projection R i s j k l))
        (GenericFixedOperationReadbacks.originalToStage_over p
          (actualLocalizedRefinedProjection R i s j k l) A e he
          (actualLocalizedFullToRefined R i s j k l)
          (actualLocalizedFullToRefined_projection R i s j k l))) := by
  obtain ⟨l,aE,hread,hover⟩ := exists_actualLocalized_refined_morphism_family R i s j k
    (originalOperationSource p) (originalOperationStructure p) p
    (originalOperationToFixedModel A p e he) (originalOperationToFixedModel_over A p e he)
  refine ⟨l,?_⟩
  exact GenericFixedOperationReadbacks.exists_compatibleOperations_of_fixed_maps p
    (actualLocalizedRefinedProjection R i s j k l) A e he
    (actualLocalizedFullToRefined R i s j k l)
    (actualLocalizedFullToRefined_projection R i s j k l) aE hover hread

end VasiuICM
#print axioms VasiuICM.exists_actualLocalized_compatibleOperations
