import RequestProject.Vasiu.OriginalPrescribedDrinfeldLimitFlatSurjective
import RequestProject.Conditional.FiniteTransitionProEtaleCover

/-! The SAME original prescribed divisibility tower has its actual Spec-colimit
as a pro-étale cover. Stages, transitions, apex and projections are retained.
This concerns precisely three-divisible invertible integer levels, NOT an
identification with compact-open levels, full prime-to-p action or healthy EP. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

def originalPrescribedDrinfeldProEtaleRealization :
    ProEtale.ProEtaleRealization (originalPrescribedFiniteEtaleTower R) where
  cone := originalPrescribedDrinfeldOverLimitCone R
  isLimit := originalPrescribedDrinfeldOverLimitCone_isLimit R
  cover_surjective := originalPrescribedDrinfeldLimitBase_surjective R
  cover_flat := originalPrescribedDrinfeldLimitBase_flat R

@[simp] theorem originalPrescribedDrinfeldProEtaleRealization_structure :
    (originalPrescribedDrinfeldProEtaleRealization R).structureMorphism =
      originalPrescribedDrinfeldLimitBase R := rfl

@[simp] theorem originalPrescribedDrinfeldProEtaleRealization_projection (r : ThreeDivisibleUnitDrinfeldLevel R) :
    (originalPrescribedDrinfeldProEtaleRealization R).proj r =
      originalPrescribedDrinfeldLimitProjection R r := rfl

def originalPrescribedDrinfeldFiniteTransitionProEtaleCover :
    ProEtale.FiniteTransitionProEtaleCoverData (originalPrescribedDrinfeldLimitBase R) where
  tower := originalPrescribedFiniteEtaleTower R
  realization := originalPrescribedDrinfeldProEtaleRealization R
  iso := Iso.refl (originalPrescribedDrinfeldLimitScheme R)
  iso_hom_structureMorphism := Category.id_comp _
  transition_finite := originalPrescribedFiniteEtaleTower_transition_finite R

theorem originalPrescribedDrinfeldLimitBase_isVasiuProEtaleCover :
    ProEtale.IsVasiuProEtaleCover (originalPrescribedDrinfeldLimitBase R) :=
  (originalPrescribedDrinfeldFiniteTransitionProEtaleCover R).proEtale

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldProEtaleRealization
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldProEtaleRealization_projection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldFiniteTransitionProEtaleCover
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldLimitBase_isVasiuProEtaleCover
