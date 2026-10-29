import RequestProject.Vasiu.UniversalPrescribedLimitFlat
import RequestProject.Vasiu.UniversalPrescribedLimitSurjective
import RequestProject.Conditional.FiniteTransitionProEtaleCover

/-! The actual prescribed-three-power inverse limit is an actual pro-étale
cover of its coefficient base. Its apex is the literal constructed Spec of
the ring colimit; its limit law, flatness, surjectivity, and finite transitions
are produced theorems. This is not a full prime-to-p action/quotient system,
a generic Shimura identification, or a healthy-regular extension theorem. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

def prescribedThreePowerProEtaleRealization :
    ProEtale.ProEtaleRealization (prescribedFiniteEtaleTower R) where
  cone := prescribedThreePowerOverLimitCone R
  isLimit := prescribedThreePowerOverLimitCone_isLimit R
  cover_surjective := prescribedThreePowerLimitBase_surjective R
  cover_flat := prescribedThreePowerLimitBase_flat R

@[simp] theorem prescribedThreePowerProEtaleRealization_structure :
    (prescribedThreePowerProEtaleRealization R).structureMorphism =
      prescribedThreePowerLimitBase R := rfl

@[simp] theorem prescribedThreePowerProEtaleRealization_projection (r : ℕ) :
    (prescribedThreePowerProEtaleRealization R).proj r =
      prescribedThreePowerLimitProjection R r := rfl

def prescribedThreePowerFiniteTransitionProEtaleCover :
    ProEtale.FiniteTransitionProEtaleCoverData (prescribedThreePowerLimitBase R) where
  tower := prescribedFiniteEtaleTower R
  realization := prescribedThreePowerProEtaleRealization R
  iso := Iso.refl (prescribedThreePowerLimitScheme R)
  iso_hom_structureMorphism := Category.id_comp _
  transition_finite := prescribedFiniteEtaleTower_transition_finite R

theorem prescribedThreePowerLimitBase_isVasiuProEtaleCover :
    ProEtale.IsVasiuProEtaleCover (prescribedThreePowerLimitBase R) :=
  (prescribedThreePowerFiniteTransitionProEtaleCover R).proEtale

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerProEtaleRealization
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerProEtaleRealization_projection
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerFiniteTransitionProEtaleCover
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerLimitBase_isVasiuProEtaleCover
