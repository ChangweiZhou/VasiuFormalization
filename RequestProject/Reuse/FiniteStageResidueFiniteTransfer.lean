import RequestProject.Reuse.UnramifiedLocalResidueFinite
import RequestProject.Vasiu.FiniteStagePrimeLocalProperties
import RequestProject.Vasiu.OriginalCoefficientPolynomialLocalTowers

noncomputable section
namespace VasiuICM
open IsLocalRing StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) [Q.IsPrime]

/-- Residue finiteness transfers through the two actual essentially finite-type unramified local maps. -/
theorem finiteStage_residue_finite_of_parameter (h3 : IsUnit (3 : R))
    [Finite (ResidueField (CoefficientParameterLocalRing R (finiteStageCoefficientPrime R i Q)))] :
    Finite (ResidueField (Localization.AtPrime Q)) := by
  let q := finiteStageCoefficientPrime R i Q
  let P := CoefficientParameterLocalRing R q
  let A := Localization.AtPrime q
  letI : Algebra.EssFiniteType P A := coefficientParameterLocal_essFiniteType R q h3
  letI : Algebra.FormallyUnramified P A := coefficientParameterLocal_formallyUnramified R q h3
  letI : IsLocalHom (algebraMap P A) := coefficientParameterLocal_isLocalHom R q
  letI : Finite (ResidueField A) := unramifiedLocal_residue_finite P A
  letI := finiteStageCoefficientLocal_essFiniteType R i Q
  letI := finiteStageCoefficientLocal_formallyUnramified R i Q
  letI : IsLocalHom (algebraMap (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q)) :=
    finiteStageCoefficientLocal_isLocalHom R i Q
  exact unramifiedLocal_residue_finite (FiniteStageCoefficientLocalRing R i Q) (Localization.AtPrime Q)
end VasiuICM
#print axioms VasiuICM.finiteStage_residue_finite_of_parameter
