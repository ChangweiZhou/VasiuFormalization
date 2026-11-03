import RequestProject.Vasiu.FiniteStageLocalDimension

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (i : ThreeDivisibleUnitDrinfeldLevel R)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) [Q.IsPrime]

theorem finiteStageLocal_dimension_le_two (h3 : IsUnit (3 : R)) :
    ringKrullDim (Localization.AtPrime Q) ≤ 2 := by
  let q := finiteStageCoefficientPrime R i Q
  let r := coefficientParameterPrime R q
  have hR : ringKrullDim R ≤ 1 :=
    (Ring.krullDimLE_iff).mp (inferInstance : Ring.KrullDimLE 1 R)
  calc
    ringKrullDim (Localization.AtPrime Q) = ringKrullDim (CoefficientParameterLocalRing R q) :=
      finiteStageLocal_dimension_eq_parameter R i Q h3
    _ = (r.height : WithBot ℕ∞) :=
      IsLocalization.AtPrime.ringKrullDim_eq_height r (CoefficientParameterLocalRing R q)
    _ ≤ ringKrullDim (Polynomial R) := Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
    _ = ringKrullDim R + 1 := Polynomial.ringKrullDim_of_isNoetherianRing
    _ ≤ (1 : WithBot ℕ∞) + 1 := add_le_add hR le_rfl
    _ = 2 := by norm_num

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.finiteStageLocal_dimension_le_two
