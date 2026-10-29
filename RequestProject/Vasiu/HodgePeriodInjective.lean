import RequestProject.Vasiu.StandardModularPeriodCoordinate

namespace VasiuICM.StandardModularPeriodCoordinate
open ModularCurveShimura StandardModularHodgePeriod

 theorem period_injective : Function.Injective period := by
  intro J K h
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  have hm : (J.1 : HodgeMatrix) = (K.1 : HodgeMatrix) :=
    (coordinateMatrix_period J).symm.trans
      ((congrArg coordinateMatrix h).trans (coordinateMatrix_period K))
  exact congrArg (fun M : HodgeMatrix => M i j) hm

end VasiuICM.StandardModularPeriodCoordinate
#print axioms VasiuICM.StandardModularPeriodCoordinate.period_injective
