import RequestProject.Vasiu.StandardModularFieldClassifierUniqueness
import RequestProject.Vasiu.StandardModularPeriodCovariance
import RequestProject.Vasiu.StandardModularFineLevelThreeUniversalProperty

/-!
# Integral equivariance of the marked period classifying map

The exact curve-level covariance is consumed by marked field-classifier
uniqueness. The resulting equality is of rational algebra maps from the fixed
coordinate ring, not just of j-invariants. For an integral matrix z, the
residual marking changes by its adjugate reduced modulo three.

No quotient comparison or adelic reduction-kernel identification is assumed
or asserted here.
-/

namespace VasiuICM.StandardModularPeriodUniformization
open StandardModularFineLevelThreeScheme WeierstrassCurve
open ModularCurveShimura StandardModularPeriodWeierstrass
open StandardModularFullLevelReduction StandardModularRationalHodgeStabilizer
open StandardModularHodgePeriod
noncomputable section

/-- The actual adjugate integral matrix, which is invertible. -/
def integralAdjugate (z : IntegralMatrixGL2) : IntegralMatrixGL2 :=
  Matrix.GeneralLinearGroup.mk'' z.val.adjugate (by
    rw [Matrix.det_adjugate]
    exact (Matrix.GeneralLinearGroup.det z).isUnit.pow _)

theorem residual_adjugate_formula (J : HodgeDomain) (z : IntegralMatrixGL2)
    (g : ResidualLevelThreeBasis) (x : ZMod 3 × ZMod 3) :
    residualPeriodPoint J ((Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3))
      (integralAdjugate z))*g) x =
      thirdPeriodPoint J
        (z 1 1*(residualBasisChange g x).1.val-z 0 1*(residualBasisChange g x).2.val)
        (z 0 0*(residualBasisChange g x).2.val-z 1 0*(residualBasisChange g x).1.val) := by
  rw [residualPeriodPoint_mul]
  have h := residualPeriodPoint_integral J (integralAdjugate z)
    (residualBasisChange g x).1.val (residualBasisChange g x).2.val
  simpa [integralAdjugate, Matrix.adjugate_fin_two, sub_eq_add_neg, mul_comm, add_comm] using! h

theorem residualPeriodClassifyingMap_integral (z : IntegralMatrixGL2)
    (J : HodgeDomain) (g : ResidualLevelThreeBasis) :
    residualPeriodClassifyingMap (rationalConjugateHodgePoint (integralMatrixPoint z) J) g =
      residualPeriodClassifyingMap J
        ((Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) (integralAdjugate z))*g) := by
  let K := rationalConjugateHodgePoint (integralMatrixPoint z) J
  let g' := (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) (integralAdjugate z))*g
  obtain ⟨V,hV,hpoints⟩ := exists_integralPeriodVariableChange z J
  obtain ⟨U,x0,y0,x1,y1,hP,hQ,hp,hq,hU,hu0,hu1,hu2,hu3⟩ :=
    residualPeriodClassifyingMap_spec K g
  obtain ⟨U',x0',y0',x1',y1',hP',hQ',hp',hq',hU',hu0',hu1',hu2',hu3'⟩ :=
    residualPeriodClassifyingMap_spec J g'
  obtain ⟨hPnew,hpnew⟩ := hpoints
    (residualBasisChange g (1,0)).1.val (residualBasisChange g (1,0)).2.val x0 y0 hP hp
  obtain ⟨hQnew,hqnew⟩ := hpoints
    (residualBasisChange g (0,1)).1.val (residualBasisChange g (0,1)).2.val x1 y1 hQ hq
  have hpEq : Affine.Point.some _ _ hPnew = Affine.Point.some _ _ hP' :=
    hpnew.trans ((residual_adjugate_formula J z g (1,0)).symm.trans hp'.symm)
  have hqEq : Affine.Point.some _ _ hQnew = Affine.Point.some _ _ hQ' :=
    hqnew.trans ((residual_adjugate_formula J z g (0,1)).symm.trans hq'.symm)
  have hx0 : variableChangeX V x0 = x0' := by cases hpEq; rfl
  have hy0 : variableChangeY V x0 y0 = y0' := by cases hpEq; rfl
  have hx1 : variableChangeX V x1 = x1' := by cases hqEq; rfl
  have hy1 : variableChangeY V x1 y1 = y1' := by cases hqEq; rfl
  apply classifyingMap_unique _ _ hU hu0 hu1 hu2 hu3
    (V' := U'*V)
  · rw [mul_smul,hV]
    exact hU'
  · rw [variableChangeX_mul,hx0]
    exact hu0'
  · rw [variableChangeY_mul,hx0,hy0]
    exact hu1'
  · rw [variableChangeX_mul,hx1]
    exact hu2'
  · rw [variableChangeY_mul,hx1,hy1]
    exact hu3'

end
end VasiuICM.StandardModularPeriodUniformization
