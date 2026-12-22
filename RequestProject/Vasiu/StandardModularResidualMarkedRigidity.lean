import RequestProject.Vasiu.StandardModularPeriodVariableChangeRigidity

namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass
open StandardModularFullLevelReduction StandardModularRationalHodgeStabilizer
open StandardModularHodgePeriod StandardModularFineLevelThreeScheme WeierstrassCurve
open StandardModularEllipticLattice
noncomputable section

theorem residualPeriodPoint_basis_ext (J : HodgeDomain) (g h : ResidualLevelThreeBasis)
    (h0 : residualPeriodPoint J g (1,0) = residualPeriodPoint J h (1,0))
    (h1 : residualPeriodPoint J g (0,1) = residualPeriodPoint J h (0,1)) : g = h := by
  have he0 : residualBasisChange g (1,0) = residualBasisChange h (1,0) :=
    (periodThreeTorsionEquiv J).injective (Subtype.ext h0)
  have he1 : residualBasisChange g (0,1) = residualBasisChange h (0,1) :=
    (periodThreeTorsionEquiv J).injective (Subtype.ext h1)
  simp only [residualBasisChange_apply, mul_one, mul_zero, add_zero, zero_add] at he0 he1
  apply Units.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact congrArg Prod.fst he0
  · exact congrArg Prod.fst he1
  · exact congrArg Prod.snd he0
  · exact congrArg Prod.snd he1

theorem integral_transition_of_classifyingMap_eq (J K : HodgeDomain)
    (g h : ResidualLevelThreeBasis)
    (heq : residualPeriodClassifyingMap J g = residualPeriodClassifyingMap K h) :
    ∃ z : IntegralMatrixGL2,
      K = rationalConjugateHodgePoint (integralMatrixPoint z) J ∧
      g = Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) (integralAdjugate z) * h := by
  obtain ⟨U,x0,y0,x1,y1,hP,hQ,hp,hq,hU,hu0,hu1,hu2,hu3⟩ :=
    residualPeriodClassifyingMap_spec J g
  obtain ⟨V,x0',y0',x1',y1',hP',hQ',hp',hq',hV,hv0,hv1,hv2,hv3⟩ :=
    residualPeriodClassifyingMap_spec K h
  rw [← heq] at hV hv2 hv3
  let C := U⁻¹ * V
  have hC : C • model K = model J := by
    change (U⁻¹ * V) • model K = model J
    rw [mul_smul, hV, ← hU]
    exact inv_smul_smul U (model J)
  have hc0 : variableChangeX C x0' = x0 := by
    rw [variableChangeX_mul, hv0, ← hu0, variableChangeX_inv]
  have hc1 : variableChangeY C x0' y0' = y0 := by
    rw [variableChangeY_mul, hv0, hv1]
    calc
      _ = variableChangeY U⁻¹ (variableChangeX U x0) (variableChangeY U x0 y0) := by rw [hu0, hu1]
      _ = y0 := variableChangeY_inv U x0 y0
  have hc2 : variableChangeX C x1' = x1 := by
    rw [variableChangeX_mul, hv2, ← hu2, variableChangeX_inv]
  have hc3 : variableChangeY C x1' y1' = y1 := by
    rw [variableChangeY_mul, hv2, hv3, ← hu2, ← hu3, variableChangeY_inv]
  obtain ⟨z,hK,hpoints⟩ := integralMatrix_of_periodVariableChange C hC
  refine ⟨z,hK, residualPeriodPoint_basis_ext J g _ ?_ ?_⟩
  · obtain ⟨hR,hr⟩ := hpoints
      (residualBasisChange h (1,0)).1.val (residualBasisChange h (1,0)).2.val x0' y0' hP' hp'
    rw [← residual_adjugate_formula J z h (1,0)] at hr
    have he : Affine.Point.some _ _ hR = Affine.Point.some _ _ hP := by
      rw [Affine.Point.some.injEq]
      exact ⟨hc0,hc1⟩
    exact hp.symm.trans (he.symm.trans hr)
  · obtain ⟨hR,hr⟩ := hpoints
      (residualBasisChange h (0,1)).1.val (residualBasisChange h (0,1)).2.val x1' y1' hQ' hq'
    rw [← residual_adjugate_formula J z h (0,1)] at hr
    have he : Affine.Point.some _ _ hR = Affine.Point.some _ _ hQ := by
      rw [Affine.Point.some.injEq]
      exact ⟨hc2,hc3⟩
    exact hq.symm.trans (he.symm.trans hr)

theorem integralHodgeAction_neg (z : IntegralMatrixGL2) (J : HodgeDomain) :
    rationalConjugateHodgePoint (integralMatrixPoint (-z)) J =
      rationalConjugateHodgePoint (integralMatrixPoint z) J := by
  have hn : integralMatrixToReals (-z) = -integralMatrixToReals z := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    simp [integralMatrixToReals, Matrix.GeneralLinearGroup.map]
  apply Subtype.ext
  change rationalToRealGL2 (integralMatrixPoint (-z)) * J.val *
      (rationalToRealGL2 (integralMatrixPoint (-z)))⁻¹ =
    rationalToRealGL2 (integralMatrixPoint z) * J.val *
      (rationalToRealGL2 (integralMatrixPoint z))⁻¹
  rw [rationalToRealGL2_integralMatrixPoint, rationalToRealGL2_integralMatrixPoint, hn]
  simp

theorem integralHodgeAction_inverse_adjugate (z : IntegralMatrixGL2) (J : HodgeDomain) :
    rationalConjugateHodgePoint (integralMatrixPoint ((integralAdjugate z)⁻¹)) J =
      rationalConjugateHodgePoint (integralMatrixPoint z) J := by
  have hu : IsUnit z.val.det := (Matrix.GeneralLinearGroup.det z).isUnit
  rcases Int.isUnit_iff.mp hu with hp | hn
  · have hz : integralAdjugate z * z = 1 := by
      apply Units.ext
      change z.val.adjugate * z.val = 1
      rw [Matrix.adjugate_mul, hp, one_smul]
    have he : (integralAdjugate z)⁻¹ = z := by
      calc
        _ = (integralAdjugate z)⁻¹ * (integralAdjugate z * z) := by rw [hz, mul_one]
        _ = z := by group
    rw [he]
  · have hz : integralAdjugate z * z = -1 := by
      apply Units.ext
      change z.val.adjugate * z.val = -1
      rw [Matrix.adjugate_mul, hn, neg_one_smul]
    have he : (integralAdjugate z)⁻¹ = z * (-1) := by
      calc
        _ = (integralAdjugate z)⁻¹ * ((integralAdjugate z * z) * (-1)) := by rw [hz]; simp
        _ = z * (-1) := by group
    rw [he, mul_neg_one, integralHodgeAction_neg]

theorem simultaneous_integral_transition_of_classifyingMap_eq (J K : HodgeDomain)
    (g h : ResidualLevelThreeBasis)
    (heq : residualPeriodClassifyingMap J g = residualPeriodClassifyingMap K h) :
    ∃ z : IntegralMatrixGL2,
      K = rationalConjugateHodgePoint (integralMatrixPoint z) J ∧
      h = Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) z * g := by
  obtain ⟨z,hK,hg⟩ := integral_transition_of_classifyingMap_eq J K g h heq
  refine ⟨(integralAdjugate z)⁻¹, hK.trans (integralHodgeAction_inverse_adjugate z J).symm, ?_⟩
  rw [map_inv, hg]
  group

end
end VasiuICM.StandardModularPeriodUniformization

