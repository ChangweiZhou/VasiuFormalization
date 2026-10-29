import RequestProject.Vasiu.ResidualPeriodClassifierHodgeFaithfulness
import RequestProject.Vasiu.IntegralPrincipalThreeRightCorrection

/-! Literal quotient relation for normalized integral adelic representatives.
The right correction is produced from the exact principal reduction kernel. -/
noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularFullLevelReduction
open StandardModularRationalHodgeStabilizer StandardModularHodgePeriod

 def normalizedIntegralPeriodPair (J : HodgeDomain)
    (k : generalLinearTwoMatrixIntegralSubgroup) : ComplexUniformizationPairs :=
  (J,(GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
    (A := RationalFiniteAdeleRing)).symm k.val)

 theorem normalizedIntegralPeriodPair_rel_of_classifier_eq
    (J K : HodgeDomain) (k l : generalLinearTwoMatrixIntegralSubgroup)
    (he : residualPeriodClassifyingMap J (integralMatrixModThree k) =
      residualPeriodClassifyingMap K (integralMatrixModThree l)) :
    ComplexUniformizationRel (generalLinearTwoFiniteAdelePrincipalLevel 3)
      (normalizedIntegralPeriodPair J k) (normalizedIntegralPeriodPair K l) := by
  obtain ⟨A,hred,hact⟩ := exists_integral_hodge_action_of_residual_classifier_eq
    J K (integralMatrixModThree k) (integralMatrixModThree l) he
  let e := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
    (A := RationalFiniteAdeleRing)
  let q := integralMatrixPoint A
  let a : generalLinearTwoMatrixIntegralSubgroup :=
    ⟨e (rationalToFiniteAdeles q),integralMatrixPoint_mem_fullLevel A⟩
  have ha : a.val = Matrix.GeneralLinearGroup.map (Int.castRingHom RationalFiniteAdeleRing) A := by
    change e (rationalToFiniteAdeles (integralMatrixPoint A)) = _
    rw [rationalToFiniteAdeles_matrix]
    simp only [integralMatrixPoint,MulEquiv.apply_symm_apply]
    apply Units.ext
    apply Matrix.ext
    intro i j
    change algebraMap ℚ RationalFiniteAdeleRing (A.val i j : ℚ) =
      (A.val i j : RationalFiniteAdeleRing)
    exact map_intCast (algebraMap ℚ RationalFiniteAdeleRing) _
  have hra := integralMatrixModThree_of_integer A a ha
  obtain ⟨u,hu⟩ := integralPrincipalThree_right_correction a k l (hra.symm ▸ hred)
  let v : generalLinearTwoFiniteAdelePrincipalLevel 3 := ⟨e.symm u.val,by
    change e (e.symm u.val) ∈ generalLinearTwoMatrixPrincipalLevel 3
    rw [e.apply_symm_apply]
    exact u.property⟩
  refine ⟨q,v,?_,?_⟩
  · exact (congrArg Subtype.val hact).symm
  · apply e.injective
    change e (e.symm l.val) = e (rationalToFiniteAdeles q * e.symm k.val * e.symm u.val)
    rw [map_mul,map_mul,e.apply_symm_apply,e.apply_symm_apply,e.apply_symm_apply]
    exact hu

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.normalizedIntegralPeriodPair_rel_of_classifier_eq
