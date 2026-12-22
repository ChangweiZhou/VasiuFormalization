import RequestProject.Vasiu.MarkedPeriodVariableChangeLatticeCongruence

/-! Equality of the actual chosen classifiers produces the comparison, rather
than assuming a marked comparison. Both congruences use VK inverse * VJ. -/
noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass StandardModularEllipticLattice
open StandardModularFineLevelThreeScheme WeierstrassCurve

 theorem exists_variableChange_congruence_of_markedPeriodClassifyingMap_eq
    (J K : HodgeDomain)
    (he : markedPeriodClassifyingMap J = markedPeriodClassifyingMap K) :
    ∃ C : VariableChange ℂ,
      C • model J = model K ∧
      ((C.u : ℂ)-1)/3 ∈ (periodPair K).lattice ∧
      ((C.u : ℂ)*StandardModularHodgePeriod.period J-
        StandardModularHodgePeriod.period K)/3 ∈ (periodPair K).lattice := by
  obtain ⟨VJ,x0,y0,x1,y1,hP,hQ,hp,hq,hVJ,hx0,hy0,hx1,hy1⟩ :=
    markedPeriodClassifyingMap_spec J
  obtain ⟨VK,x0',y0',x1',y1',hP',hQ',hp',hq',hVK,hx0',hy0',hx1',hy1'⟩ :=
    markedPeriodClassifyingMap_spec K
  let C := VK⁻¹ * VJ
  have hC : C • model J = model K := by
    dsimp only [C]
    rw [mul_smul,hVJ,he,←hVK,inv_smul_smul]
  have hcx0 : variableChangeX C x0 = x0' := by
    dsimp only [C]
    rw [variableChangeX_mul,hx0,←hx0',variableChangeX_inv]
  have hcy0 : variableChangeY C x0 y0 = y0' := by
    dsimp only [C]
    rw [variableChangeY_mul,hx0,hy0]
    exact (congrArg₂ (variableChangeY VK⁻¹) hx0'.symm hy0'.symm).trans
      (variableChangeY_inv VK x0' y0')
  have hcx1 : variableChangeX C x1 = x1' := by
    dsimp only [C]
    rw [variableChangeX_mul,hx1,he,←hx1',variableChangeX_inv]
  have hcy1 : variableChangeY C x1 y1 = y1' := by
    dsimp only [C]
    rw [variableChangeY_mul,hx1,hy1,he,←hx1',←hy1',variableChangeY_inv]
  refine ⟨C,hC,?_,?_⟩
  · have h := thirdPeriod_variableChange_lattice_congruence J K C hC
      1 0 1 0 x0 y0 x0' y0' hP hP' hp hp' hcx0 hcy0
    simpa only [Int.cast_one,Int.cast_zero,zero_mul,add_zero,mul_one] using! h
  · have h := thirdPeriod_variableChange_lattice_congruence J K C hC
      0 1 0 1 x1 y1 x1' y1' hQ hQ' hq hq' hcx1 hcy1
    simpa only [Int.cast_one,Int.cast_zero,one_mul,zero_add] using! h

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_variableChange_congruence_of_markedPeriodClassifyingMap_eq
