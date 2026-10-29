import RequestProject.Vasiu.MarkedPeriodVariableChangeLatticeCongruence
import RequestProject.Vasiu.ResidualPeriodIntegerColumns

/-! Equality of the actual chosen classifiers produces the comparison, rather
than assuming a marked comparison. Both congruences use VK inverse * VJ. -/
noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass StandardModularEllipticLattice
open StandardModularFineLevelThreeScheme WeierstrassCurve

 theorem exists_variableChange_congruence_of_residualPeriodClassifyingMap_eq
    (J K : HodgeDomain) (g h : ResidualLevelThreeBasis)
    (he : residualPeriodClassifyingMap J g = residualPeriodClassifyingMap K h) :
    ∃ C : VariableChange ℂ,
      C • model J = model K ∧
      ∀ j : Fin 2,
        ((C.u : ℂ)*((residualIntegerMatrix g 0 j : ℂ)+
          (residualIntegerMatrix g 1 j : ℂ)*StandardModularHodgePeriod.period J)-
          ((residualIntegerMatrix h 0 j : ℂ)+
          (residualIntegerMatrix h 1 j : ℂ)*StandardModularHodgePeriod.period K))/3
          ∈ (periodPair K).lattice := by
  obtain ⟨VJ,x0,y0,x1,y1,hP,hQ,hp,hq,hVJ,hx0,hy0,hx1,hy1⟩ :=
    residualPeriodClassifyingMap_spec J g
  obtain ⟨VK,x0',y0',x1',y1',hP',hQ',hp',hq',hVK,hx0',hy0',hx1',hy1'⟩ :=
    residualPeriodClassifyingMap_spec K h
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
  refine ⟨C,hC,?_⟩
  intro j
  fin_cases j
  · exact thirdPeriod_variableChange_lattice_congruence J K C hC
      _ _ _ _ x0 y0 x0' y0' hP hP'
      (hp.trans (residualPeriodPoint_first_column J g))
      (hp'.trans (residualPeriodPoint_first_column K h)) hcx0 hcy0
  · exact thirdPeriod_variableChange_lattice_congruence J K C hC
      _ _ _ _ x1 y1 x1' y1' hQ hQ'
      (hq.trans (residualPeriodPoint_second_column J g))
      (hq'.trans (residualPeriodPoint_second_column K h)) hcx1 hcy1

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_variableChange_congruence_of_residualPeriodClassifyingMap_eq
