import RequestProject.Vasiu.OriginalAffineCokernelVanishing
import RequestProject.Vasiu.IdealDivisorModuleMap
import RequestProject.Vasiu.IdealSheafModuleFrames

/-! # Principal-parts sections vanish where the original ideal is the unit ideal -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry nonZeroDivisors

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

theorem principalParts_section_eq_zero_of_ideal_eq_top (U : X.affineOpens)
    (hI : I.ideal U = ⊤) (z : Γ(cokernel I.unitToDualModules, U.1)) : z = 0 := by
  have heq : I.ideal U = Ideal.span {(1 : Γ(X, U.1))} := by
    rw [hI, Ideal.span_singleton_one]
  let ξ := I.regularEquationSection U 1 heq
  have hξ : Scheme.Modules.IsFrameOn ξ U.1 :=
    I.isFrameOn_regularEquationSection U (one_mem _) heq
  let η := Scheme.Modules.dualFrame ξ hξ
  have hη : Scheme.Modules.IsFrameOn η U.1 := Scheme.Modules.isFrameOn_dualFrame ξ hξ
  have hcan : Scheme.Modules.Hom.app I.unitToDualModules U.1 (1 : Γ(X, U.1)) = η := by
    rw [I.unitToDualModules_app_one_dualFrame ξ hξ]
    rw [I.toModulesι_regularEquationSection U 1 heq]
    exact one_smul _ _
  exact VasiuICM.originalAffineCokernel_section_eq_zero_of_frame_image
    I.unitToDualModules U η hη hcan z

end AlgebraicGeometry.Scheme.IdealSheafData

#print axioms AlgebraicGeometry.Scheme.IdealSheafData.principalParts_section_eq_zero_of_ideal_eq_top
