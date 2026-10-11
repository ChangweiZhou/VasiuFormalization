import RequestProject.Vasiu.OriginalAffineFrameSectionQuotient
import RequestProject.Vasiu.IdealDivisorModuleMap
import RequestProject.Vasiu.IdealSheafModuleFrames

/-! # A regular ideal annihilates its actual affine principal parts -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry nonZeroDivisors

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

theorem principalParts_smul_eq_zero_of_regular_equation
    (U : X.affineOpens) {t : Γ(X, U.1)}
    (ht : t ∈ nonZeroDivisors Γ(X, U.1)) (hI : I.ideal U = Ideal.span {t})
    (a : Γ(X, U.1)) (ha : a ∈ I.ideal U)
    (z : Γ(cokernel I.unitToDualModules, U.1)) : a • z = 0 := by
  let ξ := I.regularEquationSection U t hI
  have hξ : Scheme.Modules.IsFrameOn ξ U.1 :=
    I.isFrameOn_regularEquationSection U ht hI
  let η := Scheme.Modules.dualFrame ξ hξ
  have hη : Scheme.Modules.IsFrameOn η U.1 := Scheme.Modules.isFrameOn_dualFrame ξ hξ
  have hφ : Scheme.Modules.Hom.app I.unitToDualModules U.1 (1 : Γ(X, U.1)) =
      HSMul.hSMul (α := Γ(X, U.1))
        (β := Γ(Scheme.Modules.dual I.toModules, U.1)) t η := by
    rw [I.unitToDualModules_app_one_dualFrame ξ hξ,
      I.toModulesι_regularEquationSection U t hI]
  let E := (VasiuICM.originalAffineFrameCokernelSectionsEquiv
    I.unitToDualModules U η hη).trans
      (Scheme.Modules.unitMapPrincipalPartsEquiv I.unitToDualModules η hη t hφ)
  apply E.injective
  rw [map_smul, map_zero]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (E z)
  rw [← hb]
  change Ideal.Quotient.mk (Ideal.span {t}) (a * b) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    ((Ideal.span {t}).mul_mem_right b (hI ▸ ha))

end AlgebraicGeometry.Scheme.IdealSheafData

#print axioms AlgebraicGeometry.Scheme.IdealSheafData.principalParts_smul_eq_zero_of_regular_equation
