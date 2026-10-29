import RequestProject.Vasiu.AdelicPeriodClassifierSurjectivity
import RequestProject.Vasiu.AdelicPeriodClassifierFaithfulness
import RequestProject.Vasiu.OriginalRationalCoverRepresentation
import RequestProject.Vasiu.CanonicalShimuraModelComplexPoints

/-! The actual period classifier is a bijection on the literal adelic double
quotient and yields the complex-point realization of the fixed rational cover.
Special-point reciprocity and canonical descent are NOT asserted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularFineLevelThreeScheme

 def principalThreePeriodClassifyingEquiv :
    ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3) ≃
      (CoordinateRing →ₐ[ℚ] ℂ) :=
  Equiv.ofBijective principalThreePeriodClassifyingMap
    ⟨principalThreePeriodClassifyingMap_injective,principalThreePeriodClassifyingMap_surjective⟩

 @[simp] theorem principalThreePeriodClassifyingEquiv_apply
    (x : ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3)) :
    principalThreePeriodClassifyingEquiv x = principalThreePeriodClassifyingMap x := rfl

 def rationalCoverOverHomComplexPointsEquiv :
    (OriginalMarkedFamily.rationalAffineTest (T := ℂ) ⟶ scheme) ≃
      CanonicalShimuraModel.RationalComplexPoints scheme where
  toFun f := ⟨f.left,f.w⟩
  invFun f := Over.homMk f.val f.property
  left_inv f := by apply Over.OverMorphism.ext; rfl
  right_inv f := by apply Subtype.ext; rfl

 def actualPrincipalThreeComplexUniformization :
    CanonicalShimuraModel.ComplexUniformization
      (generalLinearTwoFiniteAdelePrincipalLevel 3) scheme where
  equiv := principalThreePeriodClassifyingEquiv.trans
    (OriginalMarkedFamily.rationalCoverAlgHomEquiv.trans rationalCoverOverHomComplexPointsEquiv)

 @[simp] theorem actualPrincipalThreeComplexUniformization_apply
    (x : ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3)) :
    (actualPrincipalThreeComplexUniformization.equiv x).val =
      Spec.map (CommRingCat.ofHom (principalThreePeriodClassifyingMap x).toRingHom) := rfl

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.principalThreePeriodClassifyingEquiv
#print axioms VasiuICM.StandardModularPeriodUniformization.actualPrincipalThreeComplexUniformization
