import RequestProject.Vasiu.FixedGenericArithmeticComplexUniformization
import RequestProject.Vasiu.StandardModularDeckInvolution

/-! The algebraic self-map is the literal Spec of the checked rational
coordinate involution, over the native arithmetic generic base. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularLevelThreeGenericScheme
open ModularCurveLiteralSemantics

 theorem rationalSigmaMap_over :
    Spec.map (CommRingCat.ofHom StandardModularDeckInvolution.sigmaAlg.toRingHom) ≫
      StandardModularFineLevelThreeScheme.scheme.hom =
      StandardModularFineLevelThreeScheme.scheme.hom := by
  change Spec.map (CommRingCat.ofHom StandardModularDeckInvolution.sigmaAlg.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℚ StandardModularFineLevelThreeScheme.CoordinateRing)) = _
  rw [←Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact StandardModularDeckInvolution.sigmaAlg.comp_algebraMap

 def fixedGenericSigmaMap (p : ℕ) (hp : p.Prime)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing)) :
    (fixedGenericShimuraVariety p hp T).carrier ⟶
      (fixedGenericShimuraVariety p hp T).carrier :=
  Spec.map (CommRingCat.ofHom StandardModularDeckInvolution.sigmaAlg.toRingHom)

 theorem fixedGenericSigmaMap_over (p : ℕ) (hp : p.Prime)
    (T : ICMGeometry.HealthyRegularTestClass ((basePrime p hp).localRing)) :
    fixedGenericSigmaMap p hp T ≫ (fixedGenericShimuraVariety p hp T).structureMorphism =
      (fixedGenericShimuraVariety p hp T).structureMorphism := by
  change Spec.map (CommRingCat.ofHom StandardModularDeckInvolution.sigmaAlg.toRingHom) ≫
    (StandardModularFineLevelThreeScheme.scheme.hom ≫ ratToGenericBase p hp) = _
  rw [←Category.assoc,rationalSigmaMap_over]
  rfl

end VasiuICM.StandardModularLevelThreeGenericScheme
#print axioms VasiuICM.StandardModularLevelThreeGenericScheme.fixedGenericSigmaMap_over
