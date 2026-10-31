import RequestProject.Vasiu.PeriodNativeFiniteTranslationTrace
import RequestProject.Vasiu.WeierstrassCubicFieldPointClassification

/-! Coverage of the ORIGINAL projective curve's complex sections
by actual period parameters, and simultaneous translation readback. No target
equation, analytic algebraicity, or supplied comparison is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass WeierstrassCubic

local instance periodNativeSectionUniformizationModelElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

 theorem periodNativeSection_exists_parameter (J : HodgeDomain)
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) (structureMorphism (model J))) :
    ∃ z : ℂ, affinePointToSection (model J) (uniformizationAddHom J z) = s := by
  obtain ⟨P,hP⟩ := affinePointToSection_surjective (model J) s
  obtain ⟨z,hz⟩ := uniformizationAddHom_surjective J P
  exact ⟨z, by rw [hz,hP]⟩

 theorem periodNativeSection_exists_simultaneous_translation (J : HodgeDomain)
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) (structureMorphism (model J))) :
    ∃ z : ℂ, (affinePointToSection (model J) (uniformizationAddHom J z) = s) ∧
      ∀ t : ℂ, s.val ≫ (periodNativeTranslationIso J t).hom =
        (affinePointToSection (model J) (uniformizationAddHom J (z+t))).val := by
  obtain ⟨z,hz⟩ := periodNativeSection_exists_parameter J s
  refine ⟨z,hz,?_⟩
  intro t
  rw [← hz]
  exact periodNativeTranslationIso_on_point J z t

end VasiuICM.StandardModularPeriodUniformization

#print axioms VasiuICM.StandardModularPeriodUniformization.periodNativeSection_exists_parameter
#print axioms VasiuICM.StandardModularPeriodUniformization.periodNativeSection_exists_simultaneous_translation
