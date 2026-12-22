import RequestProject.Vasiu.NativeMultiplicationTranslationLift

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

theorem nativeMultiplication_translation_of_pow_eq_one (b : ℕ)
    (P : SchemeHomOver (𝟙 (Spec (.of R))) G.hom)
    (hP : (schemeHomOverToOverHom P)^b=1) :
    (G.sectionTranslationIso P).hom ≫ G.mulByN b = G.mulByN b := by
  apply G.sectionTranslation_comp_of_killed G (G.mulByNOver b) P
  simpa only [CommGroupSchemeOver.mulByNOver,MonObj.comp_pow,Category.comp_id] using! hP

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.nativeMultiplication_translation_of_pow_eq_one
