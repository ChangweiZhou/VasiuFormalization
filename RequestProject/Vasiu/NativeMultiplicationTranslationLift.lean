import RequestProject.Vasiu.NativeSectionTranslationGroupHomNaturality
import RequestProject.Vasiu.ThreePowerSectionTransitionArithmetic

/-! Exact translation alignment for scalar padding on the same native group. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

theorem nativeMultiplication_translation_nsmul (b : ℕ)
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom) :
    (G.sectionTranslationIso (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) b P)).hom ≫ G.mulByN b =
      G.mulByN b ≫ (G.sectionTranslationIso
        (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (b*b) P)).hom := by
  apply G.sectionTranslation_comp_hom G (G.mulByNOver b)
  apply Over.OverMorphism.ext
  change (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) b P).val ≫ G.mulByN b =
    (G.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (b*b) P).val
  rw [G.native_nsmul_val,G.native_nsmul_val,Category.assoc,← G.mulByN_mul]

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.nativeMultiplication_translation_nsmul
