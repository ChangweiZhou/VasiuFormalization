import RequestProject.Vasiu.IntrinsicCyclicInverseLabelSectionHom
import RequestProject.Vasiu.NativeTwoGeneratorTranslationInvariant

/-! Invariance under the single original cyclic generator gives invariance
under every literal inverse-labelled component translation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable (n : ℕ) [NeZero n]
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
variable (hP : (schemeHomOverToOverHom P)^n=1)
variable (hQ : (schemeHomOverToOverHom Q)^n=1)

theorem cyclicInverseLabelSectionHom_eq_pow (c : Multiplicative (ZMod n)) :
    G.cyclicInverseLabelSectionHom n P Q hP hQ c =
      (schemeHomOverToOverHom P)^((-c.toAdd).val) := by
  rw [G.cyclicInverseLabelSectionHom_apply,G.drinfeldIndexHom_apply]
  simp only [ZMod.val_zero]
  have he : schemeHomOverToOverHom
      (G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q (-c.toAdd).val 0) =
        (schemeHomOverToOverHom P)^(-c.toAdd).val * (schemeHomOverToOverHom Q)^0 :=
    G.toAnthropicRelativeGroupLaw_linComb (𝟙 _) P Q (-c.toAdd).val 0
  exact he.trans (by rw [pow_zero,mul_one])

theorem cyclicGenerator_translation_invariant {Z : Scheme} (f : G.carrier ⟶ Z)
    (hf : (G.sectionTranslationIso P).hom ≫ f = f) (c : Multiplicative (ZMod n)) :
    G.quotientLabelTranslation (G.cyclicInverseLabelSectionHom n P Q hP hQ) c ≫ f = f := by
  change (GrpObj.mulRight (G.cyclicInverseLabelSectionHom n P Q hP hQ c)).hom.left ≫ f = f
  rw [G.cyclicInverseLabelSectionHom_eq_pow]
  exact G.native_translation_pow_invariant f (schemeHomOverToOverHom P) hf _

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicGenerator_translation_invariant
