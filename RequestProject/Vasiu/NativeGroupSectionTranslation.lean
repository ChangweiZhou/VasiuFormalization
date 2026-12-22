import RequestProject.Crystalline.AnthropicRelativeGroupLawBridge

/-! Native translation on the same group scheme; no quotient or transported law. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{u}} (G : CommGroupSchemeOver S)
variable (P : SchemeHomOver (𝟙 S) G.hom)

def sectionTranslationIso : G.carrier ≅ G.carrier :=
  (Over.forget S).mapIso (GrpObj.mulRight (schemeHomOverToOverHom P))

@[reassoc] theorem sectionTranslationIso_over :
    (G.sectionTranslationIso P).hom ≫ G.hom = G.hom :=
  Over.w (GrpObj.mulRight (schemeHomOverToOverHom P)).hom

theorem sectionTranslationIso_on_section
    (Q : SchemeHomOver (𝟙 S) G.hom) :
    Q.val ≫ (G.sectionTranslationIso P).hom =
      (schemeHomOverToOverHom Q * schemeHomOverToOverHom P).left := by
  have h : schemeHomOverToOverHom Q ≫
      (GrpObj.mulRight (schemeHomOverToOverHom P)).hom =
      schemeHomOverToOverHom Q * schemeHomOverToOverHom P := by
    have hu : toUnit (Over.mk (𝟙 S)) = 𝟙 (Over.mk (𝟙 S)) := Subsingleton.elim _ _
    simp [GrpObj.mulRight, ← CategoryTheory.Hom.mul_def, MonObj.comp_mul, hu]
  exact congrArg (fun f : Over.mk (𝟙 S) ⟶ G.overObj => f.left) h

#print axioms sectionTranslationIso
#print axioms sectionTranslationIso_on_section
end VasiuICM.CommGroupSchemeOver
