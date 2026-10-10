import RequestProject.Vasiu.StandardModularLevelThreeMarkedGroupIsomorphism

/-! # The actual addition square of a marked family comparison -/
noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubic
variable {A : Type*} [CommRing A]

def projectiveSquareOfChange (P Q : MarkedPresentation A)
    (v : WeierstrassCurve.VariableChange A) (h : P.variableChange v = Q) :
    ProjectiveSquare Q.curve ⟶ ProjectiveSquare P.curve :=
  pullback.map _ _ _ _ (P.projectiveIsoOfChange Q v h).hom
    (P.projectiveIsoOfChange Q v h).hom (𝟙 _)
    (by simp only [projectiveIsoOfChange_over, Category.comp_id])
    (by simp only [projectiveIsoOfChange_over, Category.comp_id])

@[reassoc] theorem projectiveSquareOfChange_fst (P Q : MarkedPresentation A)
    (v : WeierstrassCurve.VariableChange A) (h : P.variableChange v = Q) :
    P.projectiveSquareOfChange Q v h ≫
      pullback.fst (structureMorphism P.curve) (structureMorphism P.curve) =
    pullback.fst (structureMorphism Q.curve) (structureMorphism Q.curve) ≫
      (P.projectiveIsoOfChange Q v h).hom := by
  simp only [projectiveSquareOfChange, pullback.map, pullback.lift_fst]

@[reassoc] theorem projectiveSquareOfChange_snd (P Q : MarkedPresentation A)
    (v : WeierstrassCurve.VariableChange A) (h : P.variableChange v = Q) :
    P.projectiveSquareOfChange Q v h ≫
      pullback.snd (structureMorphism P.curve) (structureMorphism P.curve) =
    pullback.snd (structureMorphism Q.curve) (structureMorphism Q.curve) ≫
      (P.projectiveIsoOfChange Q v h).hom := by
  simp only [projectiveSquareOfChange, pullback.map, pullback.lift_snd]

@[reassoc] theorem addition_projectiveIsoOfChange (P Q : MarkedPresentation A)
    (v : WeierstrassCurve.VariableChange A) (h : P.variableChange v = Q) :
    projectiveAddition Q.curve ≫ (P.projectiveIsoOfChange Q v h).hom =
      P.projectiveSquareOfChange Q v h ≫ projectiveAddition P.curve := by
  subst Q
  have hm : P.projectiveSquareOfChange (P.variableChange v) v rfl =
      projectiveSquareVariableChange P.curve v := by
    apply pullback.hom_ext
    · simp only [projectiveSquareOfChange_fst, projectiveSquareVariableChange_fst,
        projectiveIsoOfChange, eqToIso_refl, Iso.trans_hom, Iso.refl_hom,
        Category.id_comp, projectiveChangeIso, projectiveVariableChange, variableChange]
    · simp only [projectiveSquareOfChange_snd, projectiveSquareVariableChange_snd,
        projectiveIsoOfChange, eqToIso_refl, Iso.trans_hom, Iso.refl_hom,
        Category.id_comp, projectiveChangeIso, projectiveVariableChange, variableChange]
  rw [hm]
  simpa only [projectiveIsoOfChange, eqToIso_refl, Iso.trans_hom,
    Iso.refl_hom, Category.id_comp] using P.addition_projectiveChangeIso v

end VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation
