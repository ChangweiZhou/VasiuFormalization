import RequestProject.Vasiu.WeierstrassCubicVariableChangeAffineSections
import RequestProject.Vasiu.WeierstrassCubicAffinePointSections
import RequestProject.Vasiu.StandardModularLevelThreeMarkedPresentationData

/-! # Admissible marked changes are actual marked projective isomorphisms

Both marking sections are constructed from their original equation proofs.
The genuine projective variable-change isomorphism carries these sections
by the exact coordinate formulas. No family comparison is assumed.
-/

noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation

open AlgebraicGeometry CategoryTheory WeierstrassCubic VasiuFLT.ModularCurve

variable {A : Type*} [CommRing A]

def firstSection (P : MarkedPresentation A) :
    Spec (CommRingCat.of A) ⟶ projectiveScheme P.curve :=
  affineAlgSection P.curve (affineEquationAlgHom P.curve P.isLevel.equation_P)

def secondSection (P : MarkedPresentation A) :
    Spec (CommRingCat.of A) ⟶ projectiveScheme P.curve :=
  affineAlgSection P.curve (affineEquationAlgHom P.curve P.isLevel.equation_Q)

def projectiveChangeIso (P : MarkedPresentation A)
    (v : WeierstrassCurve.VariableChange A) :
    projectiveScheme (P.variableChange v).curve ≅ projectiveScheme P.curve :=
  projectiveVariableChangeIso P.curve v

@[reassoc] theorem projectiveChangeIso_over (P : MarkedPresentation A)
    (v : WeierstrassCurve.VariableChange A) :
    (P.projectiveChangeIso v).hom ≫ structureMorphism P.curve =
      structureMorphism (P.variableChange v).curve :=
  projectiveVariableChange_over P.curve v

private theorem undo_x (v : WeierstrassCurve.VariableChange A) (x : A) :
    (v.u : A) ^ 2 * ((↑v.u⁻¹ : A) ^ 2 * (x - v.r)) + v.r = x := by
  rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  ring

private theorem undo_y (v : WeierstrassCurve.VariableChange A) (x y : A) :
    (v.u : A) ^ 3 * ((↑v.u⁻¹ : A) ^ 3 * (y - v.s * (x - v.r) - v.t)) +
      (v.s * (v.u : A) ^ 2) * ((↑v.u⁻¹ : A) ^ 2 * (x - v.r)) + v.t = y := by
  have h2 : (v.u : A) ^ 2 * (↑v.u⁻¹ : A) ^ 2 = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  have h3 : (v.u : A) ^ 3 * (↑v.u⁻¹ : A) ^ 3 = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  calc
    _ = ((v.u : A) ^ 3 * (↑v.u⁻¹ : A) ^ 3) * (y - v.s * (x - v.r) - v.t) +
        v.s * ((v.u : A) ^ 2 * (↑v.u⁻¹ : A) ^ 2) * (x - v.r) + v.t := by ring
    _ = y := by rw [h2, h3]; ring

@[reassoc] theorem firstSection_projectiveChangeIso (P : MarkedPresentation A)
    (v : WeierstrassCurve.VariableChange A) :
    (P.variableChange v).firstSection ≫ (P.projectiveChangeIso v).hom =
      P.firstSection := by
  unfold firstSection projectiveChangeIso
  apply affineAlgSection_projectiveVariableChange_of_coordinates
  · simpa only [affineEquationAlgHom_X, variableChange, LevelPData.variableChange_xP]
      using undo_x v P.marking.xP
  · simpa only [affineEquationAlgHom_X, affineEquationAlgHom_Y, variableChange,
      LevelPData.variableChange_xP, LevelPData.variableChange_yP]
      using undo_y v P.marking.xP P.marking.yP

@[reassoc] theorem secondSection_projectiveChangeIso (P : MarkedPresentation A)
    (v : WeierstrassCurve.VariableChange A) :
    (P.variableChange v).secondSection ≫ (P.projectiveChangeIso v).hom =
      P.secondSection := by
  unfold secondSection projectiveChangeIso
  apply affineAlgSection_projectiveVariableChange_of_coordinates
  · simpa only [affineEquationAlgHom_X, variableChange, LevelPData.variableChange_xQ]
      using undo_x v P.marking.xQ
  · simpa only [affineEquationAlgHom_X, affineEquationAlgHom_Y, variableChange,
      LevelPData.variableChange_xQ, LevelPData.variableChange_yQ]
      using undo_y v P.marking.xQ P.marking.yQ

/-- Realize an equality of marked presentations by an actual scheme isomorphism. -/
def projectiveIsoOfChange (P Q : MarkedPresentation A)
    (v : WeierstrassCurve.VariableChange A) (h : P.variableChange v = Q) :
    projectiveScheme Q.curve ≅ projectiveScheme P.curve :=
  eqToIso (congrArg (fun M : MarkedPresentation A => projectiveScheme M.curve) h.symm) ≪≫
    P.projectiveChangeIso v

@[reassoc] theorem projectiveIsoOfChange_over (P Q : MarkedPresentation A)
    (v : WeierstrassCurve.VariableChange A) (h : P.variableChange v = Q) :
    (P.projectiveIsoOfChange Q v h).hom ≫ structureMorphism P.curve =
      structureMorphism Q.curve := by
  subst Q
  simpa only [projectiveIsoOfChange, eqToIso_refl, Iso.trans_hom,
    Iso.refl_hom, Category.id_comp] using P.projectiveChangeIso_over v

@[reassoc] theorem firstSection_projectiveIsoOfChange (P Q : MarkedPresentation A)
    (v : WeierstrassCurve.VariableChange A) (h : P.variableChange v = Q) :
    Q.firstSection ≫ (P.projectiveIsoOfChange Q v h).hom = P.firstSection := by
  subst Q
  simpa only [projectiveIsoOfChange, eqToIso_refl, Iso.trans_hom,
    Iso.refl_hom, Category.id_comp] using P.firstSection_projectiveChangeIso v

@[reassoc] theorem secondSection_projectiveIsoOfChange (P Q : MarkedPresentation A)
    (v : WeierstrassCurve.VariableChange A) (h : P.variableChange v = Q) :
    Q.secondSection ≫ (P.projectiveIsoOfChange Q v h).hom = P.secondSection := by
  subst Q
  simpa only [projectiveIsoOfChange, eqToIso_refl, Iso.trans_hom,
    Iso.refl_hom, Category.id_comp] using P.secondSection_projectiveChangeIso v

end VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation

#check VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation.firstSection_projectiveChangeIso
