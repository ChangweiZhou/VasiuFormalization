import RequestProject.Vasiu.WeierstrassCubicVariableChangeGroupOrigin
import RequestProject.Vasiu.WeierstrassCubicVariableChangeMultiplication
import RequestProject.Vasiu.StandardModularLevelThreeMarkedProjectiveChange

/-! # Group-law compatibility of actual marked projective changes

The discriminant unit in a marked presentation supplies ellipticity.
The already constructed projective isomorphism preserves the actual origin,
addition and every actual multiplication-by-n morphism. No such comparison
is supplied as an input.
-/

noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation

open AlgebraicGeometry CategoryTheory WeierstrassCubic

variable {A : Type*} [CommRing A]

instance curve_isElliptic (P : MarkedPresentation A) : P.curve.IsElliptic :=
  (WeierstrassCurve.isElliptic_iff P.curve).mpr
    (isUnit_of_mul_isUnit_right P.unit_condition)

@[reassoc] theorem origin_projectiveChangeIso (P : MarkedPresentation A)
    (v : WeierstrassCurve.VariableChange A) :
    yOriginSection (P.variableChange v).curve ≫ (P.projectiveChangeIso v).hom =
      yOriginSection P.curve :=
  projectiveVariableChange_origin_of_addition P.curve v

@[reassoc] theorem addition_projectiveChangeIso (P : MarkedPresentation A)
    (v : WeierstrassCurve.VariableChange A) :
    projectiveAddition (P.variableChange v).curve ≫ (P.projectiveChangeIso v).hom =
      projectiveSquareVariableChange P.curve v ≫ projectiveAddition P.curve :=
  projectiveAddition_variableChange P.curve v

@[reassoc] theorem mulByN_projectiveChangeIso (P : MarkedPresentation A)
    (v : WeierstrassCurve.VariableChange A) (n : ℕ) :
    (projectiveCommGroupScheme (P.variableChange v).curve).mulByN n ≫
        (P.projectiveChangeIso v).hom =
      (P.projectiveChangeIso v).hom ≫ (projectiveCommGroupScheme P.curve).mulByN n :=
  projectiveMulByN_variableChange P.curve v n

/-- The actual isomorphism realizing marked presentation equality preserves origin. -/
@[reassoc] theorem origin_projectiveIsoOfChange (P Q : MarkedPresentation A)
    (v : WeierstrassCurve.VariableChange A) (h : P.variableChange v = Q) :
    yOriginSection Q.curve ≫ (P.projectiveIsoOfChange Q v h).hom =
      yOriginSection P.curve := by
  subst Q
  simpa only [projectiveIsoOfChange, eqToIso_refl, Iso.trans_hom,
    Iso.refl_hom, Category.id_comp] using P.origin_projectiveChangeIso v

/-- Every multiplication morphism commutes with the actual marked isomorphism. -/
@[reassoc] theorem mulByN_projectiveIsoOfChange (P Q : MarkedPresentation A)
    (v : WeierstrassCurve.VariableChange A) (h : P.variableChange v = Q) (n : ℕ) :
    (projectiveCommGroupScheme Q.curve).mulByN n ≫ (P.projectiveIsoOfChange Q v h).hom =
      (P.projectiveIsoOfChange Q v h).hom ≫ (projectiveCommGroupScheme P.curve).mulByN n := by
  subst Q
  simpa only [projectiveIsoOfChange, eqToIso_refl, Iso.trans_hom,
    Iso.refl_hom, Category.id_comp] using P.mulByN_projectiveChangeIso v n

end VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation
