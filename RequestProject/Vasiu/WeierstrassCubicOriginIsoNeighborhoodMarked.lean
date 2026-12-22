import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodRecognition
import RequestProject.Vasiu.StandardModularLevelThreeMarkedProjectiveChange
import RequestProject.Vasiu.StandardModularLevelThreeMarkedRigidity

/-! # Original marked projective isomorphisms produce admissible equivalence

The recovered variable change already identifies the original unmarked
projective map. Preservation of the two original marking sections then
identifies all four marking coordinates. This produces precisely the
marked admissible-equivalence input used by local classifier gluing.

Local Weierstrass presentations are still input data; no existence theorem
for presentations of arbitrary elliptic families is asserted here.
Source-only: this new module has not yet been compiler-checked.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace VasiuICM.WeierstrassCubic
universe u
variable {A : Type u} [CommRing A]

/-- Equality of original affine point sections determines both coordinates,
over every commutative coefficient ring. -/
theorem affineEquationSection_coordinates (W : WeierstrassCurve A)
    {x y x' y' : A} (h : W.toAffine.Equation x y) (h' : W.toAffine.Equation x' y')
    (he : affineAlgSection W (affineEquationAlgHom W h) =
      affineAlgSection W (affineEquationAlgHom W h')) : x = x' ∧ y = y' := by
  unfold affineAlgSection at he
  have hspec := (cancel_mono (affineChartInclusion W)).mp he
  have hring := congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
  have hx := RingHom.congr_fun hring (affineX W)
  have hy := RingHom.congr_fun hring (affineY W)
  change affineEquationAlgHom W h (affineX W) = affineEquationAlgHom W h' (affineX W) at hx
  change affineEquationAlgHom W h (affineY W) = affineEquationAlgHom W h' (affineY W) at hy
  exact ⟨(affineEquationAlgHom_X W h).symm.trans (hx.trans (affineEquationAlgHom_X W h')),
    (affineEquationAlgHom_Y W h).symm.trans (hy.trans (affineEquationAlgHom_Y W h'))⟩

end VasiuICM.WeierstrassCubic

namespace VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation
open WeierstrassCubic VasiuFLT.ModularCurve
universe u
variable {A : Type u} [CommRing A]

/-- An original marked overlap isomorphism produces actual admissible
equivalence; the coordinate change is a conclusion rather than input. -/
theorem isEquivalent_of_marked_projectiveIso (P Q : MarkedPresentation A)
    (e : projectiveScheme Q.curve ≅ projectiveScheme P.curve)
    (hO : yOriginSection Q.curve ≫ e.hom = yOriginSection P.curve)
    (he : e.hom ≫ structureMorphism P.curve = structureMorphism Q.curve)
    (hfirst : Q.firstSection ≫ e.hom = P.firstSection)
    (hsecond : Q.secondSection ≫ e.hom = P.secondSection) : IsEquivalent P Q := by
  rcases Q with ⟨WQ, huQ, DQ, hDQ⟩
  let Q : MarkedPresentation A := ⟨WQ, huQ, DQ, hDQ⟩
  obtain ⟨v, hcurve, heq⟩ :=
    exists_variableChange_of_originPreserving_projectiveIso WQ P.curve e hO he
  subst WQ
  refine ⟨v, rfl, ?_⟩
  have hvmap : e.hom = (P.projectiveChangeIso v).hom := by
    simpa only [eqToHom_refl, Category.id_comp] using! heq
  change Q.firstSection ≫ e.hom = P.firstSection at hfirst
  change Q.secondSection ≫ e.hom = P.secondSection at hsecond
  rw [hvmap] at hfirst hsecond
  have hfirstEq := (cancel_mono (P.projectiveChangeIso v).hom).mp
    (hfirst.trans (firstSection_projectiveChangeIso P v).symm)
  have hsecondEq := (cancel_mono (P.projectiveChangeIso v).hom).mp
    (hsecond.trans (secondSection_projectiveChangeIso P v).symm)
  have hP := affineEquationSection_coordinates (v • P.curve)
    hDQ.equation_P (P.variableChange v).isLevel.equation_P hfirstEq
  have hQ := affineEquationSection_coordinates (v • P.curve)
    hDQ.equation_Q (P.variableChange v).isLevel.equation_Q hsecondEq
  exact LevelPData.ext hP.1.symm hP.2.symm hQ.1.symm hQ.2.symm

theorem existsUnique_variableChange_of_marked_projectiveIso (P Q : MarkedPresentation A)
    (e : projectiveScheme Q.curve ≅ projectiveScheme P.curve)
    (hO : yOriginSection Q.curve ≫ e.hom = yOriginSection P.curve)
    (he : e.hom ≫ structureMorphism P.curve = structureMorphism Q.curve)
    (hfirst : Q.firstSection ≫ e.hom = P.firstSection)
    (hsecond : Q.secondSection ≫ e.hom = P.secondSection) :
    ∃! v : WeierstrassCurve.VariableChange A, P.variableChange v = Q :=
  existsUnique_variableChange (isEquivalent_of_marked_projectiveIso P Q e hO he hfirst hsecond)

end VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation

#print axioms VasiuICM.WeierstrassCubic.affineEquationSection_coordinates
#print axioms VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation.isEquivalent_of_marked_projectiveIso
#print axioms VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation.existsUnique_variableChange_of_marked_projectiveIso
