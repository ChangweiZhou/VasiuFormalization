import RequestProject.Vasiu.StandardModularLevelThreeMarkedProjectiveChange
import RequestProject.Vasiu.StandardModularLevelThreeMarkedPresentationBaseChange
import RequestProject.Vasiu.WeierstrassCubicCoefficientOrigins
import RequestProject.Vasiu.WeierstrassCubicProjectiveBaseChange
import RequestProject.Vasiu.CartesianCarrierGluingSections
import RequestProject.Vasiu.SectionGeometricFibreNonempty

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic
variable {A B : Type} [CommRing A] [CommRing B]
local instance (W : WeierstrassCurve A) :
    DistribMulAction (AffineCoordinateRing W) (AffineCoordinateRing W) :=
  (Semiring.toModule : Module (AffineCoordinateRing W) (AffineCoordinateRing W)).toDistribMulAction

/-- Literal affine section naturality, retaining the actual coordinate map. -/
theorem affineAlgSection_coefficient_of_coordinates
    (W : WeierstrassCurve A) (f : A →+* B)
    (s : AffineCoordinateRing W →ₐ[A] A)
    (t : AffineCoordinateRing (W.map f) →ₐ[B] B)
    (hx : t (affineX (W.map f)) = f (s (affineX W)))
    (hy : t (affineY (W.map f)) = f (s (affineY W))) :
    affineAlgSection (W.map f) t ≫ projectiveCoefficientMap W f =
      Spec.map (CommRingCat.ofHom f) ≫ affineAlgSection W s := by
  have h : t.toRingHom.comp (affineCoefficientMap W f) = f.comp s.toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        change t (affineCoefficientMap W f (algebraMap A (AffineCoordinateRing W) a)) =
          f (s (algebraMap A (AffineCoordinateRing W) a))
        rw [affineCoefficientMap_base, t.commutes, s.commutes]
        rfl
      · change t (affineCoefficientMap W f (affineX W)) = _
        rw [affineCoefficientMap_X]
        exact hx
    · change t (affineCoefficientMap W f (affineY W)) = _
      rw [affineCoefficientMap_Y]
      exact hy
  simp only [affineAlgSection, Category.assoc, affineChartInclusion_projectiveCoefficientMap]
  rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun k => Spec.map (CommRingCat.ofHom k) ≫ affineChartInclusion W) h
end VasiuICM.WeierstrassCubic

namespace VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation
open WeierstrassCubic
variable {A B : Type} [CommRing A] [CommRing B]
variable (P : MarkedPresentation A) (f : A →+* B)

@[reassoc] theorem firstSection_coefficientFamily :
    (P.map f).firstSection ≫ projectiveCoefficientMap P.curve f =
      Spec.map (CommRingCat.ofHom f) ≫ P.firstSection := by
  apply affineAlgSection_coefficient_of_coordinates
  · simp [firstSection, map, affineEquationAlgHom_X]
  · simp [firstSection, map, affineEquationAlgHom_Y]

@[reassoc] theorem secondSection_coefficientFamily :
    (P.map f).secondSection ≫ projectiveCoefficientMap P.curve f =
      Spec.map (CommRingCat.ofHom f) ≫ P.secondSection := by
  apply affineAlgSection_coefficient_of_coordinates
  · simp [secondSection, map, affineEquationAlgHom_X]
  · simp [secondSection, map, affineEquationAlgHom_Y]

def coefficientFamilyIso :
    projectiveScheme (P.map f).curve ≅
      pullback (structureMorphism P.curve) (Spec.map (CommRingCat.ofHom f)) :=
  (projectiveCoefficient_isPullback P.curve f).isoPullback

@[reassoc] theorem coefficientFamilyIso_over :
    (P.coefficientFamilyIso f).hom ≫
      pullback.snd (structureMorphism P.curve) (Spec.map (CommRingCat.ofHom f)) =
      structureMorphism (P.map f).curve :=
  (projectiveCoefficient_isPullback P.curve f).isoPullback_hom_snd

 theorem coefficientFamilyIso_first :
    (P.map f).firstSection ≫ (P.coefficientFamilyIso f).hom =
      sectionBaseChangeLift (structureMorphism P.curve) P.firstSection
        (affineAlgSection_over P.curve _) (Spec.map (CommRingCat.ofHom f)) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, coefficientFamilyIso,
      IsPullback.isoPullback_hom_fst, sectionBaseChangeLift_fst]
    exact P.firstSection_coefficientFamily f
  · simp only [Category.assoc, coefficientFamilyIso_over,
      sectionBaseChangeLift_snd]
    exact affineAlgSection_over _ _

 theorem coefficientFamilyIso_second :
    (P.map f).secondSection ≫ (P.coefficientFamilyIso f).hom =
      sectionBaseChangeLift (structureMorphism P.curve) P.secondSection
        (affineAlgSection_over P.curve _) (Spec.map (CommRingCat.ofHom f)) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, coefficientFamilyIso,
      IsPullback.isoPullback_hom_fst, sectionBaseChangeLift_fst]
    exact P.secondSection_coefficientFamily f
  · simp only [Category.assoc, coefficientFamilyIso_over,
      sectionBaseChangeLift_snd]
    exact affineAlgSection_over _ _

 theorem coefficientFamilyIso_origin :
    yOriginSection (P.map f).curve ≫ (P.coefficientFamilyIso f).hom =
      sectionBaseChangeLift (structureMorphism P.curve) (yOriginSection P.curve)
        (yOriginSection_over P.curve) (Spec.map (CommRingCat.ofHom f)) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, coefficientFamilyIso,
      IsPullback.isoPullback_hom_fst, sectionBaseChangeLift_fst]
    exact yOriginSection_projectiveCoefficientMap P.curve f
  · simp only [Category.assoc, coefficientFamilyIso_over,
      sectionBaseChangeLift_snd]
    exact yOriginSection_over _

/-- Equality is only equality of explicit marked equations, not a supplied
geometric isomorphism. -/
def coefficientFamilyIsoOfEq (Q : MarkedPresentation B) (h : P.map f = Q) :
    projectiveScheme Q.curve ≅
      pullback (structureMorphism P.curve) (Spec.map (CommRingCat.ofHom f)) :=
  eqToIso (congrArg (fun M : MarkedPresentation B => projectiveScheme M.curve) h.symm) ≪≫
    P.coefficientFamilyIso f

 theorem coefficientFamilyIsoOfEq_over (Q : MarkedPresentation B) (h : P.map f = Q) :
    (P.coefficientFamilyIsoOfEq f Q h).hom ≫
      pullback.snd (structureMorphism P.curve) (Spec.map (CommRingCat.ofHom f)) =
      structureMorphism Q.curve := by
  subst Q
  simpa [coefficientFamilyIsoOfEq] using! P.coefficientFamilyIso_over f

 theorem coefficientFamilyIsoOfEq_first (Q : MarkedPresentation B) (h : P.map f = Q) :
    Q.firstSection ≫ (P.coefficientFamilyIsoOfEq f Q h).hom =
      sectionBaseChangeLift (structureMorphism P.curve) P.firstSection
        (affineAlgSection_over P.curve _) (Spec.map (CommRingCat.ofHom f)) := by
  subst Q
  simpa [coefficientFamilyIsoOfEq] using! P.coefficientFamilyIso_first f

 theorem coefficientFamilyIsoOfEq_second (Q : MarkedPresentation B) (h : P.map f = Q) :
    Q.secondSection ≫ (P.coefficientFamilyIsoOfEq f Q h).hom =
      sectionBaseChangeLift (structureMorphism P.curve) P.secondSection
        (affineAlgSection_over P.curve _) (Spec.map (CommRingCat.ofHom f)) := by
  subst Q
  simpa [coefficientFamilyIsoOfEq] using! P.coefficientFamilyIso_second f

 theorem coefficientFamilyIsoOfEq_origin (Q : MarkedPresentation B) (h : P.map f = Q) :
    yOriginSection Q.curve ≫ (P.coefficientFamilyIsoOfEq f Q h).hom =
      sectionBaseChangeLift (structureMorphism P.curve) (yOriginSection P.curve)
        (yOriginSection_over P.curve) (Spec.map (CommRingCat.ofHom f)) := by
  subst Q
  simpa [coefficientFamilyIsoOfEq] using! P.coefficientFamilyIso_origin f

end VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation
#print axioms VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation.coefficientFamilyIso
#print axioms VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation.coefficientFamilyIso_first
#print axioms VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation.coefficientFamilyIso_second
