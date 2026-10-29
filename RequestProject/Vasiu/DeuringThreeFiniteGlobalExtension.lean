import RequestProject.Vasiu.DeuringThreeGenericImageNotClosed
import RequestProject.Vasiu.DeuringThreePointedGlobalExtension
import RequestProject.Vasiu.ProperCurveFiniteMap

/-! Actual finiteness of the constructed pointed Deuring morphism. The
nonclosed generic image is produced from the explicit coordinate formula. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic RationalExtension
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]
local instance : IsIntegral (projectiveScheme (sourceCurve a b)) :=
  projectiveScheme_isIntegral (sourceCurve a b)

theorem globalExtension_isFinite
    (g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b))
    (hover : g ≫ structureMorphism (targetCurve a b) = structureMorphism (sourceCurve a b))
    (hgeneric : (projectiveScheme (sourceCurve a b)).fromSpecStalk
        (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
      nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
        (canonicalLocalizedAffineMap a b)) : IsFinite g := by
  letI := target_isElliptic a b
  letI : SmoothOfRelativeDimension 1 (structureMorphism (sourceCurve a b)) :=
    projectiveScheme_structure_smoothOfRelativeDimension (sourceCurve a b)
  letI : IsProper (structureMorphism (sourceCurve a b)) :=
    structureMorphism_isProper (sourceCurve a b)
  letI : IsProper (structureMorphism (targetCurve a b)) :=
    structureMorphism_isProper (targetCurve a b)
  apply isFinite_of_proper_smoothCurve_over_base K
    (structureMorphism (sourceCurve a b)) (structureMorphism (targetCurve a b)) g hover
  let z := IsLocalRing.closedPoint ((projectiveScheme (sourceCurve a b)).presheaf.stalk
    (_root_.genericPoint (projectiveScheme (sourceCurve a b))))
  have he := congrArg (fun f => f z) hgeneric
  simp only [z, Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint] at he
  rw [he]
  exact nativeGenericImage_not_isClosed a b z

theorem exists_pointedFiniteGlobalExtension :
    ∃ g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b),
      g ≫ structureMorphism (targetCurve a b) = structureMorphism (sourceCurve a b) ∧
      (projectiveScheme (sourceCurve a b)).fromSpecStalk
          (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
        nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
          (canonicalLocalizedAffineMap a b) ∧
      yOriginSection (sourceCurve a b) ≫ g = yOriginSection (targetCurve a b) ∧
      IsFinite g := by
  obtain ⟨g, hover, hgeneric, hpoint⟩ := exists_pointedGlobalExtension a b
  exact ⟨g, hover, hgeneric, hpoint, globalExtension_isFinite a b g hover hgeneric⟩

#print axioms globalExtension_isFinite
#print axioms exists_pointedFiniteGlobalExtension
end VasiuICM.DeuringThreeCandidate
