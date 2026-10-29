import RequestProject.Vasiu.FiniteFlatAffineChartProjective
import RequestProject.Vasiu.DeuringThreeFiniteFlatGroupHom

/-! Finite projectivity of the literal affine-chart module of the actual
Deuring extension. No rank assertion or finite-flat premise is supplied. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic RationalExtension
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]
local instance : IsIntegral (projectiveScheme (sourceCurve a b)) :=
  projectiveScheme_isIntegral (sourceCurve a b)
local instance : IsIntegral (projectiveScheme (targetCurve a b)) :=
  projectiveScheme_isIntegral (targetCurve a b)

theorem globalExtension_affineChart_finite_projective
    (g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b))
    (hover : g ≫ structureMorphism (targetCurve a b) = structureMorphism (sourceCurve a b))
    (hgeneric : (projectiveScheme (sourceCurve a b)).fromSpecStalk
        (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
      nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
        (canonicalLocalizedAffineMap a b))
    (U : (projectiveScheme (targetCurve a b)).Opens) (hU : IsAffineOpen U) :
    letI := (g.app U).hom.toAlgebra
    Module.Finite Γ(projectiveScheme (targetCurve a b), U)
      Γ(projectiveScheme (sourceCurve a b), g ⁻¹ᵁ U) ∧
    Module.Projective Γ(projectiveScheme (targetCurve a b), U)
      Γ(projectiveScheme (sourceCurve a b), g ⁻¹ᵁ U) := by
  letI := target_isElliptic a b
  letI : SmoothOfRelativeDimension 1 (structureMorphism (targetCurve a b)) :=
    projectiveScheme_structure_smoothOfRelativeDimension (targetCurve a b)
  letI : Smooth (structureMorphism (targetCurve a b)) :=
    SmoothOfRelativeDimension.smooth (n := 1) _
  letI : IsLocallyNoetherian (projectiveScheme (targetCurve a b)) :=
    LocallyOfFiniteType.isLocallyNoetherian (structureMorphism (targetCurve a b))
  letI : IsFinite g := globalExtension_isFinite a b g hover hgeneric
  letI : Surjective g := globalExtension_surjective a b g hover hgeneric
  letI : Flat g := flat_of_dominant_integral_to_smoothCurve K
    (structureMorphism (targetCurve a b)) g
  exact finiteFlat_affineChart_finite_projective g U hU

#print axioms globalExtension_affineChart_finite_projective
end VasiuICM.DeuringThreeCandidate
