import RequestProject.Vasiu.DeuringThreePointedGlobalExtension
import RequestProject.Vasiu.NativeGoodReductionAbelianModel
import RequestProject.Vasiu.OriginalPointedGroupObjectIso

/-! The constructed pointed Deuring morphism respects the independently
constructed native group laws and every multiplication-by-n map. No degree,
kernel, quotient, or higher-level torsion descent premise is introduced. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]

theorem exists_globalGroupHom :
    letI := projectiveScheme_isIntegral (sourceCurve a b)
    letI := target_isElliptic a b
    ∃ g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b),
    ∃ hover : g ≫ structureMorphism (targetCurve a b) = structureMorphism (sourceCurve a b),
      (projectiveScheme (sourceCurve a b)).fromSpecStalk
          (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
        nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
          (canonicalLocalizedAffineMap a b) ∧
      yOriginSection (sourceCurve a b) ≫ g = yOriginSection (targetCurve a b) ∧
      IsMonHom (Over.homMk g hover :
        (projectiveCommGroupScheme (sourceCurve a b)).overObj ⟶
          (projectiveCommGroupScheme (targetCurve a b)).overObj) ∧
      ∀ n : ℕ, (projectiveCommGroupScheme (sourceCurve a b)).mulByN n ≫ g =
        g ≫ (projectiveCommGroupScheme (targetCurve a b)).mulByN n := by
  letI := projectiveScheme_isIntegral (sourceCurve a b)
  letI := target_isElliptic a b
  letI : SmoothOfRelativeDimension 1
      (ellipticCubicAbelianScheme (sourceCurve a b)).hom :=
    projectiveScheme_structure_smoothOfRelativeDimension (sourceCurve a b)
  letI : IsProper (structureMorphism (targetCurve a b)) :=
    structureMorphism_isProper (targetCurve a b)
  letI : IsSeparated (projectiveCommGroupScheme (targetCurve a b)).hom := by
    change IsSeparated (structureMorphism (targetCurve a b))
    infer_instance
  obtain ⟨g, hover, hgeneric, hpoint⟩ := exists_pointedGlobalExtension a b
  refine ⟨g, hover, hgeneric, hpoint, ?_, ?_⟩
  · exact AbelianSchemeCore.pointedMorphism_isMonHom
      (ellipticCubicAbelianScheme (sourceCurve a b))
      (projectiveCommGroupScheme (targetCurve a b)) g hover hpoint
  · intro n
    exact AbelianSchemeCore.pointedMorphism_mulByN
      (ellipticCubicAbelianScheme (sourceCurve a b))
      (projectiveCommGroupScheme (targetCurve a b)) g hover hpoint n

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.exists_globalGroupHom
