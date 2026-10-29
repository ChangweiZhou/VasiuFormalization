import RequestProject.Vasiu.DeuringThreeFiniteSurjectiveGroupHom
import RequestProject.Vasiu.DominantSmoothCurveFlat

/-! The same actual native Deuring group morphism is finite, flat and
surjective. This does not yet assert its degree or identify its kernel. -/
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

theorem exists_finiteFlatSurjectiveGlobalGroupHom :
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
      (∀ n : ℕ, (projectiveCommGroupScheme (sourceCurve a b)).mulByN n ≫ g =
        g ≫ (projectiveCommGroupScheme (targetCurve a b)).mulByN n) ∧
      IsFinite g ∧ Flat g ∧ Surjective g := by
  letI := target_isElliptic a b
  obtain ⟨g, hover, hgeneric, hpoint, hgroup, hn, hfinite, hsurj⟩ :=
    exists_finiteSurjectiveGlobalGroupHom a b
  letI : IsFinite g := hfinite
  letI : Surjective g := hsurj
  letI : SmoothOfRelativeDimension 1 (structureMorphism (targetCurve a b)) :=
    projectiveScheme_structure_smoothOfRelativeDimension (targetCurve a b)
  have hflat : Flat g := flat_of_dominant_integral_to_smoothCurve K
    (structureMorphism (targetCurve a b)) g
  exact ⟨g, hover, hgeneric, hpoint, hgroup, hn, hfinite, hflat, hsurj⟩

#print axioms exists_finiteFlatSurjectiveGlobalGroupHom
end VasiuICM.DeuringThreeCandidate
