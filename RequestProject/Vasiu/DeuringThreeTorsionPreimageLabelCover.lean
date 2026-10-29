import RequestProject.Vasiu.DeuringThreeTorsionPreimage
import RequestProject.Vasiu.IntrinsicTorsionPreimageLabelCover

/-! Actual upper-level label refinement of the Deuring torsion preimage.
The source full basis and invertible level produce the cover; no splitting,
étaleness or covering premise is supplied. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NeronModelInfra GoodReductionJacobian
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]
local instance : IsIntegral (projectiveScheme (sourceCurve a b)) :=
  projectiveScheme_isIntegral (sourceCurve a b)
local instance : (targetCurve a b).IsElliptic := target_isElliptic a b
variable (g : projectiveScheme (sourceCurve a b) ⟶ projectiveScheme (targetCurve a b))
  (hover : g ≫ structureMorphism (targetCurve a b) = structureMorphism (sourceCurve a b))
  (hpoint : yOriginSection (sourceCurve a b) ≫ g = yOriginSection (targetCurve a b))
  (hgeneric : (projectiveScheme (sourceCurve a b)).fromSpecStalk
      (_root_.genericPoint (projectiveScheme (sourceCurve a b))) ≫ g =
    nativeLocalizedAffineGenericMap (sourceCurve a b) (targetCurve a b)
      (canonicalLocalizedAffineMap a b))

include hover hpoint hgeneric in
theorem exists_actualTorsionPreimage_label_cover
    (N : ℕ) (hunit : IsUnit ((3 * N : ℕ) : K))
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (sourceCurve a b)).hom)
    (hb : (projectiveCommGroupScheme (sourceCurve a b)).IsDrinfeldBasisOver
      (3 * N) (𝟙 _) P Q) :
    ∃ C : Scheme.OpenCover.{0,u}
        (pullback g ((projectiveCommGroupScheme (targetCurve a b)).torsionIncl N)),
      ∃ idx : C.I₀ → Fin ((3 * N) * (3 * N)),
      ∃ r : ∀ i : C.I₀, C.X i ⟶ Spec (CommRingCat.of K),
      ∀ i, C.f i ≫ pullback.fst g
          ((projectiveCommGroupScheme (targetCurve a b)).torsionIncl N) =
        r i ≫ (projectiveCommGroupScheme (sourceCurve a b)).toAnthropicRelativeGroupLaw.basisTupleOver
          (3 * N) (𝟙 _) P Q (idx i) := by
  letI : SmoothOfRelativeDimension 1 (projectiveCommGroupScheme (sourceCurve a b)).hom :=
    projectiveScheme_structure_smoothOfRelativeDimension (sourceCurve a b)
  letI : IsProper (structureMorphism (sourceCurve a b)) :=
    structureMorphism_isProper (sourceCurve a b)
  letI : IsSeparated (projectiveCommGroupScheme (sourceCurve a b)).hom := by
    change IsSeparated (structureMorphism (sourceCurve a b))
    infer_instance
  letI : Etale ((projectiveCommGroupScheme (sourceCurve a b)).torsion (3 * N)).hom :=
    projectiveCommGroupScheme_torsion_etale (sourceCurve a b) (3 * N) hunit
  obtain ⟨C, idx, r, hr⟩ :=
    CommGroupSchemeOver.IsDrinfeldBasisOver.exists_torsionPreimage_label_cover
      (projectiveCommGroupScheme (sourceCurve a b)) (3 * N) P Q hb
      (actualTorsionPreimageToUpper a b g hover hpoint hgeneric N)
  refine ⟨C, idx, r, ?_⟩
  intro i
  have hi := hr i
  rwa [actualTorsionPreimageToUpper_incl] at hi

#print axioms exists_actualTorsionPreimage_label_cover
end VasiuICM.DeuringThreeCandidate
