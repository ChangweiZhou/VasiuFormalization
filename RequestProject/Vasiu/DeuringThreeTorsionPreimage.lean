import RequestProject.Vasiu.DeuringThreeGlobalKernelKilledThree
import RequestProject.Vasiu.DeuringThreeFiniteFlatGroupHom

/-! The actual Deuring preimage of target N-torsion maps into source 3N-torsion.
Native compatibility, killed-three kernel and covering are all derived from
the constructed map; none is supplied as an additional assumption. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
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

include hover hpoint in
theorem globalExtension_mulByN (N : ℕ) :
    (projectiveCommGroupScheme (sourceCurve a b)).mulByN N ≫ g =
      g ≫ (projectiveCommGroupScheme (targetCurve a b)).mulByN N := by
  letI : SmoothOfRelativeDimension 1
      (ellipticCubicAbelianScheme (sourceCurve a b)).hom :=
    projectiveScheme_structure_smoothOfRelativeDimension (sourceCurve a b)
  letI : IsProper (structureMorphism (targetCurve a b)) :=
    structureMorphism_isProper (targetCurve a b)
  letI : IsSeparated (projectiveCommGroupScheme (targetCurve a b)).hom := by
    change IsSeparated (structureMorphism (targetCurve a b))
    infer_instance
  exact AbelianSchemeCore.pointedMorphism_mulByN
    (ellipticCubicAbelianScheme (sourceCurve a b))
    (projectiveCommGroupScheme (targetCurve a b)) g hover hpoint N

def actualTorsionPreimageToUpper (N : ℕ) :
    pullback g ((projectiveCommGroupScheme (targetCurve a b)).torsionIncl N) ⟶
      (projectiveCommGroupScheme (sourceCurve a b)).torsionCarrier (3 * N) :=
  (projectiveCommGroupScheme (sourceCurve a b)).torsionPreimageToUpper
    (projectiveCommGroupScheme (targetCurve a b)) g N 3
    (globalExtension_mulByN a b g hover hpoint N)
    (globalKernel_inclusion_mulByThree a b g hover hpoint hgeneric)

@[reassoc] theorem actualTorsionPreimageToUpper_incl (N : ℕ) :
    actualTorsionPreimageToUpper a b g hover hpoint hgeneric N ≫
      (projectiveCommGroupScheme (sourceCurve a b)).torsionIncl (3 * N) =
      pullback.fst g ((projectiveCommGroupScheme (targetCurve a b)).torsionIncl N) :=
  CommGroupSchemeOver.torsionPreimageToUpper_incl _ _ _ _ _ _ _

@[reassoc] theorem actualTorsionPreimageToUpper_over (N : ℕ) :
    actualTorsionPreimageToUpper a b g hover hpoint hgeneric N ≫
      (projectiveCommGroupScheme (sourceCurve a b)).torsionStruct (3 * N) =
      pullback.snd g ((projectiveCommGroupScheme (targetCurve a b)).torsionIncl N) ≫
        (projectiveCommGroupScheme (targetCurve a b)).torsionStruct N :=
  CommGroupSchemeOver.torsionPreimageToUpper_over _ _ _ _ _ _ _

@[reassoc] theorem actualTorsionPreimageToUpper_image (N : ℕ) :
    actualTorsionPreimageToUpper a b g hover hpoint hgeneric N ≫
      (projectiveCommGroupScheme (sourceCurve a b)).torsionIncl (3 * N) ≫ g =
      pullback.snd g ((projectiveCommGroupScheme (targetCurve a b)).torsionIncl N) ≫
        (projectiveCommGroupScheme (targetCurve a b)).torsionIncl N :=
  CommGroupSchemeOver.torsionPreimageToUpper_image _ _ _ _ _ _ _

include hover hgeneric in
theorem actualTorsionPreimage_to_target_surjective (N : ℕ) :
    Surjective (pullback.snd g ((projectiveCommGroupScheme (targetCurve a b)).torsionIncl N)) := by
  letI : Surjective g := globalExtension_surjective a b g hover hgeneric
  infer_instance

#print axioms actualTorsionPreimageToUpper
#print axioms actualTorsionPreimageToUpper_image
#print axioms actualTorsionPreimage_to_target_surjective
end VasiuICM.DeuringThreeCandidate
