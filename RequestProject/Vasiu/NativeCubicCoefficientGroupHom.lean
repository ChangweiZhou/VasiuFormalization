import RequestProject.Vasiu.NativeGroupCoefficientLift
import RequestProject.Vasiu.WeierstrassCubicProjectiveCoefficientAddition
import RequestProject.Vasiu.WeierstrassCubicCommGroupScheme

/-! The literal cubic coefficient map is a native group map into the actual
base-changed original group, proved from native addition/origin readbacks. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R S : Type} [CommRing R] [CommRing S]
variable (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S)

def nativeCubicCoefficientOverHom : (projectiveCommGroupScheme (W.map f)).overObj ⟶
    ((projectiveCommGroupScheme W).baseChange (Spec.map (CommRingCat.ofHom f))).overObj :=
  (projectiveCommGroupScheme W).coefficientGroupLift (projectiveCommGroupScheme (W.map f))
    (Spec.map (CommRingCat.ofHom f)) (projectiveCoefficientMap W f)
    (projectiveCoefficientMap_over W f)

instance nativeCubicCoefficientOverHom_isMonHom : IsMonHom (nativeCubicCoefficientOverHom W f) := by
  apply CommGroupSchemeOver.coefficientGroupLift_isMonHom
  · exact yOriginSection_projectiveCoefficientMap W f
  · change projectiveAddition (W.map f) ≫ projectiveCoefficientMap W f =
      projectiveSquareCoefficientMap W f ≫ projectiveAddition W
    exact projectiveAddition_coefficient W f

@[reassoc] theorem nativeCubicCoefficientOverHom_fst :
    (nativeCubicCoefficientOverHom W f).left ≫
      pullback.fst (structureMorphism W) (Spec.map (CommRingCat.ofHom f)) =
      projectiveCoefficientMap W f :=
  (projectiveCommGroupScheme W).coefficientGroupLift_fst _ _ _ _

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCubicCoefficientOverHom_isMonHom
#print axioms VasiuICM.WeierstrassCubic.nativeCubicCoefficientOverHom_fst
