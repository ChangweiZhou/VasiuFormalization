import RequestProject.Vasiu.OriginalMarkedClassifierPointedIso
import RequestProject.Vasiu.NativeCubicBaseChangeOfCurveEq

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The literal native cubic of the ACTUAL classifier of an original marked
family. The pointed isomorphism is constructed, not a normalization premise.
In particular this applies to the swapped marked family of a cyclic quotient. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
open WeierstrassCubic AbelianSchemeCore
variable (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
variable (M : OriginalMarkedFamily T)

def classifierNativeCurve : WeierstrassCurve T :=
  (universalCurve R0).map (classifierAlgHom R0 M).toRingHom

instance classifierNativeCurve_elliptic : (classifierNativeCurve R0 M).IsElliptic := by
  letI := universalCurve_isElliptic R0
  exact inferInstanceAs ((universalCurve R0).map (classifierAlgHom R0 M).toRingHom).IsElliptic

def classifierNativeIso : M.family.carrier ≅ projectiveScheme (classifierNativeCurve R0 M) :=
  classifierPullbackIso R0 M ≪≫ nativeCubicBaseChangeOfCurveEq (universalCurve R0)
    (classifierAlgHom R0 M).toRingHom (classifierNativeCurve R0 M) rfl

@[reassoc] theorem classifierNativeIso_over :
    (classifierNativeIso R0 M).hom ≫ structureMorphism (classifierNativeCurve R0 M) =
      M.family.hom := by
  rw [classifierNativeIso,Iso.trans_hom,Category.assoc,
    nativeCubicBaseChangeOfCurveEq_over]
  exact (classifierPullbackIso_spec R0 M).1

theorem classifierNativeIso_origin :
    M.family.one ≫ (classifierNativeIso R0 M).hom =
      yOriginSection (classifierNativeCurve R0 M) := by
  rw [classifierNativeIso,Iso.trans_hom,← Category.assoc,
    (classifierPullbackIso_spec R0 M).2.1]
  change ((universalAbelianScheme R0).baseChange
    (Spec.map (CommRingCat.ofHom (classifierAlgHom R0 M).toRingHom))).one ≫
      (nativeCubicBaseChangeOfCurveEq (universalCurve R0) (classifierAlgHom R0 M).toRingHom
        (classifierNativeCurve R0 M) rfl).hom = _
  rw [← AbelianSchemeCore.sectionBaseChangeLift_originalOne]
  exact nativeCubicBaseChangeOfCurveEq_origin (universalCurve R0)
    (classifierAlgHom R0 M).toRingHom (classifierNativeCurve R0 M) rfl

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierNativeIso_over
#print axioms VasiuICM.OriginalMarkedFamily.classifierNativeIso_origin
