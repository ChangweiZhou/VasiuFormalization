import RequestProject.Vasiu.OriginalPrescribedDrinfeldCoefficientNoetherian
import RequestProject.Vasiu.NativeCubicBaseChangeOfCurveEq
import RequestProject.Vasiu.OriginalPointedDrinfeldBasisTransport
import RequestProject.Vasiu.IntrinsicDrinfeldBasisBaseChangeLift
import RequestProject.Vasiu.OriginalNativeCoefficientRestrictionSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The native cubic at the SAME prescribed finite stage. No field, chosen
model, or inverse-limit Noetherianity premise is used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)

def originalStageNativeCurve : WeierstrassCurve D.carrier :=
  (universalCurve R).map (algebraMap (CoordinateRing R) D.carrier)

instance originalStageNativeCurve_elliptic : (originalStageNativeCurve R D).IsElliptic := by
  letI := universalCurve_isElliptic R
  exact inferInstanceAs ((universalCurve R).map (algebraMap (CoordinateRing R) D.carrier)).IsElliptic

abbrev originalStageCoefficientMap :=
  Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) D.carrier))

abbrev originalStageAbelianScheme :=
  (universalAbelianScheme R).baseChange (originalStageCoefficientMap R D)

instance originalStageAbelianScheme_relativeDimension :
    SmoothOfRelativeDimension 1 (originalStageAbelianScheme R D).hom := by
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  change SmoothOfRelativeDimension 1
    (pullback.snd (universalAbelianScheme R).hom (originalStageCoefficientMap R D))
  exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) _ _
    (projectiveCurveToBase_smoothOfRelativeDimension R)

def originalStageNativeIso :
    (originalStageAbelianScheme R D).carrier ≅ projectiveScheme (originalStageNativeCurve R D) :=
  nativeCubicBaseChangeOfCurveEq (universalCurve R)
    (algebraMap (CoordinateRing R) D.carrier) (originalStageNativeCurve R D) rfl

theorem originalStageNativeIso_over :
    (originalStageNativeIso R D).hom ≫ structureMorphism (originalStageNativeCurve R D) =
      (originalStageAbelianScheme R D).hom :=
  nativeCubicBaseChangeOfCurveEq_over (universalCurve R)
    (algebraMap (CoordinateRing R) D.carrier) (originalStageNativeCurve R D) rfl

theorem originalStageNativeIso_origin :
    (originalStageAbelianScheme R D).one ≫ (originalStageNativeIso R D).hom =
      yOriginSection (originalStageNativeCurve R D) := by
  rw [← AbelianSchemeCore.sectionBaseChangeLift_originalOne]
  exact nativeCubicBaseChangeOfCurveEq_origin (universalCurve R)
    (algebraMap (CoordinateRing R) D.carrier) (originalStageNativeCurve R D) rfl

def originalStageSectionRebase
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    SchemeHomOver (originalStageCoefficientMap R D) (universalAbelianScheme R).hom :=
  ⟨P.val,P.property.trans D.baseMap_eq_spec⟩

def originalStageNativeSection
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of D.carrier)))
      (projectiveCommGroupScheme (originalStageNativeCurve R D)).hom :=
  ⟨((universalAbelianScheme R).toCommGroupSchemeOver.baseChangeLiftSection
      (originalStageCoefficientMap R D) (originalStageSectionRebase R D P)).val ≫
        (originalStageNativeIso R D).hom, by
    change (_ ≫ (originalStageNativeIso R D).hom) ≫
      structureMorphism (originalStageNativeCurve R D) = 𝟙 _
    rw [Category.assoc,originalStageNativeIso_over]
    exact (CommGroupSchemeOver.baseChangeLiftSection _ _ _).property⟩

abbrev originalStageNativeFirst := originalStageNativeSection R D D.first
abbrev originalStageNativeSecond := originalStageNativeSection R D D.second

private theorem stage_basis_change_base_eq {S : Type} [CommRing S]
    (G : CommGroupSchemeOver (Spec (CommRingCat.of S))) {T : Scheme}
    (s t : T ⟶ Spec (CommRingCat.of S)) (hst : s=t)
    (n : ℕ) (P Q : SchemeHomOver s G.hom)
    (hb : G.IsDrinfeldBasisOver n s P Q) :
    G.IsDrinfeldBasisOver n t
      ⟨P.val,P.property.trans hst⟩ ⟨Q.val,Q.property.trans hst⟩ := by
  subst t
  exact hb

theorem originalStageNative_isDrinfeldBasis :
    (projectiveCommGroupScheme (originalStageNativeCurve R D)).IsDrinfeldBasisOver
      i.val (𝟙 _) (originalStageNativeFirst R D) (originalStageNativeSecond R D) := by
  letI : IsProper (structureMorphism (originalStageNativeCurve R D)) :=
    structureMorphism_isProper _
  letI : IsSeparated (projectiveCommGroupScheme (originalStageNativeCurve R D)).hom :=
    inferInstanceAs (IsSeparated (structureMorphism (originalStageNativeCurve R D)))
  have hb := stage_basis_change_base_eq (universalAbelianScheme R).toCommGroupSchemeOver
    D.baseMap (originalStageCoefficientMap R D) D.baseMap_eq_spec i.val D.first D.second D.basis
  have hba := hb.actualBaseChange (universalAbelianScheme R).toCommGroupSchemeOver
    (originalStageCoefficientMap R D) i.val
    (originalStageSectionRebase R D D.first) (originalStageSectionRebase R D D.second)
  exact ((originalStageAbelianScheme R D).isDrinfeldBasisOver_pointedIso_iff
    (projectiveCommGroupScheme (originalStageNativeCurve R D))
    (originalStageNativeIso R D) (originalStageNativeIso_over R D)
    (originalStageNativeIso_origin R D) i.val (𝟙 _) _ _).mpr hba

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNative_isDrinfeldBasis
