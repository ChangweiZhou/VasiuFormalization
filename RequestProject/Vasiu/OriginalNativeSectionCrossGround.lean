import RequestProject.Vasiu.OriginalNativeCurveCrossGround
import RequestProject.Vasiu.MarkedCoefficientCommutativeSquare
import RequestProject.Vasiu.OriginalPrescribedDrinfeldNativeSectionProjection
import RequestProject.Vasiu.NativeCubicCyclicCoefficientBasis
import RequestProject.Vasiu.NativeCubicCurveIdentityBasisTransport

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
variable {i : UnitDrinfeldLevel R} {j : UnitDrinfeldLevel S}
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra S j)
  (hn : i.val = j.val)
local notation "phi" => originalPrescribedCoefficientStageRingHom R S D E hn
local notation "hcurve" => originalStageNativeCurve_crossGround R S D E hn

@[reassoc] theorem originalStageNativeCrossGround_triangle :
    projectiveCoefficientMap (originalStageNativeCurve R D) phi ≫
      originalStageNativeProjection R D =
    eqToHom (congrArg projectiveScheme hcurve) ≫
      originalStageNativeProjection S E ≫ originalUniversalCoefficientMap R S :=
  (universalMarkedPresentation R).coefficientCarrierMap_commutativeSquare
    (coordMap R S) (universalMarkedPresentation S) (universalMarkedPresentation_map R S)
    (algebraMap (CoordinateRing R) D.carrier) phi
    (algebraMap (CoordinateRing S) E.carrier)
    (originalPrescribedCoefficientStageRingHom_coefficient R S D E hn) hcurve

theorem originalStageNativeCrossGround_cartesian :
    IsPullback (originalStageNativeProjection S E ≫ originalUniversalCoefficientMap R S)
      (structureMorphism (originalStageNativeCurve S E))
      (universalAbelianScheme R).hom
      (originalStageCoefficientMap S E ≫ Spec.map (CommRingCat.ofHom (coordMap R S))) :=
  (projectiveCoefficient_isPullback (universalCurve S)
    (algebraMap (CoordinateRing S) E.carrier)).paste_horiz
      (originalUniversalCoefficientMap_cartesian R S)

def originalStageNativeCrossGroundSection
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    SchemeHomOver (𝟙 (Spec (.of E.carrier)))
      (projectiveCommGroupScheme (originalStageNativeCurve S E)).hom :=
  nativeCurveIdentitySectionEquiv ((originalStageNativeCurve R D).map phi)
    (originalStageNativeCurve S E) hcurve
    (cyclicCoefficientSection (originalStageNativeCurve R D) phi
      (originalStageNativeSection R D P))

theorem originalStageNativeCrossGroundSection_projection
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom) :
    (originalStageNativeCrossGroundSection R S D E hn P).val ≫
      originalStageNativeProjection S E ≫ originalUniversalCoefficientMap R S =
    originalPrescribedCoefficientStageMap R S D E hn ≫ P.val := by
  change (nativeCurveIdentitySectionEquiv _ _ hcurve
    (cyclicCoefficientSection (originalStageNativeCurve R D) phi
      (originalStageNativeSection R D P))).val ≫ _ ≫ _ = _
  rw [nativeCurveIdentitySectionEquiv_val, Category.assoc,
    ← originalStageNativeCrossGround_triangle, ← Category.assoc,
    cyclicCoefficientSection_coefficientMap, Category.assoc,
    originalStageNativeSection_projection, originalPrescribedCoefficientStageRingHom_spec]

theorem originalStageNativeCrossGroundSection_eq
    (P : SchemeHomOver D.baseMap (universalAbelianScheme R).hom)
    (Q : SchemeHomOver E.baseMap (universalAbelianScheme S).hom)
    (hPQ : originalPrescribedCoefficientStageMap R S D E hn ≫ P.val =
      Q.val ≫ originalUniversalCoefficientMap R S) :
    originalStageNativeCrossGroundSection R S D E hn P = originalStageNativeSection S E Q := by
  apply Subtype.ext
  apply (originalStageNativeCrossGround_cartesian R S E).hom_ext
  · rw [originalStageNativeCrossGroundSection_projection, ← Category.assoc,
      originalStageNativeSection_projection]
    exact hPQ
  · exact (originalStageNativeCrossGroundSection R S D E hn P).property.trans
      (originalStageNativeSection S E Q).property.symm

theorem originalStageNativeCrossGround_first :
    originalStageNativeCrossGroundSection R S D E hn D.first = originalStageNativeFirst S E :=
  originalStageNativeCrossGroundSection_eq R S D E hn D.first E.first
    (originalPrescribedCoefficientStageMap_spec R S D E hn).2.1

theorem originalStageNativeCrossGround_second :
    originalStageNativeCrossGroundSection R S D E hn D.second = originalStageNativeSecond S E :=
  originalStageNativeCrossGroundSection_eq R S D E hn D.second E.second
    (originalPrescribedCoefficientStageMap_spec R S D E hn).2.2

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeCrossGround_triangle
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeCrossGroundSection_eq
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeCrossGround_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageNativeCrossGround_second
