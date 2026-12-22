import RequestProject.Vasiu.OriginalPrescribedCoefficientStageMap
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransition

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree WeierstrassCubic

/-- Extensionality at an arbitrary affine coefficient map. -/
theorem originalPrescribed_points_ext_over (R : Type) [CommRing R]
    {i : UnitDrinfeldLevel R} (D : OriginalPrescribedDrinfeldAlgebra R i)
    (T : Type) [CommRing T] (t : Spec (.of T) ⟶ Spec (.of (CoordinateRing R)))
    (a b : Spec (.of T) ⟶ Spec (.of D.carrier))
    (ha : a ≫ D.baseMap = t) (hb : b ≫ D.baseMap = t)
    (hP : a ≫ D.first.val = b ≫ D.first.val)
    (hQ : a ≫ D.second.val = b ≫ D.second.val) : a = b := by
  letI : Algebra (CoordinateRing R) T := (Spec.preimage t).hom.toAlgebra
  have ht : Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)) = t :=
    Spec.map_preimage t
  exact D.points_ext a b (ha.trans ht.symm) (hb.trans ht.symm) hP hQ

variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

 theorem originalUniversalCoefficientMap_nsmul {X : Scheme}
    (t : X ⟶ Spec (.of (CoordinateRing S))) (n : ℕ)
    (P : SchemeHomOver t (universalAbelianScheme S).hom) :
    ((universalAbelianScheme S).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul t n P).val ≫
      originalUniversalCoefficientMap R S =
      (P.val ≫ originalUniversalCoefficientMap R S) ≫
        (universalAbelianScheme R).toCommGroupSchemeOver.mulByN n := by
  have h := (universalMarkedPresentation R).coefficientProjectSection_nsmul (coordMap R S)
    (universalMarkedPresentation S) (universalMarkedPresentation_map R S) t n P
  rw [(projectiveCommGroupScheme (universalMarkedPresentation R).curve).native_nsmul_val] at h
  exact h

variable {iR jR : UnitDrinfeldLevel R} {iS jS : UnitDrinfeldLevel S}
    (hR : iR ≤ jR) (hS : iS ≤ jS) (hiR : 3 ∣ iR.val) (hiS : 3 ∣ iS.val)
    (DiR : OriginalPrescribedDrinfeldAlgebra R iR) (DjR : OriginalPrescribedDrinfeldAlgebra R jR)
    (DiS : OriginalPrescribedDrinfeldAlgebra S iS) (DjS : OriginalPrescribedDrinfeldAlgebra S jS)
    (hni : iR.val = iS.val) (hnj : jR.val = jS.val)

/-- Actual integer-divisibility transition square, retaining the ordered bases. -/
theorem originalPrescribedCoefficientStageMap_transition :
    originalPrescribedCoefficientStageMap R S DjR DjS hnj ≫
      originalPrescribedDrinfeldTransitionMap R hR hiR DiR DjR =
    originalPrescribedDrinfeldTransitionMap S hS hiS DiS DjS ≫
      originalPrescribedCoefficientStageMap R S DiR DiS hni := by
  have hi := originalPrescribedCoefficientStageMap_spec R S DiR DiS hni
  have hj := originalPrescribedCoefficientStageMap_spec R S DjR DjS hnj
  apply originalPrescribed_points_ext_over R DiR DjS.carrier
    (DjS.baseMap ≫ Spec.map (CommRingCat.ofHom (coordMap R S)))
  · rw [Category.assoc, originalPrescribedDrinfeldTransitionMap_over, hj.1]
  · rw [Category.assoc, hi.1, ← Category.assoc, originalPrescribedDrinfeldTransitionMap_over]
  · rw [Category.assoc, originalPrescribedDrinfeldTransitionMap_first,
      (universalAbelianScheme R).toCommGroupSchemeOver.native_nsmul_val,
      ← Category.assoc, hj.2.1]
    rw [Category.assoc (originalPrescribedDrinfeldTransitionMap S hS hiS DiS DjS), hi.2.1,
      ← Category.assoc (originalPrescribedDrinfeldTransitionMap S hS hiS DiS DjS),
      originalPrescribedDrinfeldTransitionMap_first,
      originalUniversalCoefficientMap_nsmul, hni, hnj]
  · rw [Category.assoc, originalPrescribedDrinfeldTransitionMap_second,
      (universalAbelianScheme R).toCommGroupSchemeOver.native_nsmul_val,
      ← Category.assoc, hj.2.2]
    rw [Category.assoc (originalPrescribedDrinfeldTransitionMap S hS hiS DiS DjS), hi.2.2,
      ← Category.assoc (originalPrescribedDrinfeldTransitionMap S hS hiS DiS DjS),
      originalPrescribedDrinfeldTransitionMap_second,
      originalUniversalCoefficientMap_nsmul, hni, hnj]
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedCoefficientStageMap_transition
