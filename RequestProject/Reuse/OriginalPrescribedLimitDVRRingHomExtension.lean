import RequestProject.Vasiu.OriginalPrescribedLimitDVRPointExtension
import RequestProject.Vasiu.OriginalPrescribedLimitIntegral

/-! Ring-hom readback of the actual ORIGINAL full-limit DVR point theorem.
The ground map below is the composite of the existing coefficient map and
its existing arithmetic ground map, not a replacement limit or model. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (O : Type) [CommRing O]

def originalPrescribedLimitGroundHom : O →+* originalPrescribedDrinfeldLimitRing O :=
  (originalPrescribedLimitCoefficientHom O).hom.comp
    (algebraMap O (CoordinateRing O))

theorem originalPrescribedLimitGroundHom_spec :
    Spec.map (CommRingCat.ofHom (originalPrescribedLimitGroundHom O)) =
      originalPrescribedDrinfeldLimitBase O ≫
        Spec.map (CommRingCat.ofHom (algebraMap O (CoordinateRing O))) := by
  change Spec.map (CommRingCat.ofHom (algebraMap O (CoordinateRing O)) ≫
    originalPrescribedLimitCoefficientHom O) = _
  rw [Spec.map_comp, originalPrescribedLimitCoefficientHom, Spec.map_preimage]

variable (D K : Type) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
  [Field K] [Algebra D K] [IsFractionRing D K]
  [Algebra O D] [Algebra O K] [IsScalarTower O D K]

theorem originalPrescribedLimitRingHom_exists_DVR_extension
    (h2 : IsUnit (2 : D)) (h3 : IsUnit (3 : D))
    (f : originalPrescribedDrinfeldLimitRing O →+* K)
    (hf : f.comp (originalPrescribedLimitGroundHom O) = algebraMap O K) :
    ∃ g : originalPrescribedDrinfeldLimitRing O →+* D,
      (algebraMap D K).comp g = f ∧
      g.comp (originalPrescribedLimitGroundHom O) = algebraMap O D := by
  have hground :
      (Spec.map (CommRingCat.ofHom f) ≫ originalPrescribedDrinfeldLimitBase O) ≫
        Spec.map (CommRingCat.ofHom (algebraMap O (CoordinateRing O))) =
          Spec.map (CommRingCat.ofHom (algebraMap O K)) := by
    rw [Category.assoc, ← originalPrescribedLimitGroundHom_spec, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (f.comp (originalPrescribedLimitGroundHom O))) = _
    rw [hf]
  obtain ⟨s, hs, hsground⟩ := originalPrescribedLimitPoint_exists_DVR_extension
    O D K h2 h3 (Spec.map (CommRingCat.ofHom f)) hground
  let g := (Spec.preimage s).hom
  have hg : Spec.map (CommRingCat.ofHom g) = s := Spec.map_preimage s
  refine ⟨g, ?_, ?_⟩
  · have he : CommRingCat.ofHom ((algebraMap D K).comp g) =
        CommRingCat.ofHom f := by
      apply Spec.map_injective
      change Spec.map (CommRingCat.ofHom g ≫ CommRingCat.ofHom (algebraMap D K)) = _
      rw [Spec.map_comp, hg]
      exact hs
    exact congrArg CommRingCat.Hom.hom he
  · have he : CommRingCat.ofHom (g.comp (originalPrescribedLimitGroundHom O)) =
        CommRingCat.ofHom (algebraMap O D) := by
      apply Spec.map_injective
      change Spec.map (CommRingCat.ofHom (originalPrescribedLimitGroundHom O) ≫
        CommRingCat.ofHom g) = _
      rw [Spec.map_comp, hg, originalPrescribedLimitGroundHom_spec, ← Category.assoc]
      exact hsground
    exact congrArg CommRingCat.Hom.hom he

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLimitRingHom_exists_DVR_extension
