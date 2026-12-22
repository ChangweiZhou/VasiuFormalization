import RequestProject.Vasiu.OriginalPrescribedLocalStageMaps

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual representatives in contracted-prime localizations of the literal
original ring colimit. No transition injectivity is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]

theorem originalPrescribedLimitRing_exists_pair_above
    (i : ThreeDivisibleUnitDrinfeldLevel R) (x y : originalPrescribedDrinfeldLimitRing R) :
    ∃ j, ∃ h : i ≤ j, ∃ a b,
      originalPrescribedLevelToLimitRing R j a = x ∧
      originalPrescribedLevelToLimitRing R j b = y := by
  obtain ⟨j,hj,a,ha⟩ := originalPrescribedLimitRing_exists_representative_above R i x
  obtain ⟨k,hk,b,hb⟩ := originalPrescribedLimitRing_exists_representative_above R j y
  refine ⟨k,hj.trans hk,(originalPrescribedDrinfeldRingDiagram R).map (homOfLE hk) a,b,?_,hb⟩
  exact (originalPrescribedLevelToLimitRing_transition R hk a).trans ha

theorem originalPrescribedLimitRing_eventually_zero
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (a : (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier)
    (ha : originalPrescribedLevelToLimitRing R i a = 0) :
    ∃ j, ∃ h : i ≤ j, (originalPrescribedDrinfeldRingDiagram R).map (homOfLE h) a = 0 := by
  have he : originalPrescribedLevelToLimitRing R i a = originalPrescribedLevelToLimitRing R i 0 :=
    ha.trans (map_zero _).symm
  obtain ⟨j,f,hf⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitOfPreserves (forget CommRingCat)
        (colimit.isColimit (originalPrescribedDrinfeldRingDiagram R))) a 0).mp he
  refine ⟨j,leOfHom f,?_⟩
  change (originalPrescribedDrinfeldRingDiagram R).map f a =
    (originalPrescribedDrinfeldRingDiagram R).map f 0 at hf
  simpa only [map_zero] using! hf

variable (P : Ideal (originalPrescribedDrinfeldLimitRing R)) [P.IsPrime]

theorem originalStageLocal_exists_representative_above
    (i : ThreeDivisibleUnitDrinfeldLevel R) (x : Localization.AtPrime P) :
    ∃ j, ∃ h : i ≤ j, ∃ a : originalStageLocalRing R P j,
      originalStageLocalToFull R P j a = x := by
  obtain ⟨a,b,rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl x
  obtain ⟨j,h,c,d,hc,hd⟩ := originalPrescribedLimitRing_exists_pair_above R i a b.val
  have hd' : d ∈ (originalStagePrime R P j).primeCompl := by
    change originalPrescribedLevelToLimitRing R j d ∉ P
    rw [hd]
    exact b.property
  refine ⟨j,h,IsLocalization.mk' (originalStageLocalRing R P j) c ⟨d,hd'⟩,?_⟩
  dsimp only [originalStageLocalToFull]
  rw [Localization.localRingHom_mk']
  rw [hc]
  congr 1
  apply Subtype.ext
  exact hd

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLimitRing_exists_pair_above
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLimitRing_eventually_zero
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageLocal_exists_representative_above
