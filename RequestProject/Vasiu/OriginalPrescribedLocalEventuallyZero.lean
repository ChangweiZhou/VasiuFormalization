import RequestProject.Vasiu.OriginalPrescribedLocalRepresentatives

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Equality to zero in the actual full localization descends to one actual
finite-stage localization. Only finite representatives and ring-colimit
relations enter; transition maps are not assumed injective. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
variable (P : Ideal (originalPrescribedDrinfeldLimitRing R)) [P.IsPrime]

private theorem ringTransition_comp_apply
    {i j k : ThreeDivisibleUnitDrinfeldLevel R} (h : i ≤ j) (h' : j ≤ k)
    (a : (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) :
    (originalPrescribedDrinfeldRingDiagram R).map (homOfLE h')
      ((originalPrescribedDrinfeldRingDiagram R).map (homOfLE h) a) =
    (originalPrescribedDrinfeldRingDiagram R).map (homOfLE (h.trans h')) a := by
  exact (congrArg (fun f => f a)
    ((originalPrescribedDrinfeldRingDiagram R).map_comp (homOfLE h) (homOfLE h'))).symm

theorem originalStageLocal_eventually_zero_of_numerator
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (a : (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier)
    (ha : algebraMap _ (Localization.AtPrime P)
      (originalPrescribedLevelToLimitRing R i a) = 0) :
    ∃ j, ∃ h : i ≤ j,
      algebraMap (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier (originalStageLocalRing R P j)
        ((originalPrescribedDrinfeldRingDiagram R).map (homOfLE h) a) = 0 := by
  obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P) _).mp ha
  obtain ⟨j,h,c,hc⟩ := originalPrescribedLimitRing_exists_representative_above R i s.val
  let a' : (originalPrescribedDrinfeldAlgebra R j.val j.property).carrier := (originalPrescribedDrinfeldRingDiagram R).map (homOfLE h) a
  have he : originalPrescribedLevelToLimitRing R j (c * a') = 0 := by
    rw [map_mul,hc]
    dsimp only [a']
    rw [originalPrescribedLevelToLimitRing_transition R h]
    exact hs
  obtain ⟨k,h',hk⟩ := originalPrescribedLimitRing_eventually_zero R j (c*a') he
  let c' : (originalPrescribedDrinfeldAlgebra R k.val k.property).carrier := (originalPrescribedDrinfeldRingDiagram R).map (homOfLE h') c
  have hc' : c' ∈ (originalStagePrime R P k).primeCompl := by
    change originalPrescribedLevelToLimitRing R k c' ∉ P
    dsimp only [c']
    rw [originalPrescribedLevelToLimitRing_transition R h',hc]
    exact s.property
  refine ⟨k,h.trans h',?_⟩
  apply (IsLocalization.map_eq_zero_iff (originalStagePrime R P k).primeCompl
    (originalStageLocalRing R P k) _).mpr
  refine ⟨⟨c',hc'⟩,?_⟩
  dsimp only [c']
  rw [map_mul] at hk
  dsimp only [a'] at hk
  rw [ringTransition_comp_apply R h h'] at hk
  exact hk

theorem originalStageLocal_eventually_zero
    (i : ThreeDivisibleUnitDrinfeldLevel R) (x : originalStageLocalRing R P i)
    (hx : originalStageLocalToFull R P i x = 0) :
    ∃ j, ∃ h : i ≤ j, originalStageLocalTransition R P h x = 0 := by
  obtain ⟨a,b,rfl⟩ := IsLocalization.exists_mk'_eq (originalStagePrime R P i).primeCompl x
  have ha : algebraMap _ (Localization.AtPrime P)
      (originalPrescribedLevelToLimitRing R i a) = 0 := by
    have hm := IsLocalization.mk'_spec (originalStageLocalRing R P i) a b
    have hf := congrArg (originalStageLocalToFull R P i) hm
    rw [map_mul,hx,zero_mul,originalStageLocalToFull_algebraMap] at hf
    exact hf.symm
  obtain ⟨j,h,hj⟩ := originalStageLocal_eventually_zero_of_numerator R P i a ha
  refine ⟨j,h,?_⟩
  dsimp only [originalStageLocalTransition]
  rw [Localization.localRingHom_mk']
  apply (IsLocalization.mk'_eq_zero_iff _ _).mpr
  exact (IsLocalization.map_eq_zero_iff _ _ _).mp hj

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageLocal_eventually_zero_of_numerator
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageLocal_eventually_zero
