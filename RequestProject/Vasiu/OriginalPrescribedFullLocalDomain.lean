import RequestProject.Vasiu.OriginalPrescribedLocalEventuallyZero
import RequestProject.Vasiu.OriginalLevelThreeCoefficientSmooth
import RequestProject.Reuse.AnthropicSmoothLocalNormal
import RequestProject.Vasiu.OriginalPrescribedDrinfeldFiniteEtale

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual full-limit localizations are domains. Finite stage local rings are
normal domains, but this module claims only the domain part for the full ring.
No local Noetherian or healthy-test assertion is made. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
variable (P : Ideal (originalPrescribedDrinfeldLimitRing R)) [P.IsPrime]

theorem originalStageLocal_domain_normal (h3 : IsUnit (3 : R))
    (i : ThreeDivisibleUnitDrinfeldLevel R) :
    IsDomain (originalStageLocalRing R P i) ∧ IsIntegrallyClosed (originalStageLocalRing R P i) := by
  let D := originalPrescribedDrinfeldAlgebra R i.val i.property
  letI : Algebra R D.carrier :=
    ((algebraMap (CoordinateRing R) D.carrier).comp
      (algebraMap R (CoordinateRing R))).toAlgebra
  letI : IsScalarTower R (CoordinateRing R) D.carrier :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have he : (algebraMap (CoordinateRing R) D.carrier).Etale :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp
      (D.coefficientSpec_finiteEtale i.property).2
  letI : Algebra.Etale (CoordinateRing R) D.carrier := RingHom.etale_algebraMap.mp he
  letI : Algebra.Smooth R (CoordinateRing R) := originalCoordinateRing_smooth R h3
  letI : Algebra.Smooth R D.carrier := Algebra.Smooth.comp R (CoordinateRing R) D.carrier
  exact Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime
    R D.carrier (originalStagePrime R P i) (originalStageLocalRing R P i)

theorem originalFullLocalization_isDomain (h3 : IsUnit (3 : R)) :
    IsDomain (Localization.AtPrime P) := by
  classical
  letI : Nontrivial (Localization.AtPrime P) := IsLocalization.AtPrime.nontrivial _ P
  letI : NoZeroDivisors (Localization.AtPrime P) := ⟨by
    intro x y hxy
    let i : ThreeDivisibleUnitDrinfeldLevel R := Classical.choice inferInstance
    obtain ⟨j,hj,a,ha⟩ := originalStageLocal_exists_representative_above R P i x
    obtain ⟨k,hk,b,hb⟩ := originalStageLocal_exists_representative_above R P j y
    let a' := originalStageLocalTransition R P hk a
    have ha' : originalStageLocalToFull R P k a' = x := by
      exact (congrArg (fun f : originalStageLocalRing R P j →+* Localization.AtPrime P => f a)
        (originalStageLocalToFull_comp_transition R P hk)).trans ha
    have hab : originalStageLocalToFull R P k (a'*b) = 0 := by
      rw [map_mul,ha',hb,hxy]
    obtain ⟨l,hl,he⟩ := originalStageLocal_eventually_zero R P k (a'*b) hab
    letI : IsDomain (originalStageLocalRing R P l) :=
      (originalStageLocal_domain_normal R P h3 l).1
    rw [map_mul] at he
    rcases mul_eq_zero.mp he with he | he
    · left
      have hh := congrArg (originalStageLocalToFull R P l) he
      rw [map_zero] at hh
      have hh' := congrArg (fun f : originalStageLocalRing R P k →+* Localization.AtPrime P => f a')
        (originalStageLocalToFull_comp_transition R P hl)
      exact ha'.symm.trans (hh'.symm.trans hh)
    · right
      have hh := congrArg (originalStageLocalToFull R P l) he
      rw [map_zero] at hh
      have hh' := congrArg (fun f : originalStageLocalRing R P k →+* Localization.AtPrime P => f b)
        (originalStageLocalToFull_comp_transition R P hl)
      exact hb.symm.trans (hh'.symm.trans hh)⟩
  exact NoZeroDivisors.to_isDomain _

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageLocal_domain_normal
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalFullLocalization_isDomain
