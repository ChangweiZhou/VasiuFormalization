import RequestProject.Vasiu.OriginalPrescribedLocalPolynomialRepresentatives
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.Algebra.Module.RingHom

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Flatness over the actual original full localization from flatness after
restricting the SAME module to every actual contracted-prime local stage.
This proof uses only the existing finite-tuple representatives and the pinned
Mathlib equational criterion. It does not import external completion code. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
variable (P : Ideal (originalPrescribedDrinfeldLimitRing R)) [P.IsPrime]

theorem originalFullLocalization_flat_of_stage_restrictions
    (M : Type*) [AddCommGroup M] [Module (Localization.AtPrime P) M]
    (hflat : ∀ i : ThreeDivisibleUnitDrinfeldLevel R,
      letI : Module (originalStageLocalRing R P i) M :=
        Module.compHom M (originalStageLocalToFull R P i)
      Module.Flat (originalStageLocalRing R P i) M) :
    Module.Flat (Localization.AtPrime P) M := by
  classical
  apply Module.Flat.of_forall_isTrivialRelation
  intro n c y hcy
  obtain ⟨i,hi,a,ha⟩ := originalStageLocal_exists_tuple_above R P
    (originalUnitDrinfeldLevelThree R) n c
  let f := originalStageLocalToFull R P i
  letI : Module (originalStageLocalRing R P i) M := Module.compHom M f
  letI : Module.Flat (originalStageLocalRing R P i) M := hflat i
  have hsmul (b : originalStageLocalRing R P i) (z : M) :
      b • z = (f b) • z := rfl
  have hrel : ∑ t, a t • y t = 0 := by
    simp only [hsmul]
    simpa only [f,ha] using! hcy
  obtain ⟨k,b,z,hy,hb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  refine ⟨k,(fun t s => f (b t s)),z,?_,?_⟩
  · intro t
    simpa only [hsmul] using! hy t
  · intro s
    have he := congrArg f (hb s)
    simpa only [map_sum,map_mul,map_zero,f,ha] using! he

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalFullLocalization_flat_of_stage_restrictions
