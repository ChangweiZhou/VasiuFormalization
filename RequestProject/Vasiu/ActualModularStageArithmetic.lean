import RequestProject.Vasiu.OriginalStageArithmeticSmoothSurjective
import RequestProject.Vasiu.StandardModularPrimeArithmetic

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "actualModularStage_smooth_flat_surjective"

noncomputable section
open AlgebraicGeometry
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve

theorem modularBasePrime_three_isUnit (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    IsUnit (3 : (basePrime p hp).localRing) := by
  have hn : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide)
    (lt_of_lt_of_le (by decide : 3 < 5) h5)
  have hz : ¬ (p : ℤ) ∣ (3 : ℤ) := by exact_mod_cast hn
  have hu : IsUnit (3 : IntLocalizedAt p hp) := by
    simpa only [map_ofNat] using!
      (IsLocalization.map_units (IntLocalizedAt p hp)
        (⟨3,hz⟩ : intPrimeCompl p hp))
  simpa only [map_ofNat] using! hu.map (modularBasePrimeRingEquiv p hp).symm.toRingHom

theorem actualModularStage_smooth_flat_surjective
    (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing) :
    Smooth (originalStageArithmeticMap (basePrime p hp).localRing i) ∧
    Flat (originalStageArithmeticMap (basePrime p hp).localRing i) ∧
    Surjective (originalStageArithmeticMap (basePrime p hp).localRing i) :=
  originalStageArithmeticMap_smooth_flat_surjective _ (modularBasePrime_three_isUnit p hp h5) i

end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.modularBasePrime_three_isUnit
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStage_smooth_flat_surjective
