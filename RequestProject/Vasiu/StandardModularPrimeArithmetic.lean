import RequestProject.Vasiu.StandardModularReflexPrimeBase
import RequestProject.Concrete.LocalizedIntegerUniformizerPower

noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing
variable (p : ℕ) (hp : p.Prime)

theorem modularBasePrime_charZero : CharZero (basePrime p hp).localRing := by
  letI := intLocalizedAt_charZero p hp
  exact charZero_of_injective_ringHom (f := (modularBasePrimeRingEquiv p hp).symm.toRingHom) (modularBasePrimeRingEquiv p hp).symm.injective

theorem modularBasePrime_discreteValuationRing :
    IsDiscreteValuationRing (basePrime p hp).localRing := by
  letI := intLocalizedAt_discreteValuationRing p hp
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (modularBasePrimeRingEquiv p hp).symm

theorem modularBasePrime_residue_charP :
    CharP (ResidueField (basePrime p hp).localRing) p := by
  letI := intLocalizedAt_residue_charP p hp
  exact charP_of_injective_ringHom
    (ResidueField.mapEquiv (modularBasePrimeRingEquiv p hp).symm).injective p

theorem modularBasePrime_maximalIdeal :
    maximalIdeal (basePrime p hp).localRing =
      Ideal.span {(p : (basePrime p hp).localRing)} := by
  let e := modularBasePrimeRingEquiv p hp
  have he : (maximalIdeal (IntLocalizedAt p hp)).comap e.toRingHom =
      maximalIdeal (basePrime p hp).localRing := by
    ext x
    exact not_iff_not.mpr (isUnit_map_iff e x)
  rw [← he, intLocalizedAt_maximalIdeal]
  have hm : (Ideal.span {(p : (basePrime p hp).localRing)}).map e.toRingHom =
      Ideal.span {(p : IntLocalizedAt p hp)} := by
    simp only [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [← hm]
  exact Ideal.comap_map_of_bijective e.toRingHom e.bijective

end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.modularBasePrime_maximalIdeal
