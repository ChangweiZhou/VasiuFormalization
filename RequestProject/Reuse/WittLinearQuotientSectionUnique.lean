import RequestProject.Reuse.WittFiniteResidueSectionUnique
import RequestProject.Reuse.WittLinearQuotientLocalIdeal
import RequestProject.Reuse.WittLinearQuotientPrimeRegular
import Mathlib.RingTheory.PowerSeries.Ideal

-- Mathlib v4.31: instance search for these iterated tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these iterated tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "S" => MvPowerSeries (Fin 2) W
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "Q" => S ⧸ Ideal.span {E}

theorem wittLinearQuotient_isNoetherianRing : IsNoetherianRing Q := by
  -- Mathlib v4.31: route the Noetherian instance through the DVR structure explicitly.
  haveI hW : IsNoetherianRing W :=
    @PrincipalIdealRing.isNoetherianRing _ _
      (WittVector.isDiscreteValuationRing (p := p) (k := k)).toIsPrincipalIdealRing
  haveI hN : IsNoetherianRing (PowerSeries W) := inferInstance
  exact isNoetherianRing_of_ringEquiv (PowerSeries W) (finTwoLinearQuotientEquiv p k).symm

theorem wittLinearQuotientSection_unique [Fintype k]
    (s : W →+* WittVector p Q)
    (hs : (WittVector.map (wittLinearQuotientResidue p k)).comp s = RingHom.id W) :
    s = wittFullCoefficientSection p k := by
  letI : IsLocalRing Q := wittLinearQuotient_isLocalRing p k
  letI : IsNoetherianRing Q := wittLinearQuotient_isNoetherianRing p k
  apply wittFiniteResidueSection_unique p Q k (wittLinearQuotient_prime_regular p k)
    (wittLinearQuotientResidue p k) _ s (wittFullCoefficientSection p k) hs
    (wittFullCoefficientSection_splitting p k)
  rw [wittLinearQuotientResidue_kernel, wittLinearQuotient_maximalIdeal]

end VasiuICM
