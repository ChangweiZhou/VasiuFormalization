import RequestProject.Reuse.IntLocalizedEtalePointUnramified
import RequestProject.Vasiu.StandardModularReflexPrimeBase

noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing Polynomial
variable (p : ℕ) (hp : p.Prime)
variable (R : Type*) [CommRing R] [IsLocalRing R] [CharP (ResidueField R) p]
variable (F : ℤ[X]) (hF : F.Monic) (a : R)
variable (ha : (F.map (Int.castRingHom R)).IsRoot a)
variable (hu : IsUnit ((F.map (Int.castRingHom R)).derivative.eval a))
local notation "O" => ReflexPrimeDatum.localRing (basePrime p hp)
local notation "q" => monicIntegerEtaleResiduePrime R F hF a ha hu
local notation "T" => Localization.AtPrime q
local instance modularEtalePointPrime : (q).IsPrime := monicIntegerEtaleResiduePrime_isPrime R F hF a ha hu

def modularEtalePointBaseMap : O →+* T :=
  (intLocalizedEtalePointMap R F hF a ha hu p hp).comp (modularBasePrimeRingEquiv p hp).toRingHom

theorem modularEtalePointBaseMap_isLocalHom :
    IsLocalHom (modularEtalePointBaseMap p hp R F hF a ha hu) := by
  letI := intLocalizedEtalePointMap_isLocalHom R F hF a ha hu p hp
  refine IsLocalHom.mk ?_
  intro z hz
  apply (isUnit_map_iff (modularBasePrimeRingEquiv p hp) z).mp
  exact isUnit_of_map_unit (intLocalizedEtalePointMap R F hF a ha hu p hp) _ hz

theorem modularEtalePointBaseMap_target (b : O →+* R) :
    (monicIntegerEtaleLocalMap R F hF a ha hu).comp
      (modularEtalePointBaseMap p hp R F hF a ha hu) = b := by
  have h : ((monicIntegerEtaleLocalMap R F hF a ha hu).comp
      (intLocalizedEtalePointMap R F hF a ha hu p hp)) =
        b.comp (modularBasePrimeRingEquiv p hp).symm.toRingHom := by
    apply IsLocalization.ringHom_ext (intPrimeIdeal p hp).primeCompl
    ext n
    simp
  ext z
  have hz := RingHom.congr_fun h ((modularBasePrimeRingEquiv p hp) z)
  change monicIntegerEtaleLocalMap R F hF a ha hu
    (intLocalizedEtalePointMap R F hF a ha hu p hp ((modularBasePrimeRingEquiv p hp) z)) =
      b ((modularBasePrimeRingEquiv p hp).symm ((modularBasePrimeRingEquiv p hp) z)) at hz
  rw [RingEquiv.symm_apply_apply] at hz
  exact hz
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.modularEtalePointBaseMap
#print axioms VasiuICM.StandardModularIntegralComponentBase.modularEtalePointBaseMap_isLocalHom
#print axioms VasiuICM.StandardModularIntegralComponentBase.modularEtalePointBaseMap_target
