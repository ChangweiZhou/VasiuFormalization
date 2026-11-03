import RequestProject.Reuse.WittEtaleCompletedMap
import RequestProject.Reuse.CompletionPrincipalNatPowersInjection
import RequestProject.Reuse.IntLocalizedEtalePointUnramified
import RequestProject.Reuse.AdicCompletionRingMap

noncomputable section
namespace VasiuICM
open Polynomial IsLocalRing
variable (R : Type*) [CommRing R] [IsLocalRing R]
variable (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p]
variable (F : ℤ[X]) (hF : F.Monic) (a : R)
variable (ha : (F.map (Int.castRingHom R)).IsRoot a)
variable (hu : IsUnit ((F.map (Int.castRingHom R)).derivative.eval a))
variable (w : WittVector p (ResidueField R))
variable (hw : (F.map (Int.castRingHom (WittVector p (ResidueField R)))).IsRoot w)
variable (hwu : IsUnit ((F.map (Int.castRingHom (WittVector p (ResidueField R)))).derivative.eval w))
variable (hc : WittVector.constantCoeff w = residue R a)
local instance wittCompletedInjectionOriginalPrime :
    (monicIntegerEtaleResiduePrime R F hF a ha hu).IsPrime :=
  monicIntegerEtaleResiduePrime_isPrime R F hF a ha hu
local notation "q" => monicIntegerEtaleResiduePrime R F hF a ha hu
local notation "T" => Localization.AtPrime q

variable [PerfectRing (ResidueField R) p]
local notation "W" => WittVector p (ResidueField R)

theorem wittEtaleCompletedMap_injective :
    Function.Injective (wittEtaleCompletedMap R p F hF a ha hu w hw hwu hc) := by
  have hm := intLocalizedEtalePoint_maximalIdeal R F hF a ha hu p (Fact.out : p.Prime)
  exact completionPrincipal_natPowersMap_injective T W p hm
    (wittEtaleCompletedMap R p F hF a ha hu w hw hwu hc)
    (fun n => pow_ne_zero n (WittVector.p_nonzero p (ResidueField R)))
end VasiuICM
#print axioms VasiuICM.wittEtaleCompletedMap_injective
