import RequestProject.Reuse.WittEtaleCompletedSurjection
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
local instance wittCompletedEquivOriginalPrime :
    (monicIntegerEtaleResiduePrime R F hF a ha hu).IsPrime :=
  monicIntegerEtaleResiduePrime_isPrime R F hF a ha hu
local notation "q" => monicIntegerEtaleResiduePrime R F hF a ha hu
local notation "T" => Localization.AtPrime q

variable [PerfectRing (ResidueField R) p]
local notation "W" => WittVector p (ResidueField R)

variable (hs : Function.Surjective (monicIntegerEtaleResidueMap R F hF a ha hu))

def wittEtaleCompletedEquiv : AdicCompletion (maximalIdeal T) T ≃+* W :=
  RingEquiv.ofBijective (wittEtaleCompletedMap R p F hF a ha hu w hw hwu hc)
    ⟨wittEtaleCompletedMap_injective R p F hF a ha hu w hw hwu hc,
      wittEtaleCompletedMap_surjective R p F hF a ha hu w hw hwu hc hs⟩

@[simp]
theorem wittEtaleCompletedEquiv_toRingHom :
    (wittEtaleCompletedEquiv R p F hF a ha hu w hw hwu hc hs).toRingHom =
      wittEtaleCompletedMap R p F hF a ha hu w hw hwu hc := rfl

@[simp]
theorem wittEtaleCompletedEquiv_of (z : T) :
    wittEtaleCompletedEquiv R p F hF a ha hu w hw hwu hc hs
      (AdicCompletion.of (maximalIdeal T) T z) =
      wittEtalePointLocalMap R p F hF a ha hu w hw hwu hc z :=
  wittEtaleCompletedMap_of R p F hF a ha hu w hw hwu hc z
end VasiuICM
#print axioms VasiuICM.wittEtaleCompletedEquiv
#print axioms VasiuICM.wittEtaleCompletedEquiv_toRingHom
#print axioms VasiuICM.wittEtaleCompletedEquiv_of
