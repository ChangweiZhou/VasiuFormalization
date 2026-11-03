import RequestProject.Reuse.MonicIntegerEtaleLocalMap
import RequestProject.Reuse.ResiduePointLocalResidueEquiv

noncomputable section
namespace VasiuICM
open IsLocalRing Polynomial
variable (R : Type*) [CommRing R] [IsLocalRing R]
variable (F : ℤ[X]) (hF : F.Monic) (a : R)
variable (ha : (F.map (Int.castRingHom R)).IsRoot a)
variable (hu : IsUnit ((F.map (Int.castRingHom R)).derivative.eval a))
variable (hs : Function.Surjective (monicIntegerEtaleResidueMap R F hF a ha hu))
local instance etaleLocalResiduePrime :
    (monicIntegerEtaleResiduePrime R F hF a ha hu).IsPrime :=
  monicIntegerEtaleResiduePrime_isPrime R F hF a ha hu

def monicIntegerEtaleLocalResidueEquiv :
    ResidueField (Localization.AtPrime (monicIntegerEtaleResiduePrime R F hF a ha hu)) ≃+*
      ResidueField R := by
  letI := monicIntegerEtaleResiduePrime_isMaximal R F hF a ha hu hs
  exact residuePointLocalResidueEquiv (monicIntegerEtaleRootMap R F hF a ha hu).toRingHom
    (monicIntegerEtaleResiduePrime R F hF a ha hu) rfl hs

theorem monicIntegerEtaleLocalResidueEquiv_residue
    (z : Localization.AtPrime (monicIntegerEtaleResiduePrime R F hF a ha hu)) :
    monicIntegerEtaleLocalResidueEquiv R F hF a ha hu hs (residue _ z) =
      residue R (monicIntegerEtaleLocalMap R F hF a ha hu z) := by
  letI := monicIntegerEtaleResiduePrime_isMaximal R F hF a ha hu hs
  exact residuePointLocalResidueEquiv_residue (monicIntegerEtaleRootMap R F hF a ha hu).toRingHom
    (monicIntegerEtaleResiduePrime R F hF a ha hu) rfl hs z
end VasiuICM
#print axioms VasiuICM.monicIntegerEtaleLocalResidueEquiv
#print axioms VasiuICM.monicIntegerEtaleLocalResidueEquiv_residue
