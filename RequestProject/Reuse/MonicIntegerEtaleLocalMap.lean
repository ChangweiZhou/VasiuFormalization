import RequestProject.Reuse.MonicIntegerEtaleResiduePoint
import RequestProject.Reuse.ResiduePointLocalMap

noncomputable section
namespace VasiuICM
open IsLocalRing Polynomial
variable (R : Type*) [CommRing R] [IsLocalRing R]
variable (F : ℤ[X]) (hF : F.Monic) (a : R)
variable (ha : (F.map (Int.castRingHom R)).IsRoot a)
variable (hu : IsUnit ((F.map (Int.castRingHom R)).derivative.eval a))
local instance etaleLocalPointPrime :
    (monicIntegerEtaleResiduePrime R F hF a ha hu).IsPrime :=
  monicIntegerEtaleResiduePrime_isPrime R F hF a ha hu

def monicIntegerEtaleLocalMap :
    Localization.AtPrime (monicIntegerEtaleResiduePrime R F hF a ha hu) →+* R :=
  residuePointLocalMap (monicIntegerEtaleRootMap R F hF a ha hu).toRingHom
    (monicIntegerEtaleResiduePrime R F hF a ha hu) rfl

theorem monicIntegerEtaleLocalMap_algebraMap (s : (monicIntegerEtalePair F hF).Ring) :
    monicIntegerEtaleLocalMap R F hF a ha hu (algebraMap _ _ s) =
      monicIntegerEtaleRootMap R F hF a ha hu s :=
  residuePointLocalMap_algebraMap (monicIntegerEtaleRootMap R F hF a ha hu).toRingHom
    (monicIntegerEtaleResiduePrime R F hF a ha hu) rfl s

theorem monicIntegerEtaleLocalMap_root :
    monicIntegerEtaleLocalMap R F hF a ha hu
      (algebraMap _ _ (monicIntegerEtalePair F hF).X) = a := by
  rw [monicIntegerEtaleLocalMap_algebraMap, monicIntegerEtaleRootMap_root]

theorem monicIntegerEtaleLocalMap_isLocalHom :
    IsLocalHom (monicIntegerEtaleLocalMap R F hF a ha hu) :=
  residuePointLocalMap_isLocalHom (monicIntegerEtaleRootMap R F hF a ha hu).toRingHom
    (monicIntegerEtaleResiduePrime R F hF a ha hu) rfl
end VasiuICM
#print axioms VasiuICM.monicIntegerEtaleLocalMap
#print axioms VasiuICM.monicIntegerEtaleLocalMap_algebraMap
#print axioms VasiuICM.monicIntegerEtaleLocalMap_root
#print axioms VasiuICM.monicIntegerEtaleLocalMap_isLocalHom
