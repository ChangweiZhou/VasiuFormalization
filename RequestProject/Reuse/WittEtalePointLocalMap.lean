import RequestProject.Reuse.WittEtaleResidueReadback
import RequestProject.Reuse.MonicIntegerEtaleLocalMap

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
local instance wittPointOriginalPrime :
    (monicIntegerEtaleResiduePrime R F hF a ha hu).IsPrime :=
  monicIntegerEtaleResiduePrime_isPrime R F hF a ha hu
local notation "q" => monicIntegerEtaleResiduePrime R F hF a ha hu
local notation "T" => Localization.AtPrime q

include hc in
theorem wittEtalePoint_denominator_isUnit (s : (q).primeCompl) :
    IsUnit (monicIntegerEtaleRootMap _ F hF w hw hwu s) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change WittVector.constantCoeff (monicIntegerEtaleRootMap _ F hF w hw hwu s) ≠ 0
  have he := congrFun (congrArg DFunLike.coe
    (wittEtale_constantCoeff_map R p F hF a ha hu w hw hwu hc)) (s : (monicIntegerEtalePair F hF).Ring)
  change WittVector.constantCoeff (monicIntegerEtaleRootMap _ F hF w hw hwu s) =
    monicIntegerEtaleResidueMap R F hF a ha hu s at he
  rw [he]
  exact s.property

def wittEtalePointLocalMap : T →+* WittVector p (ResidueField R) :=
  IsLocalization.lift (S := T)
    (wittEtalePoint_denominator_isUnit R p F hF a ha hu w hw hwu hc)

theorem wittEtalePointLocalMap_algebraMap (s : (monicIntegerEtalePair F hF).Ring) :
    wittEtalePointLocalMap R p F hF a ha hu w hw hwu hc
      (algebraMap _ T s) = monicIntegerEtaleRootMap _ F hF w hw hwu s :=
  IsLocalization.lift_eq _ _

theorem wittEtalePointLocalMap_constantCoeff :
    (WittVector.constantCoeff : WittVector p (ResidueField R) →+* ResidueField R).comp
      (wittEtalePointLocalMap R p F hF a ha hu w hw hwu hc) =
      (residue R).comp (monicIntegerEtaleLocalMap R F hF a ha hu) := by
  apply IsLocalization.ringHom_ext (q).primeCompl
  ext s
  change WittVector.constantCoeff (wittEtalePointLocalMap R p F hF a ha hu w hw hwu hc
    (algebraMap _ T s)) = residue R (monicIntegerEtaleLocalMap R F hF a ha hu (algebraMap _ T s))
  rw [wittEtalePointLocalMap_algebraMap, monicIntegerEtaleLocalMap_algebraMap]
  exact congrFun (congrArg DFunLike.coe
    (wittEtale_constantCoeff_map R p F hF a ha hu w hw hwu hc)) s
end VasiuICM
#print axioms VasiuICM.wittEtalePoint_denominator_isUnit
#print axioms VasiuICM.wittEtalePointLocalMap
#print axioms VasiuICM.wittEtalePointLocalMap_algebraMap
#print axioms VasiuICM.wittEtalePointLocalMap_constantCoeff
