import RequestProject.Reuse.MonicIntegerEtalePrimeContraction
import RequestProject.Reuse.MonicIntegerEtaleLocalMap
import RequestProject.Concrete.LocalizedIntegers

noncomputable section
namespace VasiuICM
open IsLocalRing Polynomial
variable (R : Type*) [CommRing R] [IsLocalRing R]
variable (F : ℤ[X]) (hF : F.Monic) (a : R)
variable (ha : (F.map (Int.castRingHom R)).IsRoot a)
variable (hu : IsUnit ((F.map (Int.castRingHom R)).derivative.eval a))
variable (p : ℕ) (hp : p.Prime) [CharP (ResidueField R) p]
local notation "B" => StandardEtalePair.Ring (monicIntegerEtalePair F hF)
local notation "q" => monicIntegerEtaleResiduePrime R F hF a ha hu
local notation "T" => Localization.AtPrime q
local instance intEtalePointPrime : (q).IsPrime := monicIntegerEtaleResiduePrime_isPrime R F hF a ha hu

theorem intLocalizedEtalePoint_complement :
    (intPrimeIdeal p hp).primeCompl ≤ (q).primeCompl.comap (algebraMap ℤ B) := by
  apply Localization.le_comap_primeCompl_iff.mpr
  exact le_of_eq (monicIntegerEtaleResiduePrime_comap_int R F hF a ha hu p)

def intLocalizedEtalePointMap : IntLocalizedAt p hp →+* T :=
  IsLocalization.map (M := (intPrimeIdeal p hp).primeCompl) T (algebraMap ℤ B)
    (intLocalizedEtalePoint_complement R F hF a ha hu p hp)

theorem intLocalizedEtalePointMap_algebraMap (n : ℤ) :
    intLocalizedEtalePointMap R F hF a ha hu p hp (algebraMap ℤ (IntLocalizedAt p hp) n) =
      algebraMap B T (algebraMap ℤ B n) := IsLocalization.map_eq _ n

theorem intLocalizedEtalePointMap_isLocalHom :
    IsLocalHom (intLocalizedEtalePointMap R F hF a ha hu p hp) := by
  refine IsLocalHom.mk ?_
  intro z hz
  obtain ⟨r,s,rfl⟩ := IsLocalization.exists_mk'_eq (intPrimeIdeal p hp).primeCompl z
  change IsUnit (IsLocalization.map T (algebraMap ℤ B)
    (intLocalizedEtalePoint_complement R F hF a ha hu p hp) _) at hz
  rw [IsLocalization.map_mk', IsLocalization.AtPrime.isUnit_mk'_iff] at hz
  rw [IsLocalization.AtPrime.isUnit_mk'_iff]
  intro hr
  apply hz
  change r ∈ (q).comap (algebraMap ℤ B)
  rw [monicIntegerEtaleResiduePrime_comap_int R F hF a ha hu p]
  exact hr
end VasiuICM
#print axioms VasiuICM.intLocalizedEtalePoint_complement
#print axioms VasiuICM.intLocalizedEtalePointMap
#print axioms VasiuICM.intLocalizedEtalePointMap_algebraMap
#print axioms VasiuICM.intLocalizedEtalePointMap_isLocalHom
