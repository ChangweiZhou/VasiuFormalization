import RequestProject.Reuse.IntLocalizedEtalePointMap
import Mathlib.RingTheory.Unramified.LocalRing
import RequestProject.Concrete.LocalizedIntegerArithmetic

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
local notation "O" => IntLocalizedAt p hp
local instance intEtaleUnramifiedPrime : (q).IsPrime := monicIntegerEtaleResiduePrime_isPrime R F hF a ha hu

def intLocalizedEtalePointAlgebra : Algebra O T :=
  (intLocalizedEtalePointMap R F hF a ha hu p hp).toAlgebra
local instance intEtaleUnramifiedAlgebra : Algebra O T :=
  intLocalizedEtalePointAlgebra R F hF a ha hu p hp

local instance intEtaleIntegerSourceSMul : SMul ℤ O := (inferInstance : Algebra ℤ O).toSMul
local instance intEtaleIntegerTargetSMul : SMul ℤ T := (inferInstance : Algebra ℤ T).toSMul

def intLocalizedEtalePointTower : IsScalarTower ℤ O T :=
  IsScalarTower.of_algebraMap_eq fun n => by
    change algebraMap ℤ T n = intLocalizedEtalePointMap R F hF a ha hu p hp (algebraMap ℤ O n)
    rw [intLocalizedEtalePointMap_algebraMap]
    exact IsScalarTower.algebraMap_apply ℤ B T n
local instance intEtaleUnramifiedTower : IsScalarTower ℤ O T :=
  intLocalizedEtalePointTower R F hF a ha hu p hp

theorem intLocalizedEtalePoint_essFiniteType : Algebra.EssFiniteType O T := by
  letI := monicIntegerEtalePair_etale F hF
  letI : Algebra.EssFiniteType ℤ T := Algebra.EssFiniteType.comp ℤ B T
  exact Algebra.EssFiniteType.of_comp ℤ O T

theorem intLocalizedEtalePoint_formallyUnramified : Algebra.FormallyUnramified O T := by
  letI := monicIntegerEtalePair_etale F hF
  letI : Algebra.FormallyUnramified ℤ T := Algebra.FormallyUnramified.comp ℤ B T
  exact Algebra.FormallyUnramified.of_restrictScalars ℤ O T

theorem intLocalizedEtalePoint_map_maximalIdeal :
    (maximalIdeal O).map (algebraMap O T) = maximalIdeal T := by
  letI := intLocalizedEtalePoint_essFiniteType R F hF a ha hu p hp
  letI := intLocalizedEtalePoint_formallyUnramified R F hF a ha hu p hp
  letI : IsLocalHom (algebraMap O T) := intLocalizedEtalePointMap_isLocalHom R F hF a ha hu p hp
  exact Algebra.FormallyUnramified.map_maximalIdeal
include hp in
theorem intLocalizedEtalePoint_maximalIdeal :
    maximalIdeal T = Ideal.span {(p : T)} := by
  rw [← intLocalizedEtalePoint_map_maximalIdeal R F hF a ha hu p hp,
    intLocalizedAt_maximalIdeal]
  simp only [Ideal.map_span, Set.image_singleton, map_natCast]

end VasiuICM
#print axioms VasiuICM.intLocalizedEtalePointAlgebra
#print axioms VasiuICM.intLocalizedEtalePointTower
#print axioms VasiuICM.intLocalizedEtalePoint_essFiniteType
#print axioms VasiuICM.intLocalizedEtalePoint_formallyUnramified
#print axioms VasiuICM.intLocalizedEtalePoint_map_maximalIdeal

#print axioms VasiuICM.intLocalizedEtalePoint_maximalIdeal
