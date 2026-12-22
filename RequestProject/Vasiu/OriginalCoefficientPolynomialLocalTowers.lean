import RequestProject.Vasiu.OriginalCoefficientPolynomialEtale
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.AtPrime.Basic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual coefficient prime-local maps over the polynomial parameter C. -/
noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable (p : Ideal (CoordinateRing R)) [p.IsPrime]

def coefficientParameterPrime : Ideal (Polynomial R) :=
  p.comap (algebraMap (Polynomial R) (CoordinateRing R))
instance coefficientParameterPrime_isPrime : (coefficientParameterPrime R p).IsPrime := by
  dsimp only [coefficientParameterPrime]
  infer_instance
abbrev CoefficientParameterLocalRing := Localization.AtPrime (coefficientParameterPrime R p)

def coefficientParameterLocalMap :
    CoefficientParameterLocalRing R p →+* Localization.AtPrime p :=
  Localization.localRingHom (coefficientParameterPrime R p) p
    (algebraMap (Polynomial R) (CoordinateRing R)) rfl
instance coefficientParameterLocalAlgebra :
    Algebra (CoefficientParameterLocalRing R p) (Localization.AtPrime p) :=
  (coefficientParameterLocalMap R p).toAlgebra
instance coefficientParameterLocal_isLocalHom : IsLocalHom (coefficientParameterLocalMap R p) := by
  dsimp only [coefficientParameterLocalMap]
  infer_instance
instance coefficientParameterLocalTower :
    IsScalarTower (Polynomial R) (CoefficientParameterLocalRing R p) (Localization.AtPrime p) :=
  IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap (Polynomial R) (Localization.AtPrime p) x =
      coefficientParameterLocalMap R p (algebraMap _ _ x)
    rw [coefficientParameterLocalMap, Localization.localRingHom_to_map]
    exact IsScalarTower.algebraMap_apply (Polynomial R) (CoordinateRing R)
      (Localization.AtPrime p) x

theorem coefficientParameterLocal_flat (h3 : IsUnit (3 : R)) :
    Module.Flat (CoefficientParameterLocalRing R p) (Localization.AtPrime p) := by
  letI := originalCoordinateRing_polynomialEtale R h3
  letI : Module.Flat (Polynomial R) (Localization.AtPrime p) := inferInstance
  exact (Module.flat_iff_of_isLocalization (CoefficientParameterLocalRing R p)
    (coefficientParameterPrime R p).primeCompl (Localization.AtPrime p)).mpr inferInstance

theorem coefficientParameterLocal_essFiniteType (h3 : IsUnit (3 : R)) :
    Algebra.EssFiniteType (CoefficientParameterLocalRing R p) (Localization.AtPrime p) := by
  letI := originalCoordinateRing_polynomialEtale R h3
  letI : Algebra.EssFiniteType (Polynomial R) (Localization.AtPrime p) :=
    Algebra.EssFiniteType.comp (Polynomial R) (CoordinateRing R) (Localization.AtPrime p)
  exact Algebra.EssFiniteType.of_comp (Polynomial R)
    (CoefficientParameterLocalRing R p) (Localization.AtPrime p)

theorem coefficientParameterLocal_formallyUnramified (h3 : IsUnit (3 : R)) :
    Algebra.FormallyUnramified (CoefficientParameterLocalRing R p) (Localization.AtPrime p) := by
  letI := originalCoordinateRing_polynomialEtale R h3
  letI : Algebra.FormallyUnramified (Polynomial R) (Localization.AtPrime p) :=
    Algebra.FormallyUnramified.comp (Polynomial R) (CoordinateRing R) (Localization.AtPrime p)
  exact Algebra.FormallyUnramified.of_restrictScalars (Polynomial R)
    (CoefficientParameterLocalRing R p) (Localization.AtPrime p)

theorem coefficientParameterLocal_map_maximalIdeal (h3 : IsUnit (3 : R)) :
    (IsLocalRing.maximalIdeal (CoefficientParameterLocalRing R p)).map
      (algebraMap (CoefficientParameterLocalRing R p) (Localization.AtPrime p)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
  letI := coefficientParameterLocal_essFiniteType R p h3
  letI := coefficientParameterLocal_formallyUnramified R p h3
  letI : IsLocalHom (algebraMap (CoefficientParameterLocalRing R p) (Localization.AtPrime p)) :=
    coefficientParameterLocal_isLocalHom R p
  exact Algebra.FormallyUnramified.map_maximalIdeal

end VasiuICM.StandardModularIntegralLevelThree
#print axioms VasiuICM.StandardModularIntegralLevelThree.coefficientParameterLocal_flat
#print axioms VasiuICM.StandardModularIntegralLevelThree.coefficientParameterLocal_map_maximalIdeal
