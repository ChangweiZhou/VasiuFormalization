import RequestProject.Vasiu.OriginalGenericBaseRatEquiv
import RequestProject.Reuse.AtPrimeFractionRingAlgebra

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The literal arithmetic AtPrime inclusion and the generic Ore inclusion
are the same morphism. No arithmetic algebra structure is replaced. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularLevelThreeGenericScheme
variable (p : ℕ) (hp : p.Prime)

theorem originalGenericInclusion_eq :
    Spec.map (CommRingCat.ofHom (algebraMap (basePrime p hp).localRing
      (FractionRing (basePrime p hp).localRing))) =
      ICMGeometry.genericInclusion (basePrime p hp).localRing := by
  unfold ICMGeometry.genericInclusion
  apply congrArg (fun f : (basePrime p hp).localRing →+*
      FractionRing (basePrime p hp).localRing => Spec.map (CommRingCat.ofHom f))
  ext x
  -- Mathlib v4.31: the two algebra structures on the fraction field agree.
  first
    | exact VasiuICM.AtPrimeFractionRingAlgebra.algebraMap_eq _ x
    | exact (VasiuICM.AtPrimeFractionRingAlgebra.algebraMap_eq _ x).symm

end VasiuICM
#print axioms VasiuICM.originalGenericInclusion_eq
