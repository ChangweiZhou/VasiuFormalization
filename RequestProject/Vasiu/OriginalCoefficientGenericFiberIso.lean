import RequestProject.Vasiu.OriginalGenericBaseRatEquiv
import RequestProject.Vasiu.LocalizedCoefficientTensorReceiver
import RequestProject.Vasiu.StandardModularIntegralLevelThreeAlgebra
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.AlgebraicGeometry.Pullbacks

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The target is the independently fixed rational presentation,
not a definition of the generic source in terms of the integral model. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.StandardModularLevelThreeGenericScheme
open ModularCurveLiteralSemantics StandardModularIntegralLevelThree
open StandardModularVa3ComparisonBase
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable (p : ℕ) (hp : p.Prime)


attribute [local instance] originalLocalRatAlgebra originalLocalRatFaithful

/-- The specified rational embedding, not a newly chosen embedding. -/
local instance originalLocalRatFraction : IsFractionRing ((basePrime p hp).localRing) ℚ := by
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := ℤ) z
  refine ⟨(x : ((basePrime p hp).localRing)), (y : ((basePrime p hp).localRing)), ?_⟩
  simpa using! hxy.symm

/-- Both scalar towers use the same existing coefficient comparison map. -/
local instance originalLocalRatCoordinateAlgebra : Algebra ((basePrime p hp).localRing) (CoordinateRing ℚ) :=
  ((algebraMap ℚ (CoordinateRing ℚ)).comp (localRingToRat p hp)).toAlgebra
local instance originalCoordinateRatAlgebra :
    Algebra (CoordinateRing ((basePrime p hp).localRing)) (CoordinateRing ℚ) :=
  (coordMap ((basePrime p hp).localRing) ℚ).toAlgebra

local instance (priority := 3000) chosenBaseCoeffSMul : SMul ((basePrime p hp).localRing) (CoordinateRing ((basePrime p hp).localRing)) :=
  (inferInstance : Algebra ((basePrime p hp).localRing) (CoordinateRing ((basePrime p hp).localRing))).toSMul


local instance (priority := 3000) chosenBaseFractionSMul : SMul ((basePrime p hp).localRing) (FractionRing ((basePrime p hp).localRing)) :=
  (inferInstance : Algebra ((basePrime p hp).localRing) (FractionRing ((basePrime p hp).localRing))).toSMul
local instance (priority := 3000) chosenBaseFractionModule : Module ((basePrime p hp).localRing) (FractionRing ((basePrime p hp).localRing)) :=
  @Algebra.toModule ((basePrime p hp).localRing) (FractionRing ((basePrime p hp).localRing)) _ _ (inferInstance : Algebra ((basePrime p hp).localRing) (FractionRing ((basePrime p hp).localRing)))

local instance (priority := 3000) chosenBaseRatCoeffSMul : SMul ((basePrime p hp).localRing) (CoordinateRing ℚ) :=
  (inferInstance : Algebra ((basePrime p hp).localRing) (CoordinateRing ℚ)).toSMul
local instance (priority := 3000) chosenBaseRatCoeffModule : Module ((basePrime p hp).localRing) (CoordinateRing ℚ) :=
  @Algebra.toModule ((basePrime p hp).localRing) (CoordinateRing ℚ) _ _ (inferInstance : Algebra ((basePrime p hp).localRing) (CoordinateRing ℚ))

local instance (priority := 3000) chosenRatCoeffSMul : SMul ℚ (CoordinateRing ℚ) :=
  (inferInstance : Algebra ℚ (CoordinateRing ℚ)).toSMul
local instance (priority := 3000) chosenRatCoeffModule : Module ℚ (CoordinateRing ℚ) :=
  @Algebra.toModule ℚ (CoordinateRing ℚ) _ _ (inferInstance : Algebra ℚ (CoordinateRing ℚ))

local instance (priority := 3000) chosenCoeffRatCoeffSMul : SMul (CoordinateRing ((basePrime p hp).localRing)) (CoordinateRing ℚ) :=
  (inferInstance : Algebra (CoordinateRing ((basePrime p hp).localRing)) (CoordinateRing ℚ)).toSMul
local instance (priority := 3000) chosenCoeffRatCoeffModule : Module (CoordinateRing ((basePrime p hp).localRing)) (CoordinateRing ℚ) :=
  @Algebra.toModule (CoordinateRing ((basePrime p hp).localRing)) (CoordinateRing ℚ) _ _ (inferInstance : Algebra (CoordinateRing ((basePrime p hp).localRing)) (CoordinateRing ℚ))

local instance originalLocalRatCoordinateTower : IsScalarTower ((basePrime p hp).localRing) ℚ (CoordinateRing ℚ) :=
  IsScalarTower.of_algebraMap_eq
    (R := (basePrime p hp).localRing) (S := ℚ) (A := CoordinateRing ℚ)
    (fun _ => rfl)
local instance originalCoordinateRatTower :
    IsScalarTower ((basePrime p hp).localRing) (CoordinateRing ((basePrime p hp).localRing)) (CoordinateRing ℚ) :=
  IsScalarTower.of_algebraMap_eq
    (R := (basePrime p hp).localRing)
    (S := CoordinateRing ((basePrime p hp).localRing)) (A := CoordinateRing ℚ)
    (fun x => (coordMap_algebraMap ((basePrime p hp).localRing) ℚ x).symm)

local instance originalCoefficientRatLocalization :
    IsLocalization (Algebra.algebraMapSubmonoid (CoordinateRing ((basePrime p hp).localRing))
      (nonZeroDivisors ((basePrime p hp).localRing))) (CoordinateRing ℚ) :=
  isLocalization_coordinateRing ((basePrime p hp).localRing) (nonZeroDivisors ((basePrime p hp).localRing)) ℚ

/-- The generic fibre of the original coefficient scheme, with its actual
arithmetic generic field, is the independently fixed rational level-three scheme. -/
def originalCoefficientGenericFiberIso :
    pullback
      (Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing) (CoordinateRing ((basePrime p hp).localRing)))))
      (Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing) (FractionRing ((basePrime p hp).localRing))))) ≅
      StandardModularFineLevelThreeScheme.scheme.left :=
  localizedCoefficientGenericFiberIso ((basePrime p hp).localRing) (CoordinateRing ((basePrime p hp).localRing)) (FractionRing ((basePrime p hp).localRing)) ℚ (CoordinateRing ℚ)
    (nonZeroDivisors ((basePrime p hp).localRing)) (originalGenericBaseRatEquiv p hp)

/-- Exact arithmetic generic-base compatibility; the rational target carries
`fixedGenericStructureMorphism`, not an arbitrary transported map. -/
theorem originalCoefficientGenericFiberIso_inv_over :
    (originalCoefficientGenericFiberIso p hp).inv ≫
      pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing) (CoordinateRing ((basePrime p hp).localRing)))))
        (Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing) (FractionRing ((basePrime p hp).localRing))))) =
      fixedGenericStructureMorphism p hp := by
  have he : (originalGenericBaseRatEquiv p hp).toRingHom = genericBaseToRat p hp :=
    RingHom.ext (originalGenericBaseRatEquiv_apply p hp)
  simpa only [he] using! localizedCoefficientGenericFiberIso_inv_over ((basePrime p hp).localRing) (CoordinateRing ((basePrime p hp).localRing)) (FractionRing ((basePrime p hp).localRing)) ℚ (CoordinateRing ℚ)
    (nonZeroDivisors ((basePrime p hp).localRing)) (originalGenericBaseRatEquiv p hp)


-- Mathlib v4.34: this proof needs the old project-wide transparency setting.
set_option backward.isDefEq.respectTransparency false in
theorem originalCoefficientGenericFiberIso_hom_over :
    (originalCoefficientGenericFiberIso p hp).hom ≫
      fixedGenericStructureMorphism p hp =
      pullback.snd
        (Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing) (CoordinateRing ((basePrime p hp).localRing)))))
        (Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing) (FractionRing ((basePrime p hp).localRing))))) := by
  rw [← originalCoefficientGenericFiberIso_inv_over p hp,
    Iso.hom_inv_id_assoc]

end VasiuICM.StandardModularLevelThreeGenericScheme

#print axioms VasiuICM.StandardModularLevelThreeGenericScheme.originalCoefficientGenericFiberIso
#print axioms VasiuICM.StandardModularLevelThreeGenericScheme.originalCoefficientGenericFiberIso_hom_over
