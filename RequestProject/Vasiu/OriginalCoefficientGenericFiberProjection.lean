import RequestProject.Vasiu.OriginalCoefficientGenericFiberIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
section
variable (R A K L B : Type) [CommRing R] [CommRing A] [CommRing K]
  [CommRing L] [CommRing B] [Algebra R A] [Algebra R K] [Algebra R L]
  [Algebra R B] [Algebra A B] [Algebra L B]
  [IsScalarTower R A B] [IsScalarTower R L B]
  (M : Submonoid R) [IsLocalization M L]
  [IsLocalization (Algebra.algebraMapSubmonoid A M) B] (e : K ≃ₐ[R] L)

 theorem localizedCoefficientGenericFiberIso_inv_fst :
    (localizedCoefficientGenericFiberIso R A K L B M e).inv ≫
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R K))) =
      Spec.map (CommRingCat.ofHom (algebraMap A B)) := by
  rw [localizedCoefficientGenericFiberIso, Iso.trans_inv, Category.assoc,
    pullbackSpecIso_inv_fst]
  change Spec.map (CommRingCat.ofHom
      (localizedCoefficientTensorEquiv R A K L B M e).toRingHom) ≫
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) = _
  rw [← Spec.map_comp]
  congr 1
  ext a
  simp [localizedCoefficientTensorEquiv_tmul]
end

namespace StandardModularLevelThreeGenericScheme
open ModularCurveLiteralSemantics StandardModularIntegralLevelThree
attribute [local instance] MvPolynomial.algebraMvPolynomial
attribute [local instance] originalLocalRatAlgebra originalLocalRatFaithful originalLocalRatFraction
attribute [local instance] originalLocalRatCoordinateAlgebra originalCoordinateRatAlgebra
attribute [local instance 3000] chosenBaseCoeffSMul chosenBaseFractionSMul chosenBaseFractionModule
attribute [local instance 3000] chosenBaseRatCoeffSMul chosenBaseRatCoeffModule
attribute [local instance 3000] chosenRatCoeffSMul chosenRatCoeffModule
attribute [local instance 3000] chosenCoeffRatCoeffSMul chosenCoeffRatCoeffModule
attribute [local instance] originalLocalRatCoordinateTower originalCoordinateRatTower
attribute [local instance] originalCoefficientRatLocalization
variable (p : ℕ) (hp : p.Prime)

 theorem originalCoefficientGenericFiberIso_inv_fst :
    (originalCoefficientGenericFiberIso p hp).inv ≫
      pullback.fst
        (Spec.map (CommRingCat.ofHom (algebraMap (basePrime p hp).localRing
          (CoordinateRing (basePrime p hp).localRing))))
        (Spec.map (CommRingCat.ofHom (algebraMap (basePrime p hp).localRing
          (FractionRing (basePrime p hp).localRing)))) =
      Spec.map (CommRingCat.ofHom (coordMap (basePrime p hp).localRing ℚ)) :=
  localizedCoefficientGenericFiberIso_inv_fst (basePrime p hp).localRing
    (CoordinateRing (basePrime p hp).localRing) (FractionRing (basePrime p hp).localRing)
    ℚ (CoordinateRing ℚ) (nonZeroDivisors (basePrime p hp).localRing)
    (originalGenericBaseRatEquiv p hp)

 theorem originalCoefficientGeneric_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (coordMap (basePrime p hp).localRing ℚ)))
      (fixedGenericStructureMorphism p hp)
      (Spec.map (CommRingCat.ofHom (algebraMap (basePrime p hp).localRing
        (CoordinateRing (basePrime p hp).localRing))))
      (Spec.map (CommRingCat.ofHom (algebraMap (basePrime p hp).localRing
        (FractionRing (basePrime p hp).localRing)))) := by
  let e := originalCoefficientGenericFiberIso p hp
  apply IsPullback.of_iso_pullback _ e.symm
  · exact originalCoefficientGenericFiberIso_inv_fst p hp
  · exact originalCoefficientGenericFiberIso_inv_over p hp
  · constructor
    rw [← originalCoefficientGenericFiberIso_inv_fst p hp,
      ← originalCoefficientGenericFiberIso_inv_over p hp, Category.assoc,
      pullback.condition, Category.assoc]
end StandardModularLevelThreeGenericScheme
end VasiuICM
#print axioms VasiuICM.StandardModularLevelThreeGenericScheme.originalCoefficientGenericFiberIso_inv_fst
#print axioms VasiuICM.StandardModularLevelThreeGenericScheme.originalCoefficientGeneric_isPullback
