import RequestProject.Vasiu.UniversalPrescribedThreePowerAlgebraChoice
import RequestProject.Vasiu.UniversalThreePowerBasisTransition
import RequestProject.Vasiu.ThreePowerSectionTransitionArithmetic

/-! The ACTUAL unrefined adjacent transition carries the next prescribed
cut into the preceding one. This proves the two equations needed by its
universal property; no transition or alignment is supplied as an assumption. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def prescribedNextParameterMap (r : ℕ) :
    Spec (CommRingCat.of (prescribedThreePowerAlgebra R (r+1)).carrier) ⟶
      Spec (CommRingCat.of (threePowerBasisAlgebra R r).carrier) :=
  (prescribedThreePowerAlgebra R (r+1)).cutMap ≫
    Spec.map (CommRingCat.ofHom (threePowerBasisTransition R r).toRingHom)

theorem threePowerBasisTransition_over (r : ℕ) :
    Spec.map (CommRingCat.ofHom (threePowerBasisTransition R r).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) (threePowerBasisRing R r))) =
    Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) (threePowerBasisRing R (r+1)))) := by
  rw [← Spec.map_comp]
  congr 1
  ext a
  exact (threePowerBasisTransition R r).commutes a

theorem prescribedNextParameterMap_over (r : ℕ) :
    prescribedNextParameterMap R r ≫
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) (threePowerBasisRing R r))) =
    (prescribedThreePowerAlgebra R (r+1)).baseMap := by
  rw [prescribedNextParameterMap,Category.assoc,threePowerBasisTransition_over]
  rfl

theorem prescribedNextParameterMap_first (r : ℕ) :
    prescribedNextParameterMap R r ≫ (threePowerBasisAlgebra R r).first.val =
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        (prescribedThreePowerAlgebra R (r+1)).baseMap 3
        (prescribedThreePowerAlgebra R (r+1)).first).val := by
  rw [prescribedNextParameterMap,Category.assoc,(threePowerBasisTransition_spec R r).1]
  change (prescribedThreePowerAlgebra R (r+1)).cutMap ≫
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ 3 (threePowerBasisAlgebra R (r+1)).first).val = _
  rw [CommGroupSchemeOver.native_nsmul_val,CommGroupSchemeOver.native_nsmul_val]
  change (prescribedThreePowerAlgebra R (r+1)).cutMap ≫
      ((threePowerBasisAlgebra R (r+1)).first.val ≫ _) =
    ((prescribedThreePowerAlgebra R (r+1)).cutMap ≫
      (threePowerBasisAlgebra R (r+1)).first.val) ≫ _
  exact (Category.assoc _ _ _).symm

theorem prescribedNextParameterMap_second (r : ℕ) :
    prescribedNextParameterMap R r ≫ (threePowerBasisAlgebra R r).second.val =
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        (prescribedThreePowerAlgebra R (r+1)).baseMap 3
        (prescribedThreePowerAlgebra R (r+1)).second).val := by
  rw [prescribedNextParameterMap,Category.assoc,(threePowerBasisTransition_spec R r).2]
  change (prescribedThreePowerAlgebra R (r+1)).cutMap ≫
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ 3 (threePowerBasisAlgebra R (r+1)).second).val = _
  rw [CommGroupSchemeOver.native_nsmul_val,CommGroupSchemeOver.native_nsmul_val]
  change (prescribedThreePowerAlgebra R (r+1)).cutMap ≫
      ((threePowerBasisAlgebra R (r+1)).second.val ≫ _) =
    ((prescribedThreePowerAlgebra R (r+1)).cutMap ≫
      (threePowerBasisAlgebra R (r+1)).second.val) ≫ _
  exact (Category.assoc _ _ _).symm

theorem prescribedNextParameterMap_lower (r : ℕ) :
    (prescribedNextParameterMap R r ≫
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ (3^r) (threePowerBasisAlgebra R r).first).val =
      (prescribedNextParameterMap R r ≫ Spec.map (CommRingCat.ofHom
        (algebraMap (CoordinateRing R) (threePowerBasisRing R r)))) ≫
        (universalIntrinsicFirst R).val) ∧
    (prescribedNextParameterMap R r ≫
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ (3^r) (threePowerBasisAlgebra R r).second).val =
      (prescribedNextParameterMap R r ≫ Spec.map (CommRingCat.ofHom
        (algebraMap (CoordinateRing R) (threePowerBasisRing R r)))) ≫
        (universalIntrinsicSecond R).val) := by
  constructor
  · exact (universalAbelianScheme R).toCommGroupSchemeOver.prescribedLower_of_adjacentTransition
      _ _ (prescribedNextParameterMap R r) (prescribedNextParameterMap_over R r) r
      (prescribedThreePowerAlgebra R (r+1)).first (threePowerBasisAlgebra R r).first
      (universalIntrinsicFirst R) (prescribedNextParameterMap_first R r)
      (prescribedThreePowerAlgebra R (r+1)).first_lower
  · exact (universalAbelianScheme R).toCommGroupSchemeOver.prescribedLower_of_adjacentTransition
      _ _ (prescribedNextParameterMap R r) (prescribedNextParameterMap_over R r) r
      (prescribedThreePowerAlgebra R (r+1)).second (threePowerBasisAlgebra R r).second
      (universalIntrinsicSecond R) (prescribedNextParameterMap_second R r)
      (prescribedThreePowerAlgebra R (r+1)).second_lower

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedNextParameterMap_lower
