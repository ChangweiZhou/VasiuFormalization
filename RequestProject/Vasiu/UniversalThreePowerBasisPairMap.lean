import RequestProject.Vasiu.NativeBasisTorsionPairMap
import RequestProject.Vasiu.UniversalThreePowerBasisAlgebraChoice

/-! The chosen representing algebra maps canonically to the ACTUAL torsion-pair
scheme, with unchanged first/second sections and coefficient structure.
The classifier readback is an equality of these literal parameter maps. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

 theorem threePowerLevel_two_le (r : ℕ) : 2 ≤ 3^(r+1) := by
  have hp : 0 < (3:ℕ)^r := pow_pos (by decide) r
  rw [pow_succ]
  omega

 def threePowerBasisPairMap (r : ℕ) :
    Spec (CommRingCat.of (threePowerBasisAlgebra R r).carrier) ⟶
      ((universalAbelianScheme R).toCommGroupSchemeOver).torsionPair (3^(r+1)) :=
  ((universalAbelianScheme R).toCommGroupSchemeOver).basisTorsionPairMap
    (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R)
      (threePowerBasisAlgebra R r).carrier)))
    (threePowerLevel_two_le r) (threePowerBasisAlgebra R r).first
    (threePowerBasisAlgebra R r).second (threePowerBasisAlgebra R r).basis

 @[reassoc] theorem threePowerBasisPairMap_first (r : ℕ) :
    threePowerBasisPairMap R r ≫ (((universalAbelianScheme R).toCommGroupSchemeOver).torsionPairFirst (3^(r+1))).val =
      (threePowerBasisAlgebra R r).first.val :=
  ((universalAbelianScheme R).toCommGroupSchemeOver).basisTorsionPairMap_first _ _ _ _ _

 @[reassoc] theorem threePowerBasisPairMap_second (r : ℕ) :
    threePowerBasisPairMap R r ≫ (((universalAbelianScheme R).toCommGroupSchemeOver).torsionPairSecond (3^(r+1))).val =
      (threePowerBasisAlgebra R r).second.val :=
  ((universalAbelianScheme R).toCommGroupSchemeOver).basisTorsionPairMap_second _ _ _ _ _

 @[reassoc] theorem threePowerBasisPairMap_over (r : ℕ) :
    threePowerBasisPairMap R r ≫ ((universalAbelianScheme R).toCommGroupSchemeOver).torsionPairBase (3^(r+1)) =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R)
        (threePowerBasisAlgebra R r).carrier)) :=
  ((universalAbelianScheme R).toCommGroupSchemeOver).basisTorsionPairMap_over _ _ _ _ _

 theorem threePowerBasisPairMap_classify (r : ℕ)
    {T : Type} [CommRing T] [Algebra (CoordinateRing R) T]
    (P Q : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T))) ((universalAbelianScheme R).toCommGroupSchemeOver).hom)
    (hb : ((universalAbelianScheme R).toCommGroupSchemeOver).IsDrinfeldBasisOver (3^(r+1))
      (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T))) P Q) :
    Spec.map (CommRingCat.ofHom
        ((threePowerBasisAlgebra R r).classify P Q hb).toRingHom) ≫
      threePowerBasisPairMap R r =
    ((universalAbelianScheme R).toCommGroupSchemeOver).basisTorsionPairMap _ (threePowerLevel_two_le r) P Q hb := by
  apply ((universalAbelianScheme R).toCommGroupSchemeOver).basisTorsionPairMap_unique
  · rw [Category.assoc, threePowerBasisPairMap_first]
    exact ((threePowerBasisAlgebra R r).classify_spec P Q hb).1
  · rw [Category.assoc, threePowerBasisPairMap_second]
    exact ((threePowerBasisAlgebra R r).classify_spec P Q hb).2

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.threePowerBasisPairMap_over
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.threePowerBasisPairMap_classify
