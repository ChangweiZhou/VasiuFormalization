import RequestProject.Vasiu.UniversalThreePowerBasisAlgebraChoice
import RequestProject.Vasiu.IntrinsicDrinfeldLowerBasisAffineTest

/-! Genuine adjacent higher-level transitions, classifying the tripled
universal markings on the SAME universal elliptic curve. These are unrefined
basis algebras; no prescribed level-three alignment or surjectivity is asserted. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

abbrev threePowerBasisRing (r : ℕ) := (threePowerBasisAlgebra R r).carrier

def threePowerLowerFirst (r : ℕ) : SchemeHomOver
    (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) (threePowerBasisRing R (r+1)))))
    (universalAbelianScheme R).hom :=
  (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul _ 3
    (threePowerBasisAlgebra R (r+1)).first

def threePowerLowerSecond (r : ℕ) : SchemeHomOver
    (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) (threePowerBasisRing R (r+1)))))
    (universalAbelianScheme R).hom :=
  (universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul _ 3
    (threePowerBasisAlgebra R (r+1)).second

theorem threePowerLower_isDrinfeldBasis (r : ℕ) :
    (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver (3^(r+1))
      (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) (threePowerBasisRing R (r+1)))))
      (threePowerLowerFirst R r) (threePowerLowerSecond R r) := by
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  letI : SmoothOfRelativeDimension 1 G.hom := projectiveCurveToBase_smoothOfRelativeDimension R
  letI : Etale (G.torsion (3^(r+1))).hom := universalAbelianScheme_torsion_etale R _ (by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using! (coordinateThree_isUnit R).pow (r+1))
  letI : Etale (G.torsion (3^((r+1)+1))).hom := universalAbelianScheme_torsion_etale R _ (by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using! (coordinateThree_isUnit R).pow ((r+1)+1))
  have hp : 0 < 3^(r+1) := Nat.pow_pos (by decide : 0 < 3)
  have hn : 2 ≤ 3^((r+1)+1) := by rw [pow_succ]; omega
  have hdvd : (3:ℕ)^(r+1) ∣ (3:ℕ)^((r+1)+1) := by
    rw [pow_succ]
    exact dvd_mul_right ((3:ℕ)^(r+1)) (3:ℕ)
  have hdiv : 3^((r+1)+1) / 3^(r+1) = 3 := by
    rw [pow_succ]
    exact Nat.mul_div_cancel_left 3 hp
  have h := CommGroupSchemeOver.IsDrinfeldBasisOver.lower_affineTest G
    (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) (threePowerBasisRing R (r+1)))))
    hn hdvd (threePowerBasisAlgebra R (r+1)).basis
  simpa only [hdiv,threePowerLowerFirst,threePowerLowerSecond,G] using! h

def threePowerBasisTransition (r : ℕ) :
    threePowerBasisRing R r →ₐ[CoordinateRing R] threePowerBasisRing R (r+1) :=
  (threePowerBasisAlgebra R r).classify (threePowerLowerFirst R r)
    (threePowerLowerSecond R r) (threePowerLower_isDrinfeldBasis R r)

theorem threePowerBasisTransition_spec (r : ℕ) :
    Spec.map (CommRingCat.ofHom (threePowerBasisTransition R r).toRingHom) ≫
      (threePowerBasisAlgebra R r).first.val = (threePowerLowerFirst R r).val ∧
    Spec.map (CommRingCat.ofHom (threePowerBasisTransition R r).toRingHom) ≫
      (threePowerBasisAlgebra R r).second.val = (threePowerLowerSecond R r).val :=
  (threePowerBasisAlgebra R r).classify_spec _ _ _

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.threePowerLower_isDrinfeldBasis
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.threePowerBasisTransition_spec
