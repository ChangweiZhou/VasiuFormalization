import RequestProject.Vasiu.UniversalThreePowerBasisTransition

/-! The actual universal higher marking lowered to level three, on the
same coefficient test and the same elliptic family. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem threePowerBasis_lowerThree (r : ℕ) :
    let C := threePowerBasisAlgebra R r
    let G := (universalAbelianScheme R).toCommGroupSchemeOver
    let t := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C.carrier))
    G.IsDrinfeldBasisOver 3 t
      (G.toAnthropicRelativeGroupLaw.nsmul t (3^r) C.first)
      (G.toAnthropicRelativeGroupLaw.nsmul t (3^r) C.second) := by
  let C := threePowerBasisAlgebra R r
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  let t := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C.carrier))
  letI : SmoothOfRelativeDimension 1 G.hom := projectiveCurveToBase_smoothOfRelativeDimension R
  letI : Etale (G.torsion 3).hom := universalAbelianScheme_torsion_etale R 3
    (by simpa only [Nat.cast_ofNat] using! coordinateThree_isUnit R)
  letI : Etale (G.torsion (3^(r+1))).hom := universalAbelianScheme_torsion_etale R _ (by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using! (coordinateThree_isUnit R).pow (r+1))
  have hp : 0 < (3:ℕ)^r := Nat.pow_pos (by decide : 0 < 3)
  have hn : 2 ≤ (3:ℕ)^(r+1) := by rw [pow_succ]; omega
  have hdvd : (3:ℕ) ∣ (3:ℕ)^(r+1) := by
    rw [pow_succ]
    exact dvd_mul_left (3:ℕ) ((3:ℕ)^r)
  have hdiv : (3:ℕ)^(r+1)/3 = (3:ℕ)^r := by
    rw [pow_succ]
    omega
  have h := CommGroupSchemeOver.IsDrinfeldBasisOver.lower_affineTest G t hn hdvd C.basis
  simpa only [hdiv] using! h

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.threePowerBasis_lowerThree
