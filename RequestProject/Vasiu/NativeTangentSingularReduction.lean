import RequestProject.Vasiu.NativeThreeTorsionIntegralNormalization
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! A chosen actual singular residue point forces the normalized a3 into the
maximal ideal. Neither coordinate is assumed to vanish in the residue field.
This does not produce the singular-reducing torsion point. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.NativeThreeTorsionTangentNormalization
open WeierstrassCurve

lemma tangent_aThree_residue_zero {R k : Type*} [CommRing R] [Field k]
    (f : R →+* k) (W : WeierstrassCurve R) (x s y : R)
    (he : (W.map f).toAffine.Equation (f x) (f y))
    (hsing : ¬ (W.map f).toAffine.Nonsingular (f x) (f y)) :
    f (integralTangentChange x s y • W).a₃ = 0 := by
  have hd : (W.map f).toAffine.polynomialY.evalEval (f x) (f y) = 0 := by
    by_contra hn
    exact hsing ⟨he, Or.inr hn⟩
  rw [Affine.evalEval_polynomialY] at hd
  have hmap2 : f (2 : R) = (2 : k) := map_natCast f 2
  have hd' : 2 * f y + f W.a₁ * f x + f W.a₃ = 0 := hd
  simpa [integralTangentChange, variableChange_a₃, hmap2, mul_comm,
    add_comm, add_left_comm, add_assoc] using hd'

lemma tangent_aThree_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    (W : WeierstrassCurve R) (x s y : R)
    (he : (W.map (IsLocalRing.residue R)).toAffine.Equation
      (IsLocalRing.residue R x) (IsLocalRing.residue R y))
    (hsing : ¬ (W.map (IsLocalRing.residue R)).toAffine.Nonsingular
      (IsLocalRing.residue R x) (IsLocalRing.residue R y)) :
    (integralTangentChange x s y • W).a₃ ∈ IsLocalRing.maximalIdeal R :=
  (IsLocalRing.residue_eq_zero_iff _).mp
    (tangent_aThree_residue_zero (IsLocalRing.residue R) W x s y he hsing)

end VasiuICM.NativeThreeTorsionTangentNormalization
#print axioms VasiuICM.NativeThreeTorsionTangentNormalization.tangent_aThree_residue_zero
#print axioms VasiuICM.NativeThreeTorsionTangentNormalization.tangent_aThree_mem_maximalIdeal
