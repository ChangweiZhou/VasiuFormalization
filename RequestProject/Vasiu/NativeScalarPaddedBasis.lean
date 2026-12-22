import RequestProject.Vasiu.NativeCyclicUpperBasisLowerNormalization

/-! Both actual bases required for scalar padding are produced from one
original upper full basis: the reduced L-basis and the full b-torsion basis. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (L b : ℕ) [NeZero L] [NeZero b] (hL : 2≤L) (hb : 2≤b)
variable (hu : IsUnit ((L*(b*b) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hAB : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (L*(b*b)) (𝟙 _) A B)

include hu in
theorem nativeScalarPadded_level_unit : IsUnit (L:R) := by
  have hh := hu
  rw [Nat.cast_mul] at hh
  exact isUnit_of_mul_isUnit_left hh

include hu in
theorem nativeScalarPadded_scalar_unit : IsUnit (b:R) := by
  have hh := hu
  simp only [Nat.cast_mul] at hh
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hh)

include hL hu hAB in
theorem nativeScalarPadded_reduced_basis :
    (projectiveCommGroupScheme W).IsDrinfeldBasisOver L (𝟙 _) ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (b*b) A) ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (b*b) B) :=
  nativeCyclicUpperBasis_lower W L (b*b) hL hu A B hAB

include hb hu hAB in
theorem nativeScalarPadded_torsion_basis :
    (projectiveCommGroupScheme W).IsDrinfeldBasisOver b (𝟙 _) ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (L*b) A) ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (L*b) B) := by
  have hu' : IsUnit ((b*(L*b) : ℕ) : R) := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using! hu
  have hAB' : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (b*(L*b)) (𝟙 _) A B := by
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using! hAB
  exact nativeCyclicUpperBasis_lower W b (L*b) hb hu' A B hAB'

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPadded_reduced_basis
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPadded_torsion_basis
