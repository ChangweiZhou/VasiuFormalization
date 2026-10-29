import RequestProject.Vasiu.MarkedNormalDiscriminantCube
import RequestProject.Vasiu.WeierstrassCubicIntrinsicThreeMarking

/-! The literal intrinsic full-three basis forces the original field
Weierstrass discriminant to be a cube. This is one-step divisibility only;
no 3^n iteration or good-reduction conclusion is asserted. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

theorem intrinsicThreeBasis_discriminant_is_cube
    (h3 : IsUnit (3 : K))
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (projectiveCommGroupScheme W).hom)
    (h : (projectiveCommGroupScheme W).IsDrinfeldBasisOver 3
      (𝟙 (Spec (CommRingCat.of K))) P Q) : ∃ z : K, W.Δ=z^3 := by
  obtain ⟨f,g,hf,hg,hD⟩ := exists_affineCoordinates_of_intrinsicThreeBasis W h3 P Q h
  exact coordinateLevelThree_discriminant_is_cube W (h3.mul W.isUnit_Δ)
    (affineCoordinateMarking W f g) hD

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.intrinsicThreeBasis_discriminant_is_cube
