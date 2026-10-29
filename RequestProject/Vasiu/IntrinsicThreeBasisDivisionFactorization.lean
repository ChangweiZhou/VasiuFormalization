import RequestProject.Vasiu.IntrinsicThreeBasisFourAffineRoots
import RequestProject.Vasiu.NativeThreeDivisionFourRoots

/-! Actual full intrinsic level-three basis produces the native polynomial
factorization, retaining each of the four original affine section maps. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian Polynomial
namespace VasiuICM.WeierstrassCubic
variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

theorem intrinsicThreeBasis_division_factorization
    (h3 : IsUnit (3 : K))
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (projectiveCommGroupScheme W).hom)
    (h : (projectiveCommGroupScheme W).IsDrinfeldBasisOver 3
      (𝟙 (Spec (CommRingCat.of K))) P Q) :
    ∃ f : Fin 4 → (AffineCoordinateRing W →ₐ[K] K),
      (∀ i, affineAlgSection W (f i) =
        ((projectiveCommGroupScheme W).threeFourSection P Q i).val) ∧
      (∀ i, W.toAffine.Equation (f i (affineX W)) (f i (affineY W))) ∧
      (∀ i, W.Ψ₃.eval (f i (affineX W)) = 0) ∧
      Function.Injective (fun i => f i (affineX W)) ∧
      W.Ψ₃ = C 3 * ∏ i : Fin 4, (X - C (f i (affineX W))) := by
  obtain ⟨f, hf, hr, hi⟩ := intrinsicThreeBasis_exists_four_affine_roots W h3 P Q h
  exact ⟨f, hf, fun i => affineCoordinateAlgHom_equation W (f i), hr, hi,
    nativeThreeDivision_factorization_of_four_roots W h3.ne_zero _ hi hr⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.intrinsicThreeBasis_division_factorization
