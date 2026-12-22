import RequestProject.Vasiu.IntrinsicThreeBasisDivisionFactorization
import RequestProject.Vasiu.WeierstrassThreeDivisionIntegralSpecialization
import RequestProject.Vasiu.ThreeDivisionFactorizationIntegralDescent

/-! The full generic three-basis supplies the splitting and every integral
root lift. Only the generic fibre is elliptic; good reduction is not assumed. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian Polynomial
namespace VasiuICM.WeierstrassCubic
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

theorem intrinsicThreeBasis_integral_factorization
    (W : WeierstrassCurve R) [W.IsShortNF] [(W.baseChange K).IsElliptic]
    (h3 : IsUnit (3 : R))
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (W.baseChange K)).hom)
    (h : (projectiveCommGroupScheme (W.baseChange K)).IsDrinfeldBasisOver 3
      (𝟙 (Spec (CommRingCat.of K))) P Q) :
    ∃ (f : Fin 4 → (AffineCoordinateRing (W.baseChange K) →ₐ[K] K))
      (xs ys : Fin 4 → R),
      (∀ i, affineAlgSection (W.baseChange K) (f i) =
        ((projectiveCommGroupScheme (W.baseChange K)).threeFourSection P Q i).val) ∧
      (∀ i, algebraMap R K (xs i) = f i (affineX (W.baseChange K))) ∧
      (∀ i, algebraMap R K (ys i) = f i (affineY (W.baseChange K))) ∧
      (∀ i, W.toAffine.Equation (xs i) (ys i)) ∧
      Function.Injective xs ∧
      W.Ψ₃ = C 3 * ∏ i : Fin 4, (X - C (xs i)) := by
  classical
  have h3K : IsUnit (3 : K) := by
    have hu := h3.map (algebraMap R K)
    rw [map_ofNat] at hu
    exact hu
  obtain ⟨f, hf, he, hr, hi, hfac⟩ :=
    intrinsicThreeBasis_division_factorization (W.baseChange K) h3K P Q h
  have hroots (i : Fin 4) : aeval (f i (affineX (W.baseChange K))) W.Ψ₃ = 0 := by
    have hh := hr i
    change (W.map (algebraMap R K)).Ψ₃.eval _ = 0 at hh
    rw [WeierstrassCurve.map_Ψ₃, Polynomial.eval_map] at hh
    exact hh
  have hl (i : Fin 4) :=
    WeierstrassThreeDivisionIntegralSpecialization.exists_integral_point W h3
      (hroots i) (he i)
  choose xs ys hx hy hxr her using hl
  refine ⟨f, xs, ys, hf, hx, hy, her, ?_, ?_⟩
  · intro i j hij
    apply hi
    dsimp only
    rw [← hx i, ← hx j, hij]
  · apply threeDivision_factorization_integral_descent (K := K) W xs
    simpa only [hx] using! hfac

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.intrinsicThreeBasis_integral_factorization
