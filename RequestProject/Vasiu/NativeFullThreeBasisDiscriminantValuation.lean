import RequestProject.Vasiu.IntrinsicThreeBasisDiscriminantCube
import RequestProject.Vasiu.NativeDVRDiscriminantCubeValuation

/-! Actual full level-three marking forces one-step divisibility of the
native discriminant valuation exponent by three. No higher-power iteration
or good-reduction conclusion is asserted. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
namespace VasiuICM
open WeierstrassCubic
variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]

theorem nativeFullThreeBasis_discriminant_valuation_exponent
    (W : WeierstrassCurve K) [W.IsElliptic] (h3 : IsUnit (3 : K))
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (projectiveCommGroupScheme W).hom)
    (h : (projectiveCommGroupScheme W).IsDrinfeldBasisOver 3
      (𝟙 (Spec (CommRingCat.of K))) P Q) :
    ∃ m : ℤ, valuation K (maximalIdeal R) W.Δ =
      (↑(Multiplicative.ofAdd (3*m)) : WithZero (Multiplicative ℤ)) := by
  obtain ⟨z,hz⟩ := intrinsicThreeBasis_discriminant_is_cube W h3 P Q h
  exact nativeDVR_cube_valuation_exponent R W.isUnit_Δ.ne_zero hz

end VasiuICM
#print axioms VasiuICM.nativeFullThreeBasis_discriminant_valuation_exponent
