import RequestProject.Vasiu.WeierstrassCubicAffineRegularity
import RequestProject.Vasiu.WeierstrassCubicAffineDominance
import RequestProject.Vasiu.WeierstrassCubicClearedCoverageAlgebra
import RequestProject.Vasiu.WeierstrassCubicIntrinsicTriplingAlgebra
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # A schematically dominant tangent-then-secant source

For the actual curve y²+a₁xy+a₃y=x³, both the tangent denominator and
the third division polynomial are nonzerodivisors when a₃ and 3 are
units. The argument uses freeness over A[X] and polynomial coefficients;
it applies unchanged to nonreduced coefficient rings and characteristic 2.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory
open scoped Polynomial
universe u
variable {A : Type u} [CommRing A]

theorem affinePolynomial_isRegular (W : WeierstrassCurve A) (p : A[X])
    (hp : IsRegular p) : IsRegular (algebraMap A[X] (AffineCoordinateRing W) p) := by
  letI := affineCoordinateRing_free_over_polynomial W
  have hs : IsSMulRegular (AffineCoordinateRing W) p :=
    Module.Flat.isSMulRegular_of_isRegular
      (R := A[X]) (M := AffineCoordinateRing W) hp
  have hsmul (z : AffineCoordinateRing W) :
      p • z = algebraMap A[X] (AffineCoordinateRing W) p * z := by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [AdjoinRoot.smul_mk, Polynomial.smul_eq_C_mul, map_mul]
    rfl
  constructor
  · intro x y h
    apply hs
    simpa only [hsmul] using! h
  · intro x y h
    apply hs
    change p • x = p • y
    change x * algebraMap A[X] (AffineCoordinateRing W) p =
      y * algebraMap A[X] (AffineCoordinateRing W) p at h
    rw [hsmul, hsmul]
    calc
      _ = x * algebraMap A[X] (AffineCoordinateRing W) p := mul_comm (algebraMap A[X] (AffineCoordinateRing W) p) x
      _ = y * algebraMap A[X] (AffineCoordinateRing W) p := h
      _ = _ := mul_comm y (algebraMap A[X] (AffineCoordinateRing W) p)

variable (a1 a3 : A)
local notation "W₃" => (WeierstrassCurve.mk a1 0 a3 0 0)

def triplingComparisonD : AffineCoordinateRing W₃ :=
  IntrinsicTriplingAlgebra.denominator (algebraMap A _ a1) (algebraMap A _ a3)
    (affineX W₃) (affineY W₃)

def triplingComparisonPsi : AffineCoordinateRing W₃ :=
  TripleFormula.psi3 (algebraMap A _ a1) (algebraMap A _ a3) (affineX W₃)

theorem triplingComparison_equation :
    affineY W₃ ^ 2 + algebraMap A _ a1 * affineX W₃ * affineY W₃ +
      algebraMap A _ a3 * affineY W₃ = affineX W₃ ^ 3 := by
  have h := affineCoordinateRing_equation_map W₃ (RingHom.id _)
  rw [WeierstrassCurve.Affine.equation_iff] at h
  simp only [WeierstrassCurve.map, WeierstrassCurve.toAffine, RingHom.comp_apply,
    RingHom.id_apply, map_zero, zero_mul, add_zero] at h
  linear_combination h

private def tangentNormPolynomial : A[X] :=
  Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C (a1 ^ 2) * Polynomial.X ^ 2 +
    Polynomial.C (2 * a1 * a3) * Polynomial.X + Polynomial.C (a3 ^ 2)

private def psiPolynomial : A[X] :=
  Polynomial.C 3 * Polynomial.X ^ 4 + Polynomial.C (a1 ^ 2) * Polynomial.X ^ 3 +
    Polynomial.C (3 * a1 * a3) * Polynomial.X ^ 2 +
      Polynomial.C (3 * a3 ^ 2) * Polynomial.X

private theorem tangentNormPolynomial_map :
    algebraMap A[X] (AffineCoordinateRing W₃) (tangentNormPolynomial a1 a3) =
      triplingComparisonD a1 a3 ^ 2 := by
  have hX : algebraMap A[X] (AffineCoordinateRing W₃) Polynomial.X = affineX W₃ := rfl
  have hC (a : A) : algebraMap A[X] (AffineCoordinateRing W₃) (Polynomial.C a) =
      algebraMap A (AffineCoordinateRing W₃) a := rfl
  simp only [tangentNormPolynomial, map_add, map_mul, map_pow, hC, hX,
    map_ofNat, triplingComparisonD, IntrinsicTriplingAlgebra.denominator]
  linear_combination -4 * triplingComparison_equation a1 a3

private theorem psiPolynomial_map :
    algebraMap A[X] (AffineCoordinateRing W₃) (psiPolynomial a1 a3) =
      triplingComparisonPsi a1 a3 := by
  have hX : algebraMap A[X] (AffineCoordinateRing W₃) Polynomial.X = affineX W₃ := rfl
  have hC (a : A) : algebraMap A[X] (AffineCoordinateRing W₃) (Polynomial.C a) =
      algebraMap A (AffineCoordinateRing W₃) a := rfl
  simp only [psiPolynomial, map_add, map_mul, map_pow, hC, hX, map_ofNat,
    triplingComparisonPsi, TripleFormula.psi3]

theorem triplingComparisonD_isRegular (ha3 : IsUnit a3) :
    IsRegular (triplingComparisonD a1 a3) := by
  have hcoeff : (tangentNormPolynomial a1 a3).coeff 0 = a3 ^ 2 := by
    simp only [tangentNormPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hp : IsRegular (tangentNormPolynomial a1 a3) :=
    isRegular_iff_mem_nonZeroDivisors.mpr
      (Polynomial.mem_nonzeroDivisors_of_coeff_mem 0
        (hcoeff.symm ▸ (ha3.pow 2).isRegular.mem_nonZeroDivisors))
  have hs := affinePolynomial_isRegular W₃ _ hp
  rw [tangentNormPolynomial_map] at hs
  exact (IsRegular.pow_iff (by decide : 0 < (2 : ℕ))).mp hs

theorem triplingComparisonPsi_isRegular (h3 : IsUnit (3 : A)) :
    IsRegular (triplingComparisonPsi a1 a3) := by
  have hcoeff : (psiPolynomial a1 a3).coeff 4 = 3 := by
    simp only [psiPolynomial, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hp : IsRegular (psiPolynomial a1 a3) :=
    isRegular_iff_mem_nonZeroDivisors.mpr
      (Polynomial.mem_nonzeroDivisors_of_coeff_mem 4
        (hcoeff.symm ▸ h3.isRegular.mem_nonZeroDivisors))
  simpa only [psiPolynomial_map] using! affinePolynomial_isRegular W₃ _ hp

abbrev TriplingComparisonRing :=
  Localization.Away (triplingComparisonD a1 a3 * triplingComparisonPsi a1 a3)

def triplingComparisonMap : AffineCoordinateRing W₃ →+* TriplingComparisonRing a1 a3 :=
  algebraMap _ _

theorem triplingComparisonMap_injective (ha3 : IsUnit a3) (h3 : IsUnit (3 : A)) :
    Function.Injective (triplingComparisonMap a1 a3) :=
  IsLocalization.injective
    (M := Submonoid.powers (triplingComparisonD a1 a3 * triplingComparisonPsi a1 a3)) _
    (Submonoid.powers_le.mpr
      ((triplingComparisonD_isRegular a1 a3 ha3).mul
        (triplingComparisonPsi_isRegular a1 a3 h3)).mem_nonZeroDivisors)

def triplingComparisonInclusion :
    Spec (CommRingCat.of (TriplingComparisonRing a1 a3)) ⟶ projectiveScheme W₃ :=
  Spec.map (CommRingCat.ofHom (triplingComparisonMap a1 a3)) ≫ affineChartInclusion W₃

theorem triplingComparisonInclusion_isSchemeTheoreticallyDominant
    (ha3 : IsUnit a3) (h3 : IsUnit (3 : A)) :
    IsSchemeTheoreticallyDominant (triplingComparisonInclusion a1 a3) := by
  letI : IsSchemeTheoreticallyDominant
      (Spec.map (CommRingCat.ofHom (triplingComparisonMap a1 a3))) :=
    schemeTheoreticallyDominant_Spec_map _ (triplingComparisonMap_injective a1 a3 ha3 h3)
  dsimp only [triplingComparisonInclusion]
  infer_instance

end VasiuICM.WeierstrassCubic
