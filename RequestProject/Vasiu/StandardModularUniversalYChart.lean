import RequestProject.Vasiu.StandardModularUniversalProjectiveCurve
import Mathlib.Tactic.Ring

/-! # The Y-chart of the actual projective cubic

The polynomial is obtained by setting Y = 1 in the full homogeneous equation.
Its shortened formula is proved separately only for the existing universal
curve, whose even coefficients a2, a4, a6 vanish.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubicYChart

open MvPolynomial WeierstrassCubic
open scoped Polynomial.Bivariate

-- Mathlib v4.31: the direct quotient `Semiring` instance does not unify with the one
-- through `CommRing` in the ring maps below, so use only the `CommRing` path here.
attribute [-instance] Ideal.Quotient.semiring

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

def y : CoordinateRing W := coord W 1

theorem y_mem_degree : y W ∈ degree W 1 := coord_mem_degree W 1

abbrev YChartRing := HomogeneousLocalization.Away (degree W) (y W)

def yChartBaseMap : A →+* YChartRing W :=
  (HomogeneousLocalization.fromZeroRingHom (degree W) (Submonoid.powers (y W))).comp
    (degreeZeroEquiv W).toRingHom

def yDehomogenize : PolynomialRing (A := A) →+* AffinePolynomialRing (A := A) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    ![Polynomial.C Polynomial.X, 1, Polynomial.X]

/-- The full Y-chart equation, before any specialization of the coefficients. -/
def yPolynomial : AffinePolynomialRing (A := A) :=
  yDehomogenize W.toProjective.polynomial

@[simp] theorem yDehomogenize_cubic :
    yDehomogenize W.toProjective.polynomial = yPolynomial W := rfl

def yIdeal : Ideal (AffinePolynomialRing (A := A)) :=
  Ideal.span {yPolynomial W}

abbrev YAffineRing := AffinePolynomialRing (A := A) ⧸ yIdeal W

def yQuotientMap : AffinePolynomialRing (A := A) →+* YAffineRing W :=
  Ideal.Quotient.mk (yIdeal W)

def affineU : YAffineRing W := yQuotientMap W (Polynomial.C Polynomial.X)
def affineV : YAffineRing W := yQuotientMap W Polynomial.X

private theorem cubicIdeal_le_dehom_ker :
    cubicIdeal W ≤ RingHom.ker ((yQuotientMap W).comp yDehomogenize) := by
  rw [cubicIdeal, Ideal.span_le]
  intro p hp
  rcases Set.mem_singleton_iff.mp hp with rfl
  change yQuotientMap W (yDehomogenize W.toProjective.polynomial) = 0
  rw [yDehomogenize_cubic]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- Setting Y to one on the actual homogeneous quotient. -/
def dehomYCubic : CoordinateRing W →+* YAffineRing W :=
  Ideal.Quotient.lift (cubicIdeal W) ((yQuotientMap W).comp yDehomogenize)
    (fun _ hp => cubicIdeal_le_dehom_ker W hp)

@[simp] theorem dehomYCubic_quotientMap (p : PolynomialRing (A := A)) :
    dehomYCubic W (quotientMap W p) = yQuotientMap W (yDehomogenize p) := rfl

@[simp] theorem dehomYCubic_y : dehomYCubic W (y W) = 1 := by
  simp [y, coord, yDehomogenize]

def yChartToAffine : YChartRing W →+* YAffineRing W :=
  (Localization.awayLift (dehomYCubic W) (y W)
    (show IsUnit (dehomYCubic W (y W)) by rw [dehomYCubic_y]; exact isUnit_one)).comp
    (algebraMap (YChartRing W) (Localization.Away (y W)))

@[simp] theorem yChartToAffine_mk (n : ℕ) (a : CoordinateRing W)
    (ha : a ∈ degree W (n • 1)) :
    yChartToAffine W (HomogeneousLocalization.Away.mk (degree W) (y_mem_degree W) n a ha) =
      dehomYCubic W a := by
  change Localization.awayLift (dehomYCubic W) (y W) (show IsUnit (dehomYCubic W (y W)) by rw [dehomYCubic_y]; exact isUnit_one)
    (Localization.mk a ⟨y W ^ n, n, rfl⟩) = _
  have h := Localization.awayLift_mk (dehomYCubic W) (y W) a
    (1 : YAffineRing W)
    (show dehomYCubic W (y W) * (1 : YAffineRing W) = 1 by rw [dehomYCubic_y]; exact mul_one (1 : YAffineRing W)) n
  refine h.trans ?_
  have hn : (1 : YAffineRing W) ^ n = 1 := @one_pow (YAffineRing W) _ n
  rw [hn]
  exact mul_one (dehomYCubic W a)

/-- The actual homogeneous coordinate ratio Xi/Y. -/
def yRatio (i : Fin 3) : YChartRing W :=
  HomogeneousLocalization.Away.mk (degree W) (y_mem_degree W) 1 (coord W i)
    (by simpa using! coord_mem_degree W i)

@[simp] theorem yChartToAffine_yRatio_zero : yChartToAffine W (yRatio W 0) = affineU W := by
  simp [yRatio, coord, affineU, yDehomogenize]

@[simp] theorem yChartToAffine_yRatio_one : yChartToAffine W (yRatio W 1) = 1 := by
  simp [yRatio, coord, yDehomogenize]

@[simp] theorem yChartToAffine_yRatio_two : yChartToAffine W (yRatio W 2) = affineV W := by
  simp [yRatio, coord, affineV, yDehomogenize]

/-- The coefficient map in dehomogenization is the original coefficient map. -/
@[simp] theorem yChartToAffine_base (a : A) :
    yChartToAffine W (yChartBaseMap W a) = @algebraMap A (YAffineRing W) _ (inferInstanceAs (Semiring (YAffineRing W))) (Ideal.Quotient.algebra A) a := by
  change yChartToAffine W
    (HomogeneousLocalization.Away.mk (degree W) (y_mem_degree W) 0
      (quotientMap W (C a))
      (Submodule.mem_map.mpr ⟨C a, MvPolynomial.isHomogeneous_C _ _, rfl⟩)) = _
  rw [yChartToAffine_mk, dehomYCubic_quotientMap]
  simp only [yDehomogenize, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  have h := (Ideal.Quotient.mkₐ A (yIdeal W)).commutes a
  simpa only [Polynomial.algebraMap_apply, Algebra.algebraMap_self] using! h

/-- The shortened equation applies to the actual universal curve, whose a2/a4/a6 are zero. -/
theorem universal_yPolynomial (R : Type) [CommRing R] :
    yPolynomial (StandardModularIntegralLevelThree.universalCurve R) =
      Polynomial.X + Polynomial.C
        (Polynomial.C (StandardModularIntegralLevelThree.a1Coord R) * Polynomial.X) *
        Polynomial.X + Polynomial.C
        (Polynomial.C (StandardModularIntegralLevelThree.a3Coord R)) * Polynomial.X ^ 2 -
        Polynomial.C (Polynomial.X ^ 3) := by
  simp [yPolynomial, yDehomogenize, WeierstrassCurve.Projective.polynomial,
    StandardModularIntegralLevelThree.universalCurve]

end VasiuICM.WeierstrassCubicYChart

#print axioms VasiuICM.WeierstrassCubicYChart.universal_yPolynomial
#print axioms VasiuICM.WeierstrassCubicYChart.yChartToAffine_base
