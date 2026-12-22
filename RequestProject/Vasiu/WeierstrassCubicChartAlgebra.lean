import RequestProject.Vasiu.WeierstrassCubicBase
import Mathlib.Tactic.Ring

/-!+# Explicit dehomogenization maps for the actual Weierstrass cubic

The maps use the quotient by the existing affine polynomial, and the actual
degree-zero localization of the constructed homogeneous cubic at Z.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open MvPolynomial
open scoped Polynomial.Bivariate

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

abbrev AffinePolynomialRing := Polynomial (Polynomial A)

def dehomogenize : PolynomialRing (A := A) →+* AffinePolynomialRing (A := A) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    ![Polynomial.C Polynomial.X, Polynomial.X, 1]

@[simp] theorem dehomogenize_cubic :
    dehomogenize W.toProjective.polynomial = W.toAffine.polynomial := by
  simp [dehomogenize, WeierstrassCurve.Projective.polynomial,
    WeierstrassCurve.Affine.polynomial]
  ring

def affineIdeal : Ideal (AffinePolynomialRing (A := A)) :=
  Ideal.span {W.toAffine.polynomial}

abbrev AffineCoordinateRing := AffinePolynomialRing (A := A) ⧸ affineIdeal W

-- Mathlib v4.31: pin the commutative ring structures of the two quotients, so that ring
-- homomorphisms built from `Ideal.Quotient.semiring` and from `CommRing` agree syntactically.
instance : CommRing (AffineCoordinateRing W) := Ideal.Quotient.commRing _
instance : CommRing (CoordinateRing W) := Ideal.Quotient.commRing _

def affineQuotientMap : AffinePolynomialRing (A := A) →+* AffineCoordinateRing W :=
  Ideal.Quotient.mk (affineIdeal W)

def affineX : AffineCoordinateRing W := affineQuotientMap W (Polynomial.C Polynomial.X)
def affineY : AffineCoordinateRing W := affineQuotientMap W Polynomial.X

private theorem cubicIdeal_le_dehom_ker :
    cubicIdeal W ≤ RingHom.ker ((affineQuotientMap W).comp dehomogenize) := by
  rw [cubicIdeal, Ideal.span_le]
  intro p hp
  rcases Set.mem_singleton_iff.mp hp with rfl
  change affineQuotientMap W (dehomogenize W.toProjective.polynomial) = 0
  rw [dehomogenize_cubic]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- Setting Z to one on the actual homogeneous quotient. -/
def dehomCubic : CoordinateRing W →+* AffineCoordinateRing W :=
  Ideal.Quotient.lift (cubicIdeal W) ((affineQuotientMap W).comp dehomogenize)
    (fun _ hp => cubicIdeal_le_dehom_ker W hp)

@[simp] theorem dehomCubic_quotientMap (p : PolynomialRing (A := A)) :
    dehomCubic W (quotientMap W p) = affineQuotientMap W (dehomogenize p) := rfl

@[simp] theorem dehomCubic_z : dehomCubic W (z W) = 1 := by
  simp [z, dehomogenize]

def chartToAffine : ZChartRing W →+* AffineCoordinateRing W :=
  (Localization.awayLift (dehomCubic W) (z W)
    (by rw [dehomCubic_z]; exact isUnit_one)).comp
    (algebraMap (ZChartRing W) (Localization.Away (z W)))

@[simp] theorem chartToAffine_mk (n : ℕ) (a : CoordinateRing W)
    (ha : a ∈ degree W (n • 1)) :
    chartToAffine W (HomogeneousLocalization.Away.mk (degree W) (z_mem_degree W) n a ha) =
      dehomCubic W a := by
  change Localization.awayLift (dehomCubic W) (z W) (by rw [dehomCubic_z]; exact isUnit_one)
    (Localization.mk a ⟨z W ^ n, n, rfl⟩) = _
  have h := Localization.awayLift_mk (dehomCubic W) (z W) a
    (1 : AffineCoordinateRing W)
    (by rw [dehomCubic_z]; exact mul_one (1 : AffineCoordinateRing W)) n
  refine h.trans ?_
  have hn : (1 : AffineCoordinateRing W) ^ n = 1 := @one_pow (AffineCoordinateRing W) _ n
  rw [hn]
  exact mul_one (dehomCubic W a)

def coord (i : Fin 3) : CoordinateRing W := quotientMap W (X i)

theorem coord_mem_degree (i : Fin 3) : coord W i ∈ degree W 1 :=
  Submodule.mem_map.mpr ⟨X i, MvPolynomial.isHomogeneous_X _ _, rfl⟩

/-- The actual homogeneous coordinate ratio Xi/Z. -/
def ratio (i : Fin 3) : ZChartRing W :=
  HomogeneousLocalization.Away.mk (degree W) (z_mem_degree W) 1 (coord W i)
    (by simpa using! coord_mem_degree W i)

@[simp] theorem chartToAffine_ratio_zero : chartToAffine W (ratio W 0) = affineX W := by
  simp [ratio, coord, affineX, dehomogenize]

@[simp] theorem chartToAffine_ratio_one : chartToAffine W (ratio W 1) = affineY W := by
  simp [ratio, coord, affineY, dehomogenize]

@[simp] theorem chartToAffine_ratio_two : chartToAffine W (ratio W 2) = 1 := by
  simp [ratio, coord, dehomogenize]

/-- The coefficient map in dehomogenization is the original coefficient map. -/
@[simp] theorem chartToAffine_base (a : A) :
    chartToAffine W (zChartBaseMap W a) = algebraMap A (AffineCoordinateRing W) a := by
  change chartToAffine W
    (HomogeneousLocalization.Away.mk (degree W) (z_mem_degree W) 0
      (quotientMap W (C a))
      (Submodule.mem_map.mpr ⟨C a, MvPolynomial.isHomogeneous_C _ _, rfl⟩)) = _
  rw [chartToAffine_mk, dehomCubic_quotientMap]
  simp only [dehomogenize, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
  have h := (Ideal.Quotient.mkₐ A (affineIdeal W)).commutes a
  simpa only [Polynomial.algebraMap_apply, Algebra.algebraMap_self] using! h

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.dehomogenize_cubic
#print axioms VasiuICM.WeierstrassCubic.chartToAffine_base
