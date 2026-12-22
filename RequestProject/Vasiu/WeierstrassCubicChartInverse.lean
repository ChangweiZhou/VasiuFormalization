import RequestProject.Vasiu.WeierstrassCubicChartAlgebra
import Mathlib.Tactic.FinCases

/-!+# The inverse dehomogenization map for the actual cubic chart
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open MvPolynomial

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

private theorem homogeneous_eval_scale {S : Type*} [CommRing S]
    (f : A →+* S) (v : Fin 3 → S) (t : S)
    {p : PolynomialRing (A := A)} {n : ℕ} (hp : p.IsHomogeneous n) :
    MvPolynomial.eval₂Hom f (fun i => t * v i) p =
      t ^ n * MvPolynomial.eval₂Hom f v p := by
  classical
  rw [← p.support_sum_monomial_coeff, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : (∑ i ∈ d.support, d i) = n := by
    simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum]
      using hp (MvPolynomial.mem_support_iff.mp hd)
  simp only [MvPolynomial.eval₂Hom_monomial, Finsupp.prod, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

abbrev ChartLocalization := Localization.Away (z W)

def chartVal : ZChartRing W →+* ChartLocalization W := algebraMap _ _

theorem chartVal_injective : Function.Injective (chartVal W) :=
  HomogeneousLocalization.val_injective (Submonoid.powers (z W))

def locCoord (i : Fin 3) : ChartLocalization W :=
  algebraMap (CoordinateRing W) (ChartLocalization W) (coord W i)

def locBase : A →+* ChartLocalization W :=
  (algebraMap (CoordinateRing W) (ChartLocalization W)).comp
    ((quotientMap W).toRingHom.comp MvPolynomial.C)

def inverseZ : ChartLocalization W :=
  IsLocalization.Away.invSelf (S := ChartLocalization W) (z W)

theorem locCoord_two_mul_inverseZ : locCoord W 2 * inverseZ W = 1 :=
  IsLocalization.Away.mul_invSelf (S := ChartLocalization W) (z W)

theorem chartVal_ratio (i : Fin 3) :
    chartVal W (ratio W i) = locCoord W i * inverseZ W := by
  change Localization.mk (coord W i) ⟨z W ^ 1, _⟩ = _
  simp only [pow_one, Localization.mk_eq_mk', inverseZ, IsLocalization.Away.invSelf]
  exact IsLocalization.mk'_eq_mul_mk'_one (S := ChartLocalization W) _ _

theorem chartVal_base (a : A) : chartVal W (zChartBaseMap W a) = locBase W a := by
  change Localization.mk (quotientMap W (C a)) 1 =
    algebraMap (CoordinateRing W) (ChartLocalization W) (quotientMap W (C a))
  rw [Localization.mk_eq_mk', IsLocalization.mk'_one]

theorem chartVal_mk (n : ℕ) (a : CoordinateRing W) (ha : a ∈ degree W (n • 1)) :
    chartVal W (HomogeneousLocalization.Away.mk (degree W) (z_mem_degree W) n a ha) =
      algebraMap (CoordinateRing W) (ChartLocalization W) a * inverseZ W ^ n := by
  change Localization.mk a ⟨z W ^ n, _⟩ = _
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
  congr 1
  have h := IsLocalization.mk'_pow (S := ChartLocalization W) (1 : CoordinateRing W)
    (⟨z W, Submonoid.mem_powers _⟩ : Submonoid.powers (z W)) n
  simpa only [one_pow] using! h

def affinePolynomialToChart : AffinePolynomialRing (A := A) →+* ZChartRing W :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (zChartBaseMap W) (ratio W 0)) (ratio W 1)

private theorem polynomialToChart_dehom_val :
    ((chartVal W).comp (affinePolynomialToChart W)).comp dehomogenize =
      MvPolynomial.eval₂Hom (locBase W) (fun i => inverseZ W * locCoord W i) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simpa [dehomogenize, affinePolynomialToChart] using! chartVal_base W a
  · intro i
    fin_cases i
    · simp [dehomogenize, affinePolynomialToChart, chartVal_ratio, mul_comm]
    · simp [dehomogenize, affinePolynomialToChart, chartVal_ratio, mul_comm]
    · have h : (1 : ChartLocalization W) = inverseZ W * locCoord W 2 :=
        ((mul_comm _ _).trans (locCoord_two_mul_inverseZ W)).symm
      simpa [dehomogenize, affinePolynomialToChart] using! h

private theorem evaluate_homogeneous_coordinates :
    MvPolynomial.eval₂Hom (locBase W) (locCoord W) =
      (algebraMap (CoordinateRing W) (ChartLocalization W)).comp
        (quotientMap W).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [locBase]
  · intro i
    simp [locCoord, coord]

theorem affinePolynomialToChart_relation :
    affinePolynomialToChart W W.toAffine.polynomial = 0 := by
  apply chartVal_injective W
  rw [map_zero]
  rw [← dehomogenize_cubic W]
  have h := DFunLike.congr_fun (polynomialToChart_dehom_val W) W.toProjective.polynomial
  change chartVal W (affinePolynomialToChart W (dehomogenize W.toProjective.polynomial)) = _ at h
  rw [h, homogeneous_eval_scale _ _ _ (cubic_homogeneous W),
    evaluate_homogeneous_coordinates]
  have hq : quotientMap W W.toProjective.polynomial = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  simp [hq]

/-- The affine quotient maps to the actual chart by x = X/Z and y = Y/Z. -/
def affineToChart : AffineCoordinateRing W →+* ZChartRing W :=
  Ideal.Quotient.lift (affineIdeal W) (affinePolynomialToChart W) (by
    have h : affineIdeal W ≤ RingHom.ker (affinePolynomialToChart W) := by
      rw [affineIdeal, Ideal.span_le]
      intro p hp
      rcases Set.mem_singleton_iff.mp hp with rfl
      exact affinePolynomialToChart_relation W
    exact fun _ hp => h hp)

@[simp] theorem affineToChart_quotientMap (p : AffinePolynomialRing (A := A)) :
    affineToChart W (affineQuotientMap W p) = affinePolynomialToChart W p := rfl

@[simp] theorem affineToChart_x : affineToChart W (affineX W) = ratio W 0 := by
  simp [affineX, affinePolynomialToChart]

@[simp] theorem affineToChart_y : affineToChart W (affineY W) = ratio W 1 := by
  simp [affineY, affinePolynomialToChart]

@[simp] theorem affineToChart_base (a : A) :
    affineToChart W (algebraMap A (AffineCoordinateRing W) a) = zChartBaseMap W a := by
  change affinePolynomialToChart W (Polynomial.C (Polynomial.C a)) = _
  simp [affinePolynomialToChart]

theorem chartToAffine_affineToChart (a : AffineCoordinateRing W) :
    chartToAffine W (affineToChart W a) = a := by
  have h : (chartToAffine W).comp (affinePolynomialToChart W) = affineQuotientMap W := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro r
        have hSimpa := ((Ideal.Quotient.mkₐ A (affineIdeal W)).commutes r).symm
        simp [affinePolynomialToChart, chartToAffine_base, Polynomial.algebraMap_apply] at hSimpa ⊢
        exact hSimpa
      · simp [affinePolynomialToChart, affineX]
    · simp [affinePolynomialToChart, affineY]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact DFunLike.congr_fun h p

theorem affineToChart_chartToAffine (a : ZChartRing W) :
    affineToChart W (chartToAffine W a) = a := by
  obtain ⟨n, b, hb, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (degree W) (z_mem_degree W) a
  obtain ⟨p, hp, hpb⟩ := Submodule.mem_map.mp hb
  have hp' : p.IsHomogeneous n := by simpa using! hp
  subst b
  apply chartVal_injective W
  rw [chartToAffine_mk]
  change chartVal W (affinePolynomialToChart W (dehomogenize p)) = _
  have h := DFunLike.congr_fun (polynomialToChart_dehom_val W) p
  change chartVal W (affinePolynomialToChart W (dehomogenize p)) = _ at h
  rw [h, homogeneous_eval_scale _ _ _ hp', evaluate_homogeneous_coordinates, chartVal_mk]
  exact mul_comm _ _

/-- The actual standard Z-chart is exactly the affine Weierstrass coordinate ring. -/
def zChartRingEquiv : ZChartRing W ≃+* AffineCoordinateRing W where
  toFun := chartToAffine W
  invFun := affineToChart W
  left_inv := affineToChart_chartToAffine W
  right_inv := chartToAffine_affineToChart W
  map_mul' := (chartToAffine W).map_mul
  map_add' := (chartToAffine W).map_add

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.affinePolynomialToChart_relation
#print axioms VasiuICM.WeierstrassCubic.zChartRingEquiv
