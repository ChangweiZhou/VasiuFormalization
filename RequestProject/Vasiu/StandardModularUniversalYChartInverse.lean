import RequestProject.Vasiu.StandardModularUniversalYChart
import Mathlib.Tactic.FinCases

/-!+# The inverse dehomogenization map for the actual cubic chart
-/

noncomputable section
namespace VasiuICM.WeierstrassCubicYChart

open MvPolynomial WeierstrassCubic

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

abbrev YChartLocalization := Localization.Away (y W)

def yChartVal : YChartRing W →+* YChartLocalization W := algebraMap _ _

theorem yChartVal_injective : Function.Injective (yChartVal W) :=
  HomogeneousLocalization.val_injective (Submonoid.powers (y W))

def yLocCoord (i : Fin 3) : YChartLocalization W :=
  algebraMap (CoordinateRing W) (YChartLocalization W) (coord W i)

def yLocBase : A →+* YChartLocalization W :=
  (algebraMap (CoordinateRing W) (YChartLocalization W)).comp
    ((quotientMap W).toRingHom.comp MvPolynomial.C)

def inverseY : YChartLocalization W :=
  IsLocalization.Away.invSelf (S := YChartLocalization W) (y W)

theorem yLocCoord_one_mul_inverseY : yLocCoord W 1 * inverseY W = 1 :=
  IsLocalization.Away.mul_invSelf (S := YChartLocalization W) (y W)

theorem yChartVal_yRatio (i : Fin 3) :
    yChartVal W (yRatio W i) = yLocCoord W i * inverseY W := by
  change Localization.mk (coord W i) ⟨y W ^ 1, _⟩ = _
  simp only [pow_one, Localization.mk_eq_mk', inverseY, IsLocalization.Away.invSelf]
  exact IsLocalization.mk'_eq_mul_mk'_one (S := YChartLocalization W) _ _

theorem yChartVal_base (a : A) : yChartVal W (yChartBaseMap W a) = yLocBase W a := by
  change Localization.mk (quotientMap W (C a)) 1 =
    algebraMap (CoordinateRing W) (YChartLocalization W) (quotientMap W (C a))
  rw [Localization.mk_eq_mk', IsLocalization.mk'_one]

theorem yChartVal_mk (n : ℕ) (a : CoordinateRing W) (ha : a ∈ degree W (n • 1)) :
    yChartVal W (HomogeneousLocalization.Away.mk (degree W) (y_mem_degree W) n a ha) =
      algebraMap (CoordinateRing W) (YChartLocalization W) a * inverseY W ^ n := by
  change Localization.mk a ⟨y W ^ n, _⟩ = _
  rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
  congr 1
  have h := IsLocalization.mk'_pow (S := YChartLocalization W) (1 : CoordinateRing W)
    (⟨y W, Submonoid.mem_powers _⟩ : Submonoid.powers (y W)) n
  simpa only [one_pow] using! h

def yPolynomialToChart : AffinePolynomialRing (A := A) →+* YChartRing W :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (yChartBaseMap W) (yRatio W 0)) (yRatio W 2)

private theorem yPolynomialToChart_dehom_val :
    ((yChartVal W).comp (yPolynomialToChart W)).comp yDehomogenize =
      MvPolynomial.eval₂Hom (yLocBase W) (fun i => inverseY W * yLocCoord W i) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simpa [yDehomogenize, yPolynomialToChart] using! yChartVal_base W a
  · intro i
    fin_cases i
    · simp [yDehomogenize, yPolynomialToChart, yChartVal_yRatio, mul_comm]
    · have h : (1 : YChartLocalization W) = inverseY W * yLocCoord W 1 :=
        ((mul_comm _ _).trans (yLocCoord_one_mul_inverseY W)).symm
      simpa [yDehomogenize, yPolynomialToChart] using! h
    · simp [yDehomogenize, yPolynomialToChart, yChartVal_yRatio, mul_comm]

private theorem evaluate_homogeneous_coordinates :
    MvPolynomial.eval₂Hom (yLocBase W) (yLocCoord W) =
      (algebraMap (CoordinateRing W) (YChartLocalization W)).comp
        (quotientMap W).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [yLocBase]
  · intro i
    simp [yLocCoord, coord]

theorem yPolynomialToChart_relation :
    yPolynomialToChart W (yPolynomial W) = 0 := by
  apply yChartVal_injective W
  rw [map_zero]
  rw [← yDehomogenize_cubic W]
  have h := DFunLike.congr_fun (yPolynomialToChart_dehom_val W) W.toProjective.polynomial
  change yChartVal W (yPolynomialToChart W (yDehomogenize W.toProjective.polynomial)) = _ at h
  rw [h, homogeneous_eval_scale _ _ _ (cubic_homogeneous W),
    evaluate_homogeneous_coordinates]
  have hq : quotientMap W W.toProjective.polynomial = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  simp [hq]

/-- The affine quotient maps to the actual chart by u = X/Y and v = Z/Y. -/
def yAffineToChart : YAffineRing W →+* YChartRing W :=
  Ideal.Quotient.lift (yIdeal W) (yPolynomialToChart W) (by
    have h : yIdeal W ≤ RingHom.ker (yPolynomialToChart W) := by
      rw [yIdeal, Ideal.span_le]
      intro p hp
      rcases Set.mem_singleton_iff.mp hp with rfl
      exact yPolynomialToChart_relation W
    exact fun _ hp => h hp)

@[simp] theorem yAffineToChart_quotientMap (p : AffinePolynomialRing (A := A)) :
    yAffineToChart W (yQuotientMap W p) = yPolynomialToChart W p := rfl

@[simp] theorem yAffineToChart_x : yAffineToChart W (affineU W) = yRatio W 0 := by
  simp [affineU, yPolynomialToChart]

@[simp] theorem yAffineToChart_y : yAffineToChart W (affineV W) = yRatio W 2 := by
  simp [affineV, yPolynomialToChart]

@[simp] theorem yAffineToChart_base (a : A) :
    yAffineToChart W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) = yChartBaseMap W a := by
  change yPolynomialToChart W (Polynomial.C (Polynomial.C a)) = _
  simp [yPolynomialToChart]

theorem yChartToAffine_yAffineToChart (a : YAffineRing W) :
    yChartToAffine W (yAffineToChart W a) = a := by
  have h : (yChartToAffine W).comp (yPolynomialToChart W) = yQuotientMap W := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro r
        simpa [yPolynomialToChart, yChartToAffine_base, Polynomial.algebraMap_apply]
          using! ((Ideal.Quotient.mkₐ A (yIdeal W)).commutes r).symm
      · simp [yPolynomialToChart, affineU]
    · simp [yPolynomialToChart, affineV]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact DFunLike.congr_fun h p

theorem yAffineToChart_yChartToAffine (a : YChartRing W) :
    yAffineToChart W (yChartToAffine W a) = a := by
  obtain ⟨n, b, hb, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (degree W) (y_mem_degree W) a
  obtain ⟨p, hp, hpb⟩ := Submodule.mem_map.mp hb
  have hp' : p.IsHomogeneous n := by simpa using! hp
  subst b
  apply yChartVal_injective W
  rw [yChartToAffine_mk]
  change yChartVal W (yPolynomialToChart W (yDehomogenize p)) = _
  have h := DFunLike.congr_fun (yPolynomialToChart_dehom_val W) p
  change yChartVal W (yPolynomialToChart W (yDehomogenize p)) = _ at h
  rw [h, homogeneous_eval_scale _ _ _ hp', evaluate_homogeneous_coordinates, yChartVal_mk]
  exact mul_comm _ _

/-- The actual standard Y-chart is exactly the dehomogenized coordinate ring. -/
def yChartRingEquiv : YChartRing W ≃+* YAffineRing W where
  toFun := yChartToAffine W
  invFun := yAffineToChart W
  left_inv := yAffineToChart_yChartToAffine W
  right_inv := yChartToAffine_yAffineToChart W
  map_mul' := (yChartToAffine W).map_mul
  map_add' := (yChartToAffine W).map_add

open AlgebraicGeometry CategoryTheory in
/-- The actual Y-chart isomorphism, retaining its original base map. -/
def yChartIso : (Proj.basicOpen (degree W) (y W)).toScheme ≅
    Spec (CommRingCat.of (YAffineRing W)) :=
  Proj.basicOpenIsoSpec (degree W) (y W) (y_mem_degree W) (by decide) ≪≫
    (Scheme.Spec.mapIso (yChartRingEquiv W).toCommRingCatIso.op).symm

open AlgebraicGeometry CategoryTheory in
@[reassoc] theorem yChartIso_over :
    (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι ≫ structureMorphism W =
      Spec.map (CommRingCat.ofHom ((algebraMap A (YAffineRing W) : A →+* YAffineRing W))) := by
  have h :
      (Proj.basicOpenIsoSpec (degree W) (y W) (y_mem_degree W) (by decide)).inv ≫
        (Proj.basicOpen (degree W) (y W)).ι ≫ structureMorphism W =
          Spec.map (CommRingCat.ofHom (yChartBaseMap W)) := by
    rw [← Category.assoc]
    change Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) ≫
      (Proj.toSpecZero (degree W) ≫ _) = _
    rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    rfl
  simp only [yChartIso, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  rw [h]
  -- Mathlib v4.31: unfold the isomorphism with `simp` instead of a slow `change`.
  simp only [Scheme.Spec_obj, Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map,
    Quiver.Hom.unop_op]
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact yChartToAffine_base W

end VasiuICM.WeierstrassCubicYChart

#print axioms VasiuICM.WeierstrassCubicYChart.yChartRingEquiv
#print axioms VasiuICM.WeierstrassCubicYChart.yChartIso_over
