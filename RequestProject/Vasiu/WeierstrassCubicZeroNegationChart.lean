import RequestProject.Vasiu.WeierstrassCubicZeroSection
import RequestProject.Vasiu.WeierstrassCubicNegationCover
import RequestProject.Vasiu.WeierstrassCubicNegationLocalization

/-! # The existing zero section on the invariant negation chart

Evaluation at `[0 : 1 : 0]` extends to every homogeneous chart whose
denominator evaluates to one. Compatibility on the actual product charts
identifies these points with the zero section already constructed through
the Y-chart. On the invariant degree-two chart, the actual homogeneous
negation fixes this augmentation.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open MvPolynomial HomogeneousLocalization AlgebraicGeometry CategoryTheory
open WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- Evaluation of homogeneous coordinates at the actual zero point. -/
def zeroCoordinateEvaluation : CoordinateRing W →+* A :=
  (yAugmentation W).comp (dehomYCubic W)

private theorem zeroCoordinateEvaluation_comp_quotientMap :
    (zeroCoordinateEvaluation W).comp (quotientMap W).toRingHom =
      MvPolynomial.eval₂Hom (RingHom.id A) ![0, 1, 0] := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change yAugmentation W (dehomYCubic W (quotientMap W (C a))) = _
    rw [dehomYCubic_quotientMap, yAugmentation_quotientMap]
    simp [yDehomogenize, yEvalZero]
  · intro i
    fin_cases i <;>
      simp [zeroCoordinateEvaluation, yDehomogenize, yEvalZero]

@[simp] theorem zeroCoordinateEvaluation_quotientMap (p : PolynomialRing (A := A)) :
    zeroCoordinateEvaluation W (quotientMap W p) =
      MvPolynomial.eval₂Hom (RingHom.id A) ![0, 1, 0] p :=
  DFunLike.congr_fun (zeroCoordinateEvaluation_comp_quotientMap W) p

@[simp] theorem zeroCoordinateEvaluation_coord (i : Fin 3) :
    zeroCoordinateEvaluation W (coord W i) = (![0, 1, 0] : Fin 3 → A) i := by
  simp [coord]

@[simp] theorem zeroCoordinateEvaluation_y : zeroCoordinateEvaluation W (y W) = 1 := by
  simp [y]

@[simp] theorem zeroCoordinateEvaluation_negationDenom :
    zeroCoordinateEvaluation W (negationDenom W) = 1 := by
  simp [negationDenom, negCoordinateEquiv_y]

/-- The zero-point augmentation on an actual homogeneous chart. -/
def zeroAway (f : CoordinateRing W) (hf : zeroCoordinateEvaluation W f = 1) :
    Away (degree W) f →+* A :=
  (Localization.awayLift (zeroCoordinateEvaluation W) f
    (by rw [hf]; exact isUnit_one)).comp
      (algebraMap (Away (degree W) f) (Localization.Away f))

private theorem zeroAway_localization_mk (f : CoordinateRing W)
    (hf : zeroCoordinateEvaluation W f = 1) (a : CoordinateRing W) (i : ℕ) :
    Localization.awayLift (zeroCoordinateEvaluation W) f
      (by rw [hf]; exact isUnit_one)
        (Localization.mk a ⟨f ^ i, i, rfl⟩) = zeroCoordinateEvaluation W a := by
  have h := Localization.awayLift_mk (zeroCoordinateEvaluation W) f a (1 : A)
    (by rw [hf, mul_one]) i
  simpa only [one_pow, mul_one] using! h

theorem zeroAway_mk (f : CoordinateRing W) (hf : zeroCoordinateEvaluation W f = 1)
    (n : ℕ) (a : degree W n) (i : ℕ) (hi : f ^ i ∈ degree W n) :
    zeroAway W f hf (HomogeneousLocalization.mk ⟨n, a, ⟨f ^ i, hi⟩, ⟨i, rfl⟩⟩) =
      zeroCoordinateEvaluation W a :=
  zeroAway_localization_mk W f hf a i

@[simp] theorem zeroAway_awayMk {d : ℕ} (f : CoordinateRing W)
    (hf : zeroCoordinateEvaluation W f = 1) (hdeg : f ∈ degree W d)
    (n : ℕ) (a : CoordinateRing W) (ha : a ∈ degree W (n • d)) :
    zeroAway W f hf (HomogeneousLocalization.Away.mk (degree W) hdeg n a ha) =
      zeroCoordinateEvaluation W a :=
  zeroAway_mk W f hf _ ⟨a, ha⟩ n _

/-- Evaluating a product-chart transition gives the same actual point. -/
theorem zeroAway_comp_awayMap {e : ℕ} (f g x : CoordinateRing W)
    (hf : zeroCoordinateEvaluation W f = 1) (hg : zeroCoordinateEvaluation W g = 1)
    (hdeg : g ∈ degree W e) (hx : x = f * g) :
    (zeroAway W x (by rw [hx, map_mul, hf, hg, one_mul])).comp
        (awayMap (degree W) hdeg hx) = zeroAway W f hf := by
  apply RingHom.ext
  intro a
  obtain ⟨⟨n, a, ⟨b, hb⟩, i, rfl : _ = b⟩, rfl⟩ :=
    HomogeneousLocalization.mk_surjective a
  change Localization.awayLift (zeroCoordinateEvaluation W) x
      (by rw [hx, map_mul, hf, hg, one_mul]; exact isUnit_one)
      (awayMap (degree W) hdeg hx
        (HomogeneousLocalization.mk ⟨n, a, ⟨f ^ i, hb⟩, ⟨i, rfl⟩⟩)).val = _
  rw [val_awayMap_mk,
    zeroAway_localization_mk W x (by rw [hx, map_mul, hf, hg, one_mul]),
    zeroAway_mk, map_mul, map_pow, hg, one_pow, mul_one]

theorem zeroAway_y : zeroAway W (y W) (zeroCoordinateEvaluation_y W) =
    (yAugmentation W).comp (yChartToAffine W) := by
  apply RingHom.ext
  intro a
  obtain ⟨n, a, ha, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (degree W) (y_mem_degree W) a
  rw [zeroAway_awayMk, RingHom.comp_apply, yChartToAffine_mk]
  rfl

/-- The already constructed zero section written on the actual Y localization. -/
theorem zeroSection_eq_yAway :
    zeroSection W =
      Spec.map (CommRingCat.ofHom (zeroAway W (y W) (zeroCoordinateEvaluation_y W))) ≫
        Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) := by
  simp only [zeroSection, yChartIso, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  change Spec.map (CommRingCat.ofHom (yAugmentation W)) ≫
      Spec.map (CommRingCat.ofHom (yChartToAffine W)) ≫
        Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) = _
  rw [← Category.assoc, ← Spec.map_comp, zeroAway_y]
  rfl

private theorem zeroAway_spec_product {d e : ℕ} (f g x : CoordinateRing W)
    (hf : zeroCoordinateEvaluation W f = 1) (hg : zeroCoordinateEvaluation W g = 1)
    (hfd : f ∈ degree W d) (hd : 0 < d) (hge : g ∈ degree W e)
    (hx : x = f * g) :
    Spec.map (CommRingCat.ofHom (zeroAway W f hf)) ≫
        Proj.awayι (degree W) f hfd hd =
      Spec.map (CommRingCat.ofHom
        (zeroAway W x (by rw [hx, map_mul, hf, hg, one_mul]))) ≫
          Proj.awayι (degree W) x (hx ▸ SetLike.mul_mem_graded hfd hge)
            (hd.trans_le (Nat.le_add_right d e)) := by
  have h := zeroAway_comp_awayMap W f g x hf hg hge hx
  calc
    _ = Spec.map (CommRingCat.ofHom
          ((zeroAway W x (by rw [hx, map_mul, hf, hg, one_mul])).comp
            (awayMap (degree W) hge hx))) ≫ Proj.awayι (degree W) f hfd hd := by
      rw [h]
    _ = _ := by
      change Spec.map (CommRingCat.ofHom (awayMap (degree W) hge hx) ≫
        CommRingCat.ofHom
          (zeroAway W x (by rw [hx, map_mul, hf, hg, one_mul]))) ≫ _ = _
      rw [Spec.map_comp, Category.assoc, Proj.SpecMap_awayMap_awayι]

/-- Every chart containing this evaluated point represents the existing zero section. -/
theorem zeroSection_eq_zeroAway {d : ℕ} (f : CoordinateRing W)
    (hf : zeroCoordinateEvaluation W f = 1) (hfd : f ∈ degree W d) (hd : 0 < d) :
    zeroSection W =
      Spec.map (CommRingCat.ofHom (zeroAway W f hf)) ≫
        Proj.awayι (degree W) f hfd hd := by
  rw [zeroSection_eq_yAway]
  have hyf := zeroAway_spec_product W (y W) f (y W * f)
    (zeroCoordinateEvaluation_y W) hf (y_mem_degree W) (by decide) hfd rfl
  have hfy := zeroAway_spec_product W f (y W) (y W * f)
    hf (zeroCoordinateEvaluation_y W) hfd hd (y_mem_degree W) (mul_comm _ _)
  exact hyf.trans hfy.symm

/-- The actual augmentation on the invariant degree-two negation chart. -/
def zeroNegationAugmentation : Away (degree W) (negationDenom W) →+* A :=
  zeroAway W (negationDenom W) (zeroCoordinateEvaluation_negationDenom W)

theorem zeroSection_eq_negationChart :
    zeroSection W = Spec.map (CommRingCat.ofHom (zeroNegationAugmentation W)) ≫
      Proj.awayι (degree W) (negationDenom W) (negationDenom_mem_degree W) (by decide) :=
  zeroSection_eq_zeroAway W _ (zeroCoordinateEvaluation_negationDenom W)
    (negationDenom_mem_degree W) (by decide)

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

private theorem eval_zero_comp_negPolynomial :
    (MvPolynomial.eval₂Hom (RingHom.id A) ![0, 1, 0]).comp
        (negPolynomial W).toRingHom =
      MvPolynomial.eval₂Hom (RingHom.id A)
        (fun i => (-1 : A) * (![0, 1, 0] : Fin 3 → A) i) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [negPolynomial]
  · intro i
    fin_cases i <;> simp [negPolynomial, negVariables]

/-- The genuine coordinate substitution scales degree n at the zero point by (-1)^n. -/
theorem zeroCoordinateEvaluation_negCoordinate (n : ℕ) (a : CoordinateRing W)
    (ha : a ∈ degree W n) :
    zeroCoordinateEvaluation W (negCoordinateEquiv W a) =
      (-1 : A) ^ n * zeroCoordinateEvaluation W a := by
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp ha
  change zeroCoordinateEvaluation W (quotientMap W (negPolynomial W p)) =
    (-1 : A) ^ n * zeroCoordinateEvaluation W (quotientMap W p)
  rw [zeroCoordinateEvaluation_quotientMap, zeroCoordinateEvaluation_quotientMap]
  have h := DFunLike.congr_fun (eval_zero_comp_negPolynomial W) p
  change MvPolynomial.eval₂Hom (RingHom.id A) ![0, 1, 0] (negPolynomial W p) = _ at h
  rw [h, homogeneous_eval_scale _ _ _ hp]

/-- The b-chart augmentation is fixed by the requested, unscaled negation. -/
theorem zeroNegationAugmentation_comp_negAway :
    (zeroNegationAugmentation W).comp
        (negAway W (negationDenom W) (negCoordinateEquiv_negationDenom W)) =
      zeroNegationAugmentation W := by
  apply RingHom.ext
  intro a
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (degree W) (negationDenom_mem_degree W) a
  change zeroAway W (negationDenom W) (zeroCoordinateEvaluation_negationDenom W)
      (negAway W (negationDenom W) (negCoordinateEquiv_negationDenom W)
        (HomogeneousLocalization.Away.mk (degree W) (negationDenom_mem_degree W) n a ha)) = _
  rw [HomogeneousLocalization.Away.mk, negAway_mk, zeroAway_mk]
  change zeroCoordinateEvaluation W (negCoordinateEquiv W a) =
    zeroAway W (negationDenom W) (zeroCoordinateEvaluation_negationDenom W)
      (HomogeneousLocalization.Away.mk (degree W) (negationDenom_mem_degree W) n a ha)
  rw [zeroAway_awayMk, zeroCoordinateEvaluation_negCoordinate W (n • 2) a ha]
  simp [smul_eq_mul, mul_comm n 2, pow_mul]

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.zeroSection_eq_negationChart
#print axioms VasiuICM.WeierstrassCubic.zeroNegationAugmentation_comp_negAway
