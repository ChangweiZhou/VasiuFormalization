import RequestProject.Vasiu.WeierstrassCubicInputInfinityChart

/-! The original homogeneous Y/Z transition, exposed for the input charts.
The calculation is the same homogeneous-localization construction used by
our output-chart comparison, with no field or reducedness assumption. -/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory WeierstrassCubicYChart
open scoped TensorProduct Polynomial.Bivariate
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

private def inputYzFromY : YChartRing W →+*
    HomogeneousLocalization.Away (degree W) (y W * z W) :=
  HomogeneousLocalization.awayMap (degree W) (z_mem_degree W) rfl

private def inputYzFromZ : ZChartRing W →+*
    HomogeneousLocalization.Away (degree W) (y W * z W) :=
  HomogeneousLocalization.awayMap (degree W) (y_mem_degree W) (mul_comm _ _)

section CommonChart

variable {S : Type u} [CommRing S]
variable (φ : CoordinateRing W →+* S) (ν κ : S)
variable (hy : φ (y W) * ν = 1) (hz : φ (z W) * κ = 1)

include hy hz

private theorem inputYz_inverse : φ (y W * z W) * (ν * κ) = 1 := by
  rw [map_mul]
  calc
    φ (y W) * φ (z W) * (ν * κ) = (φ (y W) * ν) * (φ (z W) * κ) := by ring
    _ = 1 := by rw [hy, hz, mul_one]

private def inputYzCommonMap :
    HomogeneousLocalization.Away (degree W) (y W * z W) →+* S :=
  (Localization.awayLift φ (y W * z W)
    (isUnit_iff_exists_inv.mpr ⟨ν * κ, inputYz_inverse W φ ν κ hy hz⟩)).comp
    (algebraMap (HomogeneousLocalization.Away (degree W) (y W * z W))
      (Localization.Away (y W * z W)))

private theorem inputYzCommonMap_mk (n : ℕ) (a : CoordinateRing W)
    (ha : a ∈ degree W (n • (1 + 1))) :
    inputYzCommonMap W φ ν κ hy hz
      (HomogeneousLocalization.Away.mk (degree W)
        (SetLike.mul_mem_graded (y_mem_degree W) (z_mem_degree W)) n a ha) =
      φ a * (ν * κ) ^ n := by
  change Localization.awayLift φ (y W * z W)
    (isUnit_iff_exists_inv.mpr ⟨ν * κ, inputYz_inverse W φ ν κ hy hz⟩)
      (Localization.mk a ⟨(y W * z W) ^ n, n, rfl⟩) = _
  exact Localization.awayLift_mk φ (y W * z W) a (ν * κ)
    (inputYz_inverse W φ ν κ hy hz) n

private theorem inputYzCommonMap_yRatio (i : Fin 3) :
    inputYzCommonMap W φ ν κ hy hz (inputYzFromY W (yRatio W i)) = φ (coord W i) * ν := by
  rw [inputYzFromY, yRatio, HomogeneousLocalization.awayMap_mk, inputYzCommonMap_mk]
  simp only [map_mul, map_pow, pow_one]
  calc
    φ (coord W i) * φ (z W) * (ν * κ) = φ (coord W i) * ν * (φ (z W) * κ) := by ring
    _ = φ (coord W i) * ν := by rw [hz, mul_one]

private theorem inputYzCommonMap_zRatio (i : Fin 3) :
    inputYzCommonMap W φ ν κ hy hz (inputYzFromZ W (ratio W i)) = φ (coord W i) * κ := by
  rw [inputYzFromZ, ratio, HomogeneousLocalization.awayMap_mk, inputYzCommonMap_mk]
  simp only [map_mul, map_pow, pow_one]
  calc
    φ (coord W i) * φ (y W) * (ν * κ) = φ (coord W i) * κ * (φ (y W) * ν) := by ring
    _ = φ (coord W i) * κ := by rw [hy, mul_one]

private theorem inputYzCommonMap_base (a : A) :
    inputYzCommonMap W φ ν κ hy hz
      (HomogeneousLocalization.fromZeroRingHom (degree W)
        (Submonoid.powers (y W * z W)) (degreeZeroEquiv W a)) =
      φ (quotientMap W (MvPolynomial.C a)) := by
  change Localization.awayLift φ (y W * z W)
    (isUnit_iff_exists_inv.mpr ⟨ν * κ, inputYz_inverse W φ ν κ hy hz⟩)
      (Localization.mk (quotientMap W (MvPolynomial.C a))
        ⟨(y W * z W) ^ 0, 0, rfl⟩) = _
  rw [Localization.awayLift_mk φ (y W * z W) (quotientMap W (MvPolynomial.C a))
    (ν * κ) (inputYz_inverse W φ ν κ hy hz) 0]
  simp only [pow_zero, mul_one]

private theorem inputYzCommonMap_yBase (a : A) :
    inputYzCommonMap W φ ν κ hy hz (inputYzFromY W (yChartBaseMap W a)) =
      φ (quotientMap W (MvPolynomial.C a)) := by
  change inputYzCommonMap W φ ν κ hy hz
    (HomogeneousLocalization.awayMap (degree W) (z_mem_degree W) rfl
      (HomogeneousLocalization.fromZeroRingHom (degree W)
        (Submonoid.powers (y W)) (degreeZeroEquiv W a))) = _
  rw [HomogeneousLocalization.awayMap_fromZeroRingHom, inputYzCommonMap_base]

private theorem inputYzCommonMap_zBase (a : A) :
    inputYzCommonMap W φ ν κ hy hz (inputYzFromZ W (zChartBaseMap W a)) =
      φ (quotientMap W (MvPolynomial.C a)) := by
  change inputYzCommonMap W φ ν κ hy hz
    (HomogeneousLocalization.awayMap (degree W) (y_mem_degree W) (mul_comm _ _)
      (HomogeneousLocalization.fromZeroRingHom (degree W)
        (Submonoid.powers (z W)) (degreeZeroEquiv W a))) = _
  rw [HomogeneousLocalization.awayMap_fromZeroRingHom, inputYzCommonMap_base]

theorem inputYz_compare
    (fy : YAffineRing W →+* S) (fz : AffineCoordinateRing W →+* S)
    (hyb : ∀ a, fy ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) =
      φ (quotientMap W (MvPolynomial.C a)))
    (hyu : fy (affineU W) = φ (coord W 0) * ν)
    (hyv : fy (affineV W) = φ (coord W 2) * ν)
    (hzb : ∀ a, fz (algebraMap A (AffineCoordinateRing W) a) =
      φ (quotientMap W (MvPolynomial.C a)))
    (hzx : fz (affineX W) = φ (coord W 0) * κ)
    (hzy : fz (affineY W) = φ (coord W 1) * κ) :
    Spec.map (CommRingCat.ofHom fy) ≫
        (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι =
      Spec.map (CommRingCat.ofHom fz) ≫ affineChartInclusion W := by
  let g := inputYzCommonMap W φ ν κ hy hz
  have hya : ((g.comp (inputYzFromY W)).comp (yAffineToChart W)) = fy := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        change g (inputYzFromY W (yAffineToChart W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a))) =
          fy ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)
        rw [yAffineToChart_base, hyb]
        exact inputYzCommonMap_yBase W φ ν κ hy hz a
      · change g (inputYzFromY W (yAffineToChart W (affineU W))) = fy (affineU W)
        rw [yAffineToChart_x, hyu]
        exact inputYzCommonMap_yRatio W φ ν κ hy hz 0
    · change g (inputYzFromY W (yAffineToChart W (affineV W))) = fy (affineV W)
      rw [yAffineToChart_y, hyv]
      exact inputYzCommonMap_yRatio W φ ν κ hy hz 2
  have hza : ((g.comp (inputYzFromZ W)).comp (affineToChart W)) = fz := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        change g (inputYzFromZ W (affineToChart W (algebraMap A (AffineCoordinateRing W) a))) =
          fz (algebraMap A (AffineCoordinateRing W) a)
        rw [affineToChart_base, hzb]
        exact inputYzCommonMap_zBase W φ ν κ hy hz a
      · change g (inputYzFromZ W (affineToChart W (affineX W))) = fz (affineX W)
        rw [affineToChart_x, hzx]
        exact inputYzCommonMap_zRatio W φ ν κ hy hz 0
    · change g (inputYzFromZ W (affineToChart W (affineY W))) = fz (affineY W)
      rw [affineToChart_y, hzy]
      exact inputYzCommonMap_zRatio W φ ν κ hy hz 1
  have hyc : g.comp (inputYzFromY W) = fy.comp (yChartToAffine W) := by
    ext a
    have h := DFunLike.congr_fun hya (yChartToAffine W a)
    simpa only [RingHom.comp_apply, yAffineToChart_yChartToAffine] using! h
  have hzc : g.comp (inputYzFromZ W) = fz.comp (chartToAffine W) := by
    ext a
    have h := DFunLike.congr_fun hza (chartToAffine W a)
    simpa only [RingHom.comp_apply, affineToChart_chartToAffine] using! h
  simp only [yChartIso, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  change Spec.map (CommRingCat.ofHom fy) ≫
      Spec.map (CommRingCat.ofHom (yChartToAffine W)) ≫
        Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) =
    Spec.map (CommRingCat.ofHom fz) ≫
      Spec.map (CommRingCat.ofHom (chartToAffine W)) ≫
        Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide)
  simp only [← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (fy.comp (yChartToAffine W))) ≫
      Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) =
    Spec.map (CommRingCat.ofHom (fz.comp (chartToAffine W))) ≫
      Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide)
  rw [← hyc, ← hzc]
  change Spec.map (CommRingCat.ofHom (inputYzFromY W) ≫ CommRingCat.ofHom g) ≫ _ =
    Spec.map (CommRingCat.ofHom (inputYzFromZ W) ≫ CommRingCat.ofHom g) ≫ _
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc]
  dsimp only [inputYzFromY, inputYzFromZ]
  rw [Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

end CommonChart

end VasiuICM.WeierstrassCubic
