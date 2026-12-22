import RequestProject.Vasiu.WeierstrassCubicClearedYCharts
import RequestProject.Vasiu.LocalizationAwayChosenProductPushout

/-! SOURCE-ONLY DRAFT: not compiled or qualified.

# Agreement of the cleared Y maps with the accepted Z maps

The source of each comparison is the actual principal localization at `v * d`,
where `v` is the Y entry of the accepted cleared triple and `d` is its accepted
denominator. Both morphisms factor through the standard projective open
`D₊(Y * Z)`. The comparison is an equality of scheme morphisms over arbitrary
commutative coefficient rings. No coverage or gluing assertion is made.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory WeierstrassCubicYChart
open scoped TensorProduct Polynomial.Bivariate

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

private def yzFromY : YChartRing W →+*
    HomogeneousLocalization.Away (degree W) (y W * z W) :=
  HomogeneousLocalization.awayMap (degree W) (z_mem_degree W) rfl

private def yzFromZ : ZChartRing W →+*
    HomogeneousLocalization.Away (degree W) (y W * z W) :=
  HomogeneousLocalization.awayMap (degree W) (y_mem_degree W) (mul_comm _ _)

section CommonChart

variable {S : Type u} [CommRing S]
variable (φ : CoordinateRing W →+* S) (ν κ : S)
variable (hy : φ (y W) * ν = 1) (hz : φ (z W) * κ = 1)

include hy hz

private theorem yz_inverse : φ (y W * z W) * (ν * κ) = 1 := by
  rw [map_mul]
  calc
    φ (y W) * φ (z W) * (ν * κ) = (φ (y W) * ν) * (φ (z W) * κ) := by ring
    _ = 1 := by rw [hy, hz, mul_one]

private def yzCommonMap :
    HomogeneousLocalization.Away (degree W) (y W * z W) →+* S :=
  (Localization.awayLift φ (y W * z W)
    (isUnit_iff_exists_inv.mpr ⟨ν * κ, yz_inverse W φ ν κ hy hz⟩)).comp
    (algebraMap (HomogeneousLocalization.Away (degree W) (y W * z W))
      (Localization.Away (y W * z W)))

private theorem yzCommonMap_mk (n : ℕ) (a : CoordinateRing W)
    (ha : a ∈ degree W (n • (1 + 1))) :
    yzCommonMap W φ ν κ hy hz
      (HomogeneousLocalization.Away.mk (degree W)
        (SetLike.mul_mem_graded (y_mem_degree W) (z_mem_degree W)) n a ha) =
      φ a * (ν * κ) ^ n := by
  change Localization.awayLift φ (y W * z W)
    (isUnit_iff_exists_inv.mpr ⟨ν * κ, yz_inverse W φ ν κ hy hz⟩)
      (Localization.mk a ⟨(y W * z W) ^ n, n, rfl⟩) = _
  exact Localization.awayLift_mk φ (y W * z W) a (ν * κ)
    (yz_inverse W φ ν κ hy hz) n

private theorem yzCommonMap_yRatio (i : Fin 3) :
    yzCommonMap W φ ν κ hy hz (yzFromY W (yRatio W i)) = φ (coord W i) * ν := by
  rw [yzFromY, yRatio, HomogeneousLocalization.awayMap_mk, yzCommonMap_mk]
  simp only [map_mul, map_pow, pow_one]
  calc
    φ (coord W i) * φ (z W) * (ν * κ) = φ (coord W i) * ν * (φ (z W) * κ) := by ring
    _ = φ (coord W i) * ν := by rw [hz, mul_one]

private theorem yzCommonMap_zRatio (i : Fin 3) :
    yzCommonMap W φ ν κ hy hz (yzFromZ W (ratio W i)) = φ (coord W i) * κ := by
  rw [yzFromZ, ratio, HomogeneousLocalization.awayMap_mk, yzCommonMap_mk]
  simp only [map_mul, map_pow, pow_one]
  calc
    φ (coord W i) * φ (y W) * (ν * κ) = φ (coord W i) * κ * (φ (y W) * ν) := by ring
    _ = φ (coord W i) * κ := by rw [hy, mul_one]

private theorem yzCommonMap_base (a : A) :
    yzCommonMap W φ ν κ hy hz
      (HomogeneousLocalization.fromZeroRingHom (degree W)
        (Submonoid.powers (y W * z W)) (degreeZeroEquiv W a)) =
      φ (quotientMap W (MvPolynomial.C a)) := by
  change Localization.awayLift φ (y W * z W)
    (isUnit_iff_exists_inv.mpr ⟨ν * κ, yz_inverse W φ ν κ hy hz⟩)
      (Localization.mk (quotientMap W (MvPolynomial.C a))
        ⟨(y W * z W) ^ 0, 0, rfl⟩) = _
  rw [Localization.awayLift_mk φ (y W * z W) (quotientMap W (MvPolynomial.C a))
    (ν * κ) (yz_inverse W φ ν κ hy hz) 0]
  simp only [pow_zero, mul_one]

private theorem yzCommonMap_yBase (a : A) :
    yzCommonMap W φ ν κ hy hz (yzFromY W (yChartBaseMap W a)) =
      φ (quotientMap W (MvPolynomial.C a)) := by
  change yzCommonMap W φ ν κ hy hz
    (HomogeneousLocalization.awayMap (degree W) (z_mem_degree W) rfl
      (HomogeneousLocalization.fromZeroRingHom (degree W)
        (Submonoid.powers (y W)) (degreeZeroEquiv W a))) = _
  rw [HomogeneousLocalization.awayMap_fromZeroRingHom, yzCommonMap_base]

private theorem yzCommonMap_zBase (a : A) :
    yzCommonMap W φ ν κ hy hz (yzFromZ W (zChartBaseMap W a)) =
      φ (quotientMap W (MvPolynomial.C a)) := by
  change yzCommonMap W φ ν κ hy hz
    (HomogeneousLocalization.awayMap (degree W) (y_mem_degree W) (mul_comm _ _)
      (HomogeneousLocalization.fromZeroRingHom (degree W)
        (Submonoid.powers (z W)) (degreeZeroEquiv W a))) = _
  rw [HomogeneousLocalization.awayMap_fromZeroRingHom, yzCommonMap_base]

private theorem yz_compare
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
  let g := yzCommonMap W φ ν κ hy hz
  have hya : ((g.comp (yzFromY W)).comp (yAffineToChart W)) = fy := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        change g (yzFromY W (yAffineToChart W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a))) =
          fy ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)
        rw [yAffineToChart_base, hyb]
        exact yzCommonMap_yBase W φ ν κ hy hz a
      · change g (yzFromY W (yAffineToChart W (affineU W))) = fy (affineU W)
        rw [yAffineToChart_x, hyu]
        exact yzCommonMap_yRatio W φ ν κ hy hz 0
    · change g (yzFromY W (yAffineToChart W (affineV W))) = fy (affineV W)
      rw [yAffineToChart_y, hyv]
      exact yzCommonMap_yRatio W φ ν κ hy hz 2
  have hza : ((g.comp (yzFromZ W)).comp (affineToChart W)) = fz := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        change g (yzFromZ W (affineToChart W (algebraMap A (AffineCoordinateRing W) a))) =
          fz (algebraMap A (AffineCoordinateRing W) a)
        rw [affineToChart_base, hzb]
        exact yzCommonMap_zBase W φ ν κ hy hz a
      · change g (yzFromZ W (affineToChart W (affineX W))) = fz (affineX W)
        rw [affineToChart_x, hzx]
        exact yzCommonMap_zRatio W φ ν κ hy hz 0
    · change g (yzFromZ W (affineToChart W (affineY W))) = fz (affineY W)
      rw [affineToChart_y, hzy]
      exact yzCommonMap_zRatio W φ ν κ hy hz 1
  have hyc : g.comp (yzFromY W) = fy.comp (yChartToAffine W) := by
    ext a
    have h := DFunLike.congr_fun hya (yChartToAffine W a)
    simpa only [RingHom.comp_apply, yAffineToChart_yChartToAffine] using! h
  have hzc : g.comp (yzFromZ W) = fz.comp (chartToAffine W) := by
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
  change Spec.map (CommRingCat.ofHom (yzFromY W) ≫ CommRingCat.ofHom g) ≫ _ =
    Spec.map (CommRingCat.ofHom (yzFromZ W) ≫ CommRingCat.ofHom g) ≫ _
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc]
  dsimp only [yzFromY, yzFromZ]
  rw [Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

end CommonChart

private theorem clearedEvaluation_relation (P : Fin 3 → SecantPairRing W)
    (hP : (W.map (algebraMap A (SecantPairRing W))).toProjective.Equation P) :
    MvPolynomial.eval₂Hom (algebraMap A (SecantPairRing W)) P
      W.toProjective.polynomial = 0 := by
  rw [WeierstrassCurve.Projective.equation_iff] at hP
  simpa [WeierstrassCurve.Projective.polynomial, WeierstrassCurve.map,
    WeierstrassCurve.toProjective] using hP

private def clearedEvaluation (P : Fin 3 → SecantPairRing W)
    (hP : (W.map (algebraMap A (SecantPairRing W))).toProjective.Equation P) :
    CoordinateRing W →+* SecantPairRing W :=
  Ideal.Quotient.lift (cubicIdeal W)
    (MvPolynomial.eval₂Hom (algebraMap A (SecantPairRing W)) P) (by
      have h : cubicIdeal W ≤
          RingHom.ker (MvPolynomial.eval₂Hom (algebraMap A (SecantPairRing W)) P) := by
        rw [cubicIdeal, Ideal.span_le]
        intro p hp
        rcases Set.mem_singleton_iff.mp hp with rfl
        exact clearedEvaluation_relation W P hP
      exact fun _ hp => h hp)

private theorem clearedEvaluation_coord (P : Fin 3 → SecantPairRing W)
    (hP : (W.map (algebraMap A (SecantPairRing W))).toProjective.Equation P) (i : Fin 3) :
    clearedEvaluation W P hP (coord W i) = P i := by
  change MvPolynomial.eval₂Hom (algebraMap A (SecantPairRing W)) P (MvPolynomial.X i) = P i
  simp

private theorem clearedEvaluation_base (P : Fin 3 → SecantPairRing W)
    (hP : (W.map (algebraMap A (SecantPairRing W))).toProjective.Equation P) (a : A) :
    clearedEvaluation W P hP (quotientMap W (MvPolynomial.C a)) =
      algebraMap A (SecantPairRing W) a := by
  change MvPolynomial.eval₂Hom (algebraMap A (SecantPairRing W)) P (MvPolynomial.C a) = _
  simp

private abbrev clearedOverlapRing (P : Fin 3 → SecantPairRing W) (d : SecantPairRing W) :=
  Localization.Away (P 1 * d)

private def clearedOverlapFromY (P : Fin 3 → SecantPairRing W) (d : SecantPairRing W) :
    Localization.Away (P 1) →+* clearedOverlapRing W P d :=
  IsLocalization.Away.awayToAwayRight
    (S := Localization.Away (P 1)) (P := clearedOverlapRing W P d) (P 1) d

private def clearedOverlapFromD (P : Fin 3 → SecantPairRing W) (d : SecantPairRing W) :
    Localization.Away d →+* clearedOverlapRing W P d :=
  IsLocalization.Away.awayToAwayLeft
    (S := Localization.Away d) (P := clearedOverlapRing W P d) d (P 1)

private theorem clearedOverlapFromY_pair (P : Fin 3 → SecantPairRing W)
    (d a : SecantPairRing W) :
    clearedOverlapFromY W P d (algebraMap (SecantPairRing W) (Localization.Away (P 1)) a) =
      algebraMap (SecantPairRing W) (clearedOverlapRing W P d) a :=
  IsLocalization.Away.awayToAwayRight_eq (P 1) d a

private theorem clearedOverlapFromD_pair (P : Fin 3 → SecantPairRing W)
    (d a : SecantPairRing W) :
    clearedOverlapFromD W P d (algebraMap (SecantPairRing W) (Localization.Away d) a) =
      algebraMap (SecantPairRing W) (clearedOverlapRing W P d) a :=
  IsLocalization.Away.awayToAwayLeft_eq d (P 1) a

/-- The two canonical restrictions to the chosen overlap form a pushout.
The coordinate triple and denominator stay abstract in this bridge. -/
theorem clearedOverlap_isPushout (P : Fin 3 → SecantPairRing W)
    (d : SecantPairRing W) :
    IsPushout
      (CommRingCat.ofHom
        (algebraMap (SecantPairRing W) (Localization.Away (P 1))))
      (CommRingCat.ofHom
        (algebraMap (SecantPairRing W) (Localization.Away d)))
      (CommRingCat.ofHom (clearedOverlapFromY W P d))
      (CommRingCat.ofHom (clearedOverlapFromD W P d)) :=
  chosenLocalizationAwayProduct_isPushout
    (R := SecantPairRing W)
    (Sx := Localization.Away (P 1))
    (Sy := Localization.Away d)
    (P := clearedOverlapRing W P d)
    (x := P 1) (y := d)
    (locX := Localization.isLocalization)
    (locY := Localization.isLocalization)
    (locP := Localization.isLocalization)
    (ix := clearedOverlapFromY W P d)
    (iy := clearedOverlapFromD W P d)
    (hix := clearedOverlapFromY_pair W P d)
    (hiy := clearedOverlapFromD_pair W P d)

private def clearedOverlapInvY (P : Fin 3 → SecantPairRing W) (d : SecantPairRing W) :
    clearedOverlapRing W P d :=
  clearedOverlapFromY W P d (IsLocalization.Away.invSelf (S := Localization.Away (P 1)) (P 1))

private def clearedOverlapInvD (P : Fin 3 → SecantPairRing W) (d : SecantPairRing W) :
    clearedOverlapRing W P d :=
  clearedOverlapFromD W P d (IsLocalization.Away.invSelf (S := Localization.Away d) d)

private theorem clearedOverlapInvY_spec (P : Fin 3 → SecantPairRing W) (d : SecantPairRing W) :
    algebraMap (SecantPairRing W) (clearedOverlapRing W P d) (P 1) *
      clearedOverlapInvY W P d = 1 := by
  have h := congrArg (clearedOverlapFromY W P d)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away (P 1)) (P 1))
  simpa only [map_mul, map_one, clearedOverlapFromY_pair, clearedOverlapInvY] using! h

private theorem clearedOverlapInvD_spec (P : Fin 3 → SecantPairRing W) (d : SecantPairRing W) :
    algebraMap (SecantPairRing W) (clearedOverlapRing W P d) d *
      clearedOverlapInvD W P d = 1 := by
  have h := congrArg (clearedOverlapFromD W P d)
    (IsLocalization.Away.mul_invSelf (S := Localization.Away d) d)
  simpa only [map_mul, map_one, clearedOverlapFromD_pair, clearedOverlapInvD] using! h

private def clearedOverlapEvaluation (P : Fin 3 → SecantPairRing W)
    (hP : (W.map (algebraMap A (SecantPairRing W))).toProjective.Equation P)
    (d : SecantPairRing W) : CoordinateRing W →+* clearedOverlapRing W P d :=
  (algebraMap (SecantPairRing W) (clearedOverlapRing W P d)).comp (clearedEvaluation W P hP)

private theorem clearedOverlapEvaluation_coord (P : Fin 3 → SecantPairRing W)
    (hP : (W.map (algebraMap A (SecantPairRing W))).toProjective.Equation P)
    (d : SecantPairRing W) (i : Fin 3) :
    clearedOverlapEvaluation W P hP d (coord W i) =
      algebraMap (SecantPairRing W) (clearedOverlapRing W P d) (P i) := by
  simp only [clearedOverlapEvaluation, RingHom.comp_apply, clearedEvaluation_coord]

private theorem clearedOverlapEvaluation_base (P : Fin 3 → SecantPairRing W)
    (hP : (W.map (algebraMap A (SecantPairRing W))).toProjective.Equation P)
    (d : SecantPairRing W) (a : A) :
    clearedOverlapEvaluation W P hP d (quotientMap W (MvPolynomial.C a)) =
      algebraMap (SecantPairRing W) (clearedOverlapRing W P d)
        (algebraMap A (SecantPairRing W) a) := by
  simp only [clearedOverlapEvaluation, RingHom.comp_apply, clearedEvaluation_base]

private theorem clearedOverlapEvaluation_y (P : Fin 3 → SecantPairRing W)
    (hP : (W.map (algebraMap A (SecantPairRing W))).toProjective.Equation P)
    (d : SecantPairRing W) :
    clearedOverlapEvaluation W P hP d (y W) * clearedOverlapInvY W P d = 1 := by
  change clearedOverlapEvaluation W P hP d (coord W 1) * _ = 1
  rw [clearedOverlapEvaluation_coord]
  exact clearedOverlapInvY_spec W P d

private theorem clearedOverlapEvaluation_z (P : Fin 3 → SecantPairRing W)
    (hP : (W.map (algebraMap A (SecantPairRing W))).toProjective.Equation P)
    (d : SecantPairRing W) (hZ : P 2 = d ^ 3) :
    clearedOverlapEvaluation W P hP d (z W) * clearedOverlapInvD W P d ^ 3 = 1 := by
  change clearedOverlapEvaluation W P hP d (coord W 2) * _ = 1
  rw [clearedOverlapEvaluation_coord, hZ, map_pow, ← mul_pow, clearedOverlapInvD_spec, one_pow]

private theorem clearedAddition_zero (d q : SecantPairRing W) :
    clearedAdditionCoordinates W d q 0 = d *
      (q ^ 2 + algebraMap A (SecantPairRing W) W.a₁ * q * d -
        (algebraMap A (SecantPairRing W) W.a₂ + tangentPairLeft W (affineX W) +
          tangentPairRight W (affineX W)) * d ^ 2) := rfl

private theorem clearedAddition_one (d q : SecantPairRing W) :
    clearedAdditionCoordinates W d q 1 =
      -(q + algebraMap A (SecantPairRing W) W.a₁ * d) *
        (q ^ 2 + algebraMap A (SecantPairRing W) W.a₁ * q * d -
          (algebraMap A (SecantPairRing W) W.a₂ + tangentPairLeft W (affineX W) +
            tangentPairRight W (affineX W)) * d ^ 2) +
      (q * tangentPairLeft W (affineX W) - d * tangentPairLeft W (affineY W) -
        algebraMap A (SecantPairRing W) W.a₃ * d) * d ^ 2 := rfl

private theorem cleared_normalize_x {T : Type*} [CommRing T]
    (a₁ a₂ x₁ x₂ d q δ : T) (hd : d * δ = 1) :
    (d * (q ^ 2 + a₁ * q * d - (a₂ + x₁ + x₂) * d ^ 2)) * δ ^ 3 =
      (q * δ) ^ 2 + a₁ * (q * δ) - a₂ - x₁ - x₂ := by
  calc
    _ = (q * δ) ^ 2 * (d * δ) + a₁ * (q * δ) * (d * δ) ^ 2 -
        (a₂ + x₁ + x₂) * (d * δ) ^ 3 := by ring
    _ = _ := by rw [hd]; ring

private theorem cleared_normalize_y {T : Type*} [CommRing T]
    (a₁ a₂ a₃ x₁ x₂ y₁ d q δ : T) (hd : d * δ = 1) :
    (-(q + a₁ * d) * (q ^ 2 + a₁ * q * d - (a₂ + x₁ + x₂) * d ^ 2) +
        (q * x₁ - d * y₁ - a₃ * d) * d ^ 2) * δ ^ 3 =
      -((q * δ) * (((q * δ) ^ 2 + a₁ * (q * δ) - a₂ - x₁ - x₂) - x₁) + y₁) -
        a₁ * ((q * δ) ^ 2 + a₁ * (q * δ) - a₂ - x₁ - x₂) - a₃ := by
  calc
    _ = -((q * δ) + a₁ * (d * δ)) *
        ((q * δ) ^ 2 + a₁ * (q * δ) * (d * δ) - (a₂ + x₁ + x₂) * (d * δ) ^ 2) +
      ((q * δ) * x₁ - (d * δ) * y₁ - a₃ * (d * δ)) * (d * δ) ^ 2 := by ring
    _ = _ := by rw [hd]; ring

private abbrev clearedOverlapPairMap (P : Fin 3 → SecantPairRing W) (d : SecantPairRing W) :
    SecantPairRing W →+* clearedOverlapRing W P d :=
  algebraMap (SecantPairRing W) (clearedOverlapRing W P d)

section ClearedOverlapNormalization

private def clearedOverlapRegularSelfAction :
    DistribMulAction (SecantPairRing W) (SecantPairRing W) :=
  (@Semiring.toModule (SecantPairRing W)
    (inferInstance : Semiring (SecantPairRing W))).toDistribMulAction

attribute [local instance] clearedOverlapRegularSelfAction

private theorem clearedOverlap_normalize_x (P : Fin 3 → SecantPairRing W)
    (d q : SecantPairRing W) :
    clearedOverlapPairMap W P d (clearedAdditionCoordinates W d q 0) *
        clearedOverlapInvD W P d ^ 3 =
      (clearedOverlapPairMap W P d q *
        clearedOverlapInvD W P d) ^ 2 +
      clearedOverlapPairMap W P d (algebraMap A (SecantPairRing W) W.a₁) *
        (clearedOverlapPairMap W P d q *
          clearedOverlapInvD W P d) -
      clearedOverlapPairMap W P d (algebraMap A (SecantPairRing W) W.a₂) -
      clearedOverlapPairMap W P d (tangentPairLeft W (affineX W)) -
      clearedOverlapPairMap W P d (tangentPairRight W (affineX W)) := by
  rw [clearedAddition_zero]
  simp only [
    RingHom.map_mul (α := SecantPairRing W) (β := clearedOverlapRing W P d)
      (clearedOverlapPairMap W P d),
    RingHom.map_pow (α := SecantPairRing W) (β := clearedOverlapRing W P d)
      (clearedOverlapPairMap W P d),
    RingHom.map_sub (α := SecantPairRing W) (β := clearedOverlapRing W P d)
      (clearedOverlapPairMap W P d),
    RingHom.map_add (α := SecantPairRing W) (β := clearedOverlapRing W P d)
      (clearedOverlapPairMap W P d)]
  exact cleared_normalize_x (T := clearedOverlapRing W P d)
    (clearedOverlapPairMap W P d (algebraMap A (SecantPairRing W) W.a₁))
    (clearedOverlapPairMap W P d (algebraMap A (SecantPairRing W) W.a₂))
    (clearedOverlapPairMap W P d (tangentPairLeft W (affineX W)))
    (clearedOverlapPairMap W P d (tangentPairRight W (affineX W)))
    (clearedOverlapPairMap W P d d)
    (clearedOverlapPairMap W P d q)
    (clearedOverlapInvD W P d)
    (clearedOverlapInvD_spec W P d)

private theorem clearedOverlap_normalize_y (P : Fin 3 → SecantPairRing W)
    (d q : SecantPairRing W) :
    clearedOverlapPairMap W P d (clearedAdditionCoordinates W d q 1) *
        clearedOverlapInvD W P d ^ 3 =
      let b : A →+* clearedOverlapRing W P d :=
        (clearedOverlapPairMap W P d).comp (algebraMap A (SecantPairRing W));
      let l : AffineCoordinateRing W →+* clearedOverlapRing W P d :=
        (clearedOverlapPairMap W P d).comp (tangentPairLeft W);
      let r : AffineCoordinateRing W →+* clearedOverlapRing W P d :=
        (clearedOverlapPairMap W P d).comp (tangentPairRight W);
      let t : clearedOverlapRing W P d :=
        clearedOverlapPairMap W P d q * clearedOverlapInvD W P d;
      let X : clearedOverlapRing W P d :=
        t ^ 2 + b W.a₁ * t - b W.a₂ - l (affineX W) - r (affineX W);
      -(t * (X - l (affineX W)) + l (affineY W)) - b W.a₁ * X - b W.a₃ := by
  rw [clearedAddition_one]
  dsimp only
  simp only [
    RingHom.map_neg (α := SecantPairRing W) (β := clearedOverlapRing W P d)
      (clearedOverlapPairMap W P d),
    RingHom.map_mul (α := SecantPairRing W) (β := clearedOverlapRing W P d)
      (clearedOverlapPairMap W P d),
    RingHom.map_pow (α := SecantPairRing W) (β := clearedOverlapRing W P d)
      (clearedOverlapPairMap W P d),
    RingHom.map_sub (α := SecantPairRing W) (β := clearedOverlapRing W P d)
      (clearedOverlapPairMap W P d),
    RingHom.map_add (α := SecantPairRing W) (β := clearedOverlapRing W P d)
      (clearedOverlapPairMap W P d), RingHom.comp_apply]
  exact cleared_normalize_y (T := clearedOverlapRing W P d)
    (clearedOverlapPairMap W P d (algebraMap A (SecantPairRing W) W.a₁))
    (clearedOverlapPairMap W P d (algebraMap A (SecantPairRing W) W.a₂))
    (clearedOverlapPairMap W P d (algebraMap A (SecantPairRing W) W.a₃))
    (clearedOverlapPairMap W P d (tangentPairLeft W (affineX W)))
    (clearedOverlapPairMap W P d (tangentPairRight W (affineX W)))
    (clearedOverlapPairMap W P d (tangentPairLeft W (affineY W)))
    (clearedOverlapPairMap W P d d)
    (clearedOverlapPairMap W P d q)
    (clearedOverlapInvD W P d)
    (clearedOverlapInvD_spec W P d)

end ClearedOverlapNormalization

private theorem cleared_secant_x :
    clearedOverlapFromD W (clearedSecantCoordinates W) (secantDifference W) (secantSumX W) =
      algebraMap (SecantPairRing W)
          (clearedOverlapRing W (clearedSecantCoordinates W) (secantDifference W))
          (clearedSecantCoordinates W 0) *
        clearedOverlapInvD W (clearedSecantCoordinates W) (secantDifference W) ^ 3 := by
  change clearedOverlapFromD W (clearedSecantCoordinates W) (secantDifference W) (secantSumX W) =
    algebraMap (SecantPairRing W)
      (clearedOverlapRing W (clearedSecantCoordinates W) (secantDifference W))
      (clearedAdditionCoordinates W (secantDifference W)
        (tangentPairLeft W (affineY W) - tangentPairRight W (affineY W)) 0) *
      clearedOverlapInvD W (clearedSecantCoordinates W) (secantDifference W) ^ 3
  rw [clearedOverlap_normalize_x W (clearedSecantCoordinates W) (secantDifference W)
    (tangentPairLeft W (affineY W) - tangentPairRight W (affineY W))]
  simp only [secantSumX, secantSlope, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.toAffine, WeierstrassCurve.map, secantBaseMap, secantLeft, secantRight,
    tangentPairLeft, tangentPairRight, RingHom.comp_apply, clearedOverlapInvD, secantInverse,
    RingHom.map_sub (α := SecantRing W) (β := clearedOverlapRing W (clearedSecantCoordinates W) (secantDifference W))
      (clearedOverlapFromD W (clearedSecantCoordinates W) (secantDifference W)),
    RingHom.map_add (α := SecantRing W) (β := clearedOverlapRing W (clearedSecantCoordinates W) (secantDifference W))
      (clearedOverlapFromD W (clearedSecantCoordinates W) (secantDifference W)),
    RingHom.map_mul (α := SecantRing W) (β := clearedOverlapRing W (clearedSecantCoordinates W) (secantDifference W))
      (clearedOverlapFromD W (clearedSecantCoordinates W) (secantDifference W)),
    RingHom.map_pow (α := SecantRing W) (β := clearedOverlapRing W (clearedSecantCoordinates W) (secantDifference W))
      (clearedOverlapFromD W (clearedSecantCoordinates W) (secantDifference W)),
    RingHom.map_sub (α := SecantPairRing W) (β := clearedOverlapRing W (clearedSecantCoordinates W) (secantDifference W))
      (clearedOverlapPairMap W (clearedSecantCoordinates W) (secantDifference W)),
    clearedOverlapFromD_pair W (clearedSecantCoordinates W) (secantDifference W)]

private theorem cleared_secant_y :
    clearedOverlapFromD W (clearedSecantCoordinates W) (secantDifference W) (secantSumY W) =
      algebraMap (SecantPairRing W)
          (clearedOverlapRing W (clearedSecantCoordinates W) (secantDifference W))
          (clearedSecantCoordinates W 1) *
        clearedOverlapInvD W (clearedSecantCoordinates W) (secantDifference W) ^ 3 := by
  change clearedOverlapFromD W (clearedSecantCoordinates W) (secantDifference W) (secantSumY W) =
    algebraMap (SecantPairRing W)
      (clearedOverlapRing W (clearedSecantCoordinates W) (secantDifference W))
      (clearedAdditionCoordinates W (secantDifference W)
        (tangentPairLeft W (affineY W) - tangentPairRight W (affineY W)) 1) *
      clearedOverlapInvD W (clearedSecantCoordinates W) (secantDifference W) ^ 3
  rw [clearedOverlap_normalize_y W (clearedSecantCoordinates W) (secantDifference W)
    (tangentPairLeft W (affineY W) - tangentPairRight W (affineY W))]
  dsimp only
  simp only [secantSumY, secantSlope, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.toAffine, WeierstrassCurve.map, secantBaseMap, secantLeft, secantRight,
    tangentPairLeft, tangentPairRight, RingHom.comp_apply, clearedOverlapInvD, secantInverse,
    RingHom.map_neg (α := SecantRing W) (β := clearedOverlapRing W (clearedSecantCoordinates W) (secantDifference W))
      (clearedOverlapFromD W (clearedSecantCoordinates W) (secantDifference W)),
    RingHom.map_sub (α := SecantRing W) (β := clearedOverlapRing W (clearedSecantCoordinates W) (secantDifference W))
      (clearedOverlapFromD W (clearedSecantCoordinates W) (secantDifference W)),
    RingHom.map_add (α := SecantRing W) (β := clearedOverlapRing W (clearedSecantCoordinates W) (secantDifference W))
      (clearedOverlapFromD W (clearedSecantCoordinates W) (secantDifference W)),
    RingHom.map_mul (α := SecantRing W) (β := clearedOverlapRing W (clearedSecantCoordinates W) (secantDifference W))
      (clearedOverlapFromD W (clearedSecantCoordinates W) (secantDifference W)),
    RingHom.map_pow (α := SecantRing W) (β := clearedOverlapRing W (clearedSecantCoordinates W) (secantDifference W))
      (clearedOverlapFromD W (clearedSecantCoordinates W) (secantDifference W)),
    RingHom.map_sub (α := SecantPairRing W) (β := clearedOverlapRing W (clearedSecantCoordinates W) (secantDifference W))
      (clearedOverlapPairMap W (clearedSecantCoordinates W) (secantDifference W)),
    clearedOverlapFromD_pair W (clearedSecantCoordinates W) (secantDifference W)]

private theorem cleared_tangent_x :
    clearedOverlapFromD W (clearedTangentCoordinates W) (tangentDenominator W)
        (tangentNeighborhoodSumX W) =
      algebraMap (SecantPairRing W)
          (clearedOverlapRing W (clearedTangentCoordinates W) (tangentDenominator W))
          (clearedTangentCoordinates W 0) *
        clearedOverlapInvD W (clearedTangentCoordinates W) (tangentDenominator W) ^ 3 := by
  change clearedOverlapFromD W (clearedTangentCoordinates W) (tangentDenominator W)
      (tangentNeighborhoodSumX W) =
    algebraMap (SecantPairRing W)
      (clearedOverlapRing W (clearedTangentCoordinates W) (tangentDenominator W))
      (clearedAdditionCoordinates W (tangentDenominator W) (tangentNumerator W) 0) *
      clearedOverlapInvD W (clearedTangentCoordinates W) (tangentDenominator W) ^ 3
  rw [clearedOverlap_normalize_x W (clearedTangentCoordinates W) (tangentDenominator W)
    (tangentNumerator W)]
  simp only [tangentNeighborhoodSumX, tangentNeighborhoodSlope, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.toAffine, WeierstrassCurve.map, tangentNeighborhoodBaseMap,
    tangentNeighborhoodLeft, tangentNeighborhoodRight, RingHom.comp_apply,
    clearedOverlapInvD, tangentNeighborhoodInverse,
    RingHom.map_sub (α := TangentNeighborhoodRing W) (β := clearedOverlapRing W (clearedTangentCoordinates W) (tangentDenominator W))
      (clearedOverlapFromD W (clearedTangentCoordinates W) (tangentDenominator W)),
    RingHom.map_add (α := TangentNeighborhoodRing W) (β := clearedOverlapRing W (clearedTangentCoordinates W) (tangentDenominator W))
      (clearedOverlapFromD W (clearedTangentCoordinates W) (tangentDenominator W)),
    RingHom.map_mul (α := TangentNeighborhoodRing W) (β := clearedOverlapRing W (clearedTangentCoordinates W) (tangentDenominator W))
      (clearedOverlapFromD W (clearedTangentCoordinates W) (tangentDenominator W)),
    RingHom.map_pow (α := TangentNeighborhoodRing W) (β := clearedOverlapRing W (clearedTangentCoordinates W) (tangentDenominator W))
      (clearedOverlapFromD W (clearedTangentCoordinates W) (tangentDenominator W)),
    clearedOverlapFromD_pair W (clearedTangentCoordinates W) (tangentDenominator W)]

private theorem cleared_tangent_y :
    clearedOverlapFromD W (clearedTangentCoordinates W) (tangentDenominator W)
        (tangentNeighborhoodSumY W) =
      algebraMap (SecantPairRing W)
          (clearedOverlapRing W (clearedTangentCoordinates W) (tangentDenominator W))
          (clearedTangentCoordinates W 1) *
        clearedOverlapInvD W (clearedTangentCoordinates W) (tangentDenominator W) ^ 3 := by
  change clearedOverlapFromD W (clearedTangentCoordinates W) (tangentDenominator W)
      (tangentNeighborhoodSumY W) =
    algebraMap (SecantPairRing W)
      (clearedOverlapRing W (clearedTangentCoordinates W) (tangentDenominator W))
      (clearedAdditionCoordinates W (tangentDenominator W) (tangentNumerator W) 1) *
      clearedOverlapInvD W (clearedTangentCoordinates W) (tangentDenominator W) ^ 3
  rw [clearedOverlap_normalize_y W (clearedTangentCoordinates W) (tangentDenominator W)
    (tangentNumerator W)]
  dsimp only
  simp only [tangentNeighborhoodSumY, tangentNeighborhoodSlope, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.toAffine, WeierstrassCurve.map, tangentNeighborhoodBaseMap,
    tangentNeighborhoodLeft, tangentNeighborhoodRight, RingHom.comp_apply,
    clearedOverlapInvD, tangentNeighborhoodInverse,
    RingHom.map_neg (α := TangentNeighborhoodRing W) (β := clearedOverlapRing W (clearedTangentCoordinates W) (tangentDenominator W))
      (clearedOverlapFromD W (clearedTangentCoordinates W) (tangentDenominator W)),
    RingHom.map_sub (α := TangentNeighborhoodRing W) (β := clearedOverlapRing W (clearedTangentCoordinates W) (tangentDenominator W))
      (clearedOverlapFromD W (clearedTangentCoordinates W) (tangentDenominator W)),
    RingHom.map_add (α := TangentNeighborhoodRing W) (β := clearedOverlapRing W (clearedTangentCoordinates W) (tangentDenominator W))
      (clearedOverlapFromD W (clearedTangentCoordinates W) (tangentDenominator W)),
    RingHom.map_mul (α := TangentNeighborhoodRing W) (β := clearedOverlapRing W (clearedTangentCoordinates W) (tangentDenominator W))
      (clearedOverlapFromD W (clearedTangentCoordinates W) (tangentDenominator W)),
    RingHom.map_pow (α := TangentNeighborhoodRing W) (β := clearedOverlapRing W (clearedTangentCoordinates W) (tangentDenominator W))
      (clearedOverlapFromD W (clearedTangentCoordinates W) (tangentDenominator W)),
    clearedOverlapFromD_pair W (clearedTangentCoordinates W) (tangentDenominator W)]

/-- The actual simultaneous Y and secant-denominator principal localization. -/
abbrev ClearedSecantYZOverlapRing :=
  Localization.Away (clearedSecantCoordinates W 1 * secantDifference W)

/-- The actual simultaneous Y and tangent-denominator principal localization. -/
abbrev ClearedTangentYZOverlapRing :=
  Localization.Away (clearedTangentCoordinates W 1 * tangentDenominator W)

/-- Restriction from the cleared secant Y ring, using `awayToAwayRight`. -/
def clearedSecantYZOverlapFromY : ClearedSecantYRing W →+* ClearedSecantYZOverlapRing W :=
  clearedOverlapFromY W (clearedSecantCoordinates W) (secantDifference W)

/-- Restriction from the accepted secant ring, using `awayToAwayLeft`. -/
def clearedSecantYZOverlapFromSecant : SecantRing W →+* ClearedSecantYZOverlapRing W :=
  clearedOverlapFromD W (clearedSecantCoordinates W) (secantDifference W)

/-- Restriction from the cleared tangent Y ring, using `awayToAwayRight`. -/
def clearedTangentYZOverlapFromY : ClearedTangentYRing W →+* ClearedTangentYZOverlapRing W :=
  clearedOverlapFromY W (clearedTangentCoordinates W) (tangentDenominator W)

/-- Restriction from the accepted tangent ring, using `awayToAwayLeft`. -/
def clearedTangentYZOverlapFromTangent :
    TangentNeighborhoodRing W →+* ClearedTangentYZOverlapRing W :=
  clearedOverlapFromD W (clearedTangentCoordinates W) (tangentDenominator W)

/-- The named secant Y restriction agrees with the overlap's base map. -/
theorem clearedSecantYZOverlapFromY_pair (r : SecantPairRing W) :
    clearedSecantYZOverlapFromY W
        (algebraMap (SecantPairRing W) (ClearedSecantYRing W) r) =
      algebraMap (SecantPairRing W) (ClearedSecantYZOverlapRing W) r :=
  clearedOverlapFromY_pair W (clearedSecantCoordinates W) (secantDifference W) r

/-- The named secant restriction agrees with the overlap's base map. -/
theorem clearedSecantYZOverlapFromSecant_pair (r : SecantPairRing W) :
    clearedSecantYZOverlapFromSecant W
        (algebraMap (SecantPairRing W) (SecantRing W) r) =
      algebraMap (SecantPairRing W) (ClearedSecantYZOverlapRing W) r :=
  clearedOverlapFromD_pair W (clearedSecantCoordinates W) (secantDifference W) r

/-- The named tangent Y restriction agrees with the overlap's base map. -/
theorem clearedTangentYZOverlapFromY_pair (r : SecantPairRing W) :
    clearedTangentYZOverlapFromY W
        (algebraMap (SecantPairRing W) (ClearedTangentYRing W) r) =
      algebraMap (SecantPairRing W) (ClearedTangentYZOverlapRing W) r :=
  clearedOverlapFromY_pair W (clearedTangentCoordinates W) (tangentDenominator W) r

/-- The named tangent restriction agrees with the overlap's base map. -/
theorem clearedTangentYZOverlapFromTangent_pair (r : SecantPairRing W) :
    clearedTangentYZOverlapFromTangent W
        (algebraMap (SecantPairRing W) (TangentNeighborhoodRing W) r) =
      algebraMap (SecantPairRing W) (ClearedTangentYZOverlapRing W) r :=
  clearedOverlapFromD_pair W (clearedTangentCoordinates W) (tangentDenominator W) r

def clearedSecantYZOverlapScheme : Scheme := Spec (CommRingCat.of (ClearedSecantYZOverlapRing W))

def clearedTangentYZOverlapScheme : Scheme := Spec (CommRingCat.of (ClearedTangentYZOverlapRing W))

def clearedSecantYZOverlapToY : clearedSecantYZOverlapScheme W ⟶ clearedSecantYScheme W :=
  Spec.map (CommRingCat.ofHom (clearedSecantYZOverlapFromY W))

def clearedSecantYZOverlapToSecant : clearedSecantYZOverlapScheme W ⟶ secantScheme W :=
  Spec.map (CommRingCat.ofHom (clearedSecantYZOverlapFromSecant W))

def clearedTangentYZOverlapToY : clearedTangentYZOverlapScheme W ⟶ clearedTangentYScheme W :=
  Spec.map (CommRingCat.ofHom (clearedTangentYZOverlapFromY W))

def clearedTangentYZOverlapToTangent :
    clearedTangentYZOverlapScheme W ⟶ tangentNeighborhoodScheme W :=
  Spec.map (CommRingCat.ofHom (clearedTangentYZOverlapFromTangent W))

/-- The cleared secant Y morphism agrees with the accepted secant morphism on
its actual Y/Z overlap, as an equality of morphisms to the original cubic. -/
theorem clearedSecantYZOverlap_sum :
    clearedSecantYZOverlapToY W ≫ clearedSecantYSum W =
      clearedSecantYZOverlapToSecant W ≫ secantSum W := by
  simp only [clearedSecantYZOverlapToY, clearedSecantYZOverlapToSecant,
    clearedSecantYSum, secantSum, ← Category.assoc, ← Spec.map_comp]
  simp only [Category.assoc]
  change Spec.map (CommRingCat.ofHom
      ((clearedOverlapFromY W (clearedSecantCoordinates W) (secantDifference W)).comp
        (clearedSecantYRingHom W))) ≫
        (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι =
    Spec.map (CommRingCat.ofHom
      ((clearedOverlapFromD W (clearedSecantCoordinates W) (secantDifference W)).comp
        (secantSumRingHom W))) ≫ affineChartInclusion W
  apply yz_compare W
    (clearedOverlapEvaluation W (clearedSecantCoordinates W) (clearedSecantCoordinates_equation W)
      (secantDifference W))
    (clearedOverlapInvY W (clearedSecantCoordinates W) (secantDifference W))
    (clearedOverlapInvD W (clearedSecantCoordinates W) (secantDifference W) ^ 3)
    (clearedOverlapEvaluation_y W _ _ _)
    (clearedOverlapEvaluation_z W _ _ _ rfl)
  · intro a
    simp only [RingHom.comp_apply, clearedSecantYRingHom_base, clearedSecantYBaseMap,
      clearedOverlapFromY_pair, clearedOverlapEvaluation_base]
  · simp only [RingHom.comp_apply, clearedSecantYRingHom_U, clearedSecantYU,
      map_mul, clearedOverlapFromY_pair, clearedOverlapEvaluation_coord, clearedOverlapInvY]
  · simp only [RingHom.comp_apply, clearedSecantYRingHom_V, clearedSecantYV,
      map_mul, clearedOverlapFromY_pair, clearedOverlapEvaluation_coord, clearedOverlapInvY]
  · intro a
    simp only [RingHom.comp_apply, secantSumRingHom_base, secantBaseMap,
      clearedOverlapFromD_pair, clearedOverlapEvaluation_base]
  · simp only [RingHom.comp_apply, secantSumRingHom_X, clearedOverlapEvaluation_coord]
    exact cleared_secant_x W
  · simp only [RingHom.comp_apply, secantSumRingHom_Y, clearedOverlapEvaluation_coord]
    exact cleared_secant_y W

/-- The cleared tangent Y morphism agrees with the accepted tangent-neighborhood
morphism on its actual Y/Z overlap, including the part lying over the diagonal. -/
theorem clearedTangentYZOverlap_sum :
    clearedTangentYZOverlapToY W ≫ clearedTangentYSum W =
      clearedTangentYZOverlapToTangent W ≫ tangentNeighborhoodSum W := by
  simp only [clearedTangentYZOverlapToY, clearedTangentYZOverlapToTangent,
    clearedTangentYSum, tangentNeighborhoodSum, ← Category.assoc, ← Spec.map_comp]
  simp only [Category.assoc]
  change Spec.map (CommRingCat.ofHom
      ((clearedOverlapFromY W (clearedTangentCoordinates W) (tangentDenominator W)).comp
        (clearedTangentYRingHom W))) ≫
        (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι =
    Spec.map (CommRingCat.ofHom
      ((clearedOverlapFromD W (clearedTangentCoordinates W) (tangentDenominator W)).comp
        (tangentNeighborhoodSumRingHom W))) ≫ affineChartInclusion W
  apply yz_compare W
    (clearedOverlapEvaluation W (clearedTangentCoordinates W) (clearedTangentCoordinates_equation W)
      (tangentDenominator W))
    (clearedOverlapInvY W (clearedTangentCoordinates W) (tangentDenominator W))
    (clearedOverlapInvD W (clearedTangentCoordinates W) (tangentDenominator W) ^ 3)
    (clearedOverlapEvaluation_y W _ _ _)
    (clearedOverlapEvaluation_z W _ _ _ rfl)
  · intro a
    simp only [RingHom.comp_apply, clearedTangentYRingHom_base, clearedTangentYBaseMap,
      clearedOverlapFromY_pair, clearedOverlapEvaluation_base]
  · simp only [RingHom.comp_apply, clearedTangentYRingHom_U, clearedTangentYU,
      map_mul, clearedOverlapFromY_pair, clearedOverlapEvaluation_coord, clearedOverlapInvY]
  · simp only [RingHom.comp_apply, clearedTangentYRingHom_V, clearedTangentYV,
      map_mul, clearedOverlapFromY_pair, clearedOverlapEvaluation_coord, clearedOverlapInvY]
  · intro a
    simp only [RingHom.comp_apply, tangentNeighborhoodSumRingHom_base, tangentNeighborhoodBaseMap,
      clearedOverlapFromD_pair, clearedOverlapEvaluation_base]
  · simp only [RingHom.comp_apply, tangentNeighborhoodSumRingHom_X, clearedOverlapEvaluation_coord]
    exact cleared_tangent_x W
  · simp only [RingHom.comp_apply, tangentNeighborhoodSumRingHom_Y, clearedOverlapEvaluation_coord]
    exact cleared_tangent_y W

end VasiuICM.WeierstrassCubic


