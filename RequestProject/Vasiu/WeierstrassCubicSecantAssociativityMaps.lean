import RequestProject.Vasiu.WeierstrassCubicSecantAssociativityAlgebra
import RequestProject.Vasiu.WeierstrassCubicClearedCoverageAlgebra

/-! # Associativity of actual secant-ring maps

The five compatibilities are equalities of actual input ring maps. They
express two composable secant pairs sharing the same three original inputs.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)
variable {R : Type u} [CommRing R]

theorem secantMap_sumX (f : SecantRing W →+* R) :
    f (secantSumRingHom W (affineX W)) =
      (W.map (f.comp (secantBaseMap W))).toAffine.addX
        (f (secantLeft W (affineX W))) (f (secantRight W (affineX W))) (f (secantSlope W)) := by
  simp only [secantSumRingHom_X, secantSumX, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.map, RingHom.comp_apply,
    RingHom.map_add (α := SecantRing W) (β := R) f,
    RingHom.map_sub (α := SecantRing W) (β := R) f,
    RingHom.map_mul (α := SecantRing W) (β := R) f,
    RingHom.map_pow (α := SecantRing W) (β := R) f]

theorem secantMap_sumY (f : SecantRing W →+* R) :
    f (secantSumRingHom W (affineY W)) =
      (W.map (f.comp (secantBaseMap W))).toAffine.addY
        (f (secantLeft W (affineX W))) (f (secantRight W (affineX W)))
        (f (secantLeft W (affineY W))) (f (secantSlope W)) := by
  simp only [secantSumRingHom_Y, secantSumY, secantSumX,
    WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.map, RingHom.comp_apply,
    RingHom.map_add (α := SecantRing W) (β := R) f,
    RingHom.map_sub (α := SecantRing W) (β := R) f,
    RingHom.map_mul (α := SecantRing W) (β := R) f,
    RingHom.map_pow (α := SecantRing W) (β := R) f,
    RingHom.map_neg (α := SecantRing W) (β := R) f]

theorem secantMap_slope (f : SecantRing W →+* R) :
    f (secantSlope W)*(f (secantLeft W (affineX W))-f (secantRight W (affineX W))) =
      f (secantLeft W (affineY W))-f (secantRight W (affineY W)) := by
  have hi := congrArg f (secantInverse_mul_difference W)
  simp only [map_mul, map_sub, map_one] at hi
  simp only [secantSlope, map_mul, map_sub]
  linear_combination (f (secantLeft W (affineY W))-f (secantRight W (affineY W)))*hi

theorem secantMap_difference_isUnit (f : SecantRing W →+* R) :
    IsUnit (f (secantLeft W (affineX W))-f (secantRight W (affineX W))) := by
  have hi := congrArg f (secantInverse_mul_difference W)
  simp only [map_mul, map_sub, map_one] at hi
  exact ⟨⟨f (secantLeft W (affineX W))-f (secantRight W (affineX W)),
    f (secantInverse W),
    (mul_comm (f (secantLeft W (affineX W))-f (secantRight W (affineX W)))
      (f (secantInverse W))).trans hi, hi⟩, rfl⟩

theorem secantMap_left_equation (f : SecantRing W →+* R) :
    (W.map (f.comp (secantBaseMap W))).toAffine.Equation
      (f (secantLeft W (affineX W))) (f (secantLeft W (affineY W))) := by
  have hb : (f.comp (secantLeft W)).comp (algebraMap A (AffineCoordinateRing W)) =
      f.comp (secantBaseMap W) := by
    ext a
    simp only [RingHom.comp_apply, secantLeft_base]
  simpa only [hb, RingHom.comp_apply] using!
    affineCoordinateRing_equation_map W (f.comp (secantLeft W))

theorem secantMap_right_equation (f : SecantRing W →+* R) :
    (W.map (f.comp (secantBaseMap W))).toAffine.Equation
      (f (secantRight W (affineX W))) (f (secantRight W (affineY W))) := by
  have hb : (f.comp (secantRight W)).comp (algebraMap A (AffineCoordinateRing W)) =
      f.comp (secantBaseMap W) := by
    ext a
    simp only [RingHom.comp_apply, secantRight_base]
  simpa only [hb, RingHom.comp_apply] using!
    affineCoordinateRing_equation_map W (f.comp (secantRight W))

/-- Actual iterated secant maps with the same three inputs have the same output. -/
theorem secantRingMaps_associativity
    (f₁₂ f₂₃ fL fR : SecantRing W →+* R)
    (h₂ : f₁₂.comp (secantRight W) = f₂₃.comp (secantLeft W))
    (hL₁ : fL.comp (secantLeft W) = f₁₂.comp (secantSumRingHom W))
    (hL₂ : fL.comp (secantRight W) = f₂₃.comp (secantRight W))
    (hR₁ : fR.comp (secantLeft W) = f₂₃.comp (secantSumRingHom W))
    (hR₂ : fR.comp (secantRight W) = f₁₂.comp (secantLeft W)) :
    fL.comp (secantSumRingHom W) = fR.comp (secantSumRingHom W) := by
  have hb₂₃ : f₂₃.comp (secantBaseMap W) = f₁₂.comp (secantBaseMap W) := by
    ext a
    simpa only [RingHom.comp_apply, secantLeft_base, secantRight_base] using!
      RingHom.congr_fun h₂.symm (algebraMap A (AffineCoordinateRing W) a)
  have hbL : fL.comp (secantBaseMap W) = f₁₂.comp (secantBaseMap W) := by
    ext a
    simpa only [RingHom.comp_apply, secantLeft_base, secantSumRingHom_base] using!
      RingHom.congr_fun hL₁ (algebraMap A (AffineCoordinateRing W) a)
  have hbR : fR.comp (secantBaseMap W) = f₁₂.comp (secantBaseMap W) := by
    ext a
    simpa only [RingHom.comp_apply, secantLeft_base, secantRight_base] using!
      RingHom.congr_fun hR₂ (algebraMap A (AffineCoordinateRing W) a)
  let V := W.map (f₁₂.comp (secantBaseMap W))
  let x₁ := f₁₂ (secantLeft W (affineX W))
  let y₁ := f₁₂ (secantLeft W (affineY W))
  let x₂ := f₁₂ (secantRight W (affineX W))
  let y₂ := f₁₂ (secantRight W (affineY W))
  let x₃ := f₂₃ (secantRight W (affineX W))
  let y₃ := f₂₃ (secantRight W (affineY W))
  let l := f₁₂ (secantSlope W)
  let m := f₂₃ (secantSlope W)
  let t := fL (secantSlope W)
  let v := fR (secantSlope W)
  have h₂x : f₂₃ (secantLeft W (affineX W)) = x₂ :=
    RingHom.congr_fun h₂.symm (affineX W)
  have h₂y : f₂₃ (secantLeft W (affineY W)) = y₂ :=
    RingHom.congr_fun h₂.symm (affineY W)
  have hLx : fL (secantLeft W (affineX W)) = V.toAffine.addX x₁ x₂ l := by
    rw [show fL (secantLeft W (affineX W)) = f₁₂ (secantSumRingHom W (affineX W)) from
      RingHom.congr_fun hL₁ (affineX W), secantMap_sumX]
  have hLy : fL (secantLeft W (affineY W)) = V.toAffine.addY x₁ x₂ y₁ l := by
    rw [show fL (secantLeft W (affineY W)) = f₁₂ (secantSumRingHom W (affineY W)) from
      RingHom.congr_fun hL₁ (affineY W), secantMap_sumY]
  have hLx₃ : fL (secantRight W (affineX W)) = x₃ := RingHom.congr_fun hL₂ (affineX W)
  have hLy₃ : fL (secantRight W (affineY W)) = y₃ := RingHom.congr_fun hL₂ (affineY W)
  have hRx : fR (secantLeft W (affineX W)) = V.toAffine.addX x₂ x₃ m := by
    rw [show fR (secantLeft W (affineX W)) = f₂₃ (secantSumRingHom W (affineX W)) from
      RingHom.congr_fun hR₁ (affineX W), secantMap_sumX, hb₂₃, h₂x]
  have hRy : fR (secantLeft W (affineY W)) = V.toAffine.addY x₂ x₃ y₂ m := by
    rw [show fR (secantLeft W (affineY W)) = f₂₃ (secantSumRingHom W (affineY W)) from
      RingHom.congr_fun hR₁ (affineY W), secantMap_sumY, hb₂₃, h₂x, h₂y]
  have hRx₁ : fR (secantRight W (affineX W)) = x₁ := RingHom.congr_fun hR₂ (affineX W)
  have hRy₁ : fR (secantRight W (affineY W)) = y₁ := RingHom.congr_fun hR₂ (affineY W)
  have h₃ : V.toAffine.Equation x₃ y₃ := by
    simpa only [hb₂₃] using! secantMap_right_equation W f₂₃
  have hm : m*(x₃-x₂) = y₃-y₂ := by
    have h := secantMap_slope W f₂₃
    rw [h₂x, h₂y] at h
    dsimp only [m, x₃, y₃]
    linear_combination -h
  have ht : t*(V.toAffine.addX x₁ x₂ l-x₃) = V.toAffine.addY x₁ x₂ y₁ l-y₃ := by
    simpa only [hLx, hLy, hLx₃, hLy₃] using! secantMap_slope W fL
  have hv : v*(V.toAffine.addX x₂ x₃ m-x₁) = V.toAffine.addY x₂ x₃ y₂ m-y₁ := by
    simpa only [hRx, hRy, hRx₁, hRy₁] using! secantMap_slope W fR
  have h₃₂ : IsUnit (x₃-x₂) := by
    have h := (secantMap_difference_isUnit W f₂₃).neg
    simpa only [h₂x, neg_sub] using! h
  have hDu : IsUnit (V.toAffine.addX x₁ x₂ l-x₃) := by
    simpa only [hLx, hLx₃] using! secantMap_difference_isUnit W fL
  have hEu : IsUnit (V.toAffine.addX x₂ x₃ m-x₁) := by
    simpa only [hRx, hRx₁] using! secantMap_difference_isUnit W fR
  obtain ⟨hx, hy⟩ := secant_associativity_cyclic_of_unit_differences V
    x₁ x₂ x₃ y₁ y₂ y₃ l m t v (secantMap_left_equation W f₁₂)
    (secantMap_right_equation W f₁₂) h₃ (secantMap_slope W f₁₂) hm ht hv
    (secantMap_difference_isUnit W f₁₂) h₃₂ hDu hEu
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change fL (secantSumRingHom W (algebraMap A (AffineCoordinateRing W) a)) =
        fR (secantSumRingHom W (algebraMap A (AffineCoordinateRing W) a))
      simp only [secantSumRingHom_base]
      exact (RingHom.congr_fun hbL a).trans (RingHom.congr_fun hbR a).symm
    · change fL (secantSumRingHom W (affineX W)) = fR (secantSumRingHom W (affineX W))
      simpa only [secantMap_sumX, hbL, hbR, hLx, hLx₃, hRx, hRx₁] using! hx
  · change fL (secantSumRingHom W (affineY W)) = fR (secantSumRingHom W (affineY W))
    simpa only [secantMap_sumY, hbL, hbR, hLx, hLx₃, hLy, hRx, hRx₁, hRy] using! hy

end VasiuICM.WeierstrassCubic
