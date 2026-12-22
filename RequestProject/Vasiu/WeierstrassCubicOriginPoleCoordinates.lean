import RequestProject.Vasiu.WeierstrassCubicOriginParameter

/-! # Original affine coordinates on the punctured origin neighbourhood

Localize the actual Y-chart first at d and then at its actual parameter U.
The relation V*d = U^3 supplies the inverse of V, so the original point
[U:1:V] normalizes to an actual point of the original affine Weierstrass
equation. Descending that equation constructs the affine-coordinate ring
map; its original generators satisfy x*U^2 = d and y*U^3 = d.

All coefficients and all commutative coefficient rings are retained.
No coordinate isomorphism or affine-coordinate map is assumed as data.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
open scoped Polynomial.Bivariate
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The actual neighbourhood D(d) with its regular origin parameter inverted. -/
abbrev PuncturedOriginRing := Localization.Away (originParameterU W)

private instance puncturedOriginRing_commRing : CommRing (PuncturedOriginRing W) :=
  inferInstanceAs (CommRing (Localization.Away (originParameterU W)))

def puncturedOriginMap : OriginParameterRing W →+* PuncturedOriginRing W :=
  algebraMap _ _

def puncturedOriginYMap : YAffineRing W →+* PuncturedOriginRing W :=
  (puncturedOriginMap W).comp (originParameterMap W)

def puncturedOriginBase : A →+* PuncturedOriginRing W :=
  (puncturedOriginYMap W).comp ((algebraMap A (YAffineRing W) : A →+* YAffineRing W))

def puncturedOriginU : PuncturedOriginRing W :=
  puncturedOriginMap W (originParameterU W)

def puncturedOriginV : PuncturedOriginRing W :=
  puncturedOriginMap W (originParameterV W)

def puncturedOriginD : PuncturedOriginRing W :=
  puncturedOriginMap W (originParameterD W)

@[simp] theorem puncturedOriginYMap_U :
    puncturedOriginYMap W (affineU W) = puncturedOriginU W := rfl

@[simp] theorem puncturedOriginYMap_V :
    puncturedOriginYMap W (affineV W) = puncturedOriginV W := rfl

@[simp] theorem puncturedOriginYMap_base (a : A) :
    puncturedOriginYMap W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) =
      puncturedOriginBase W a := rfl

theorem puncturedOriginV_mul_D :
    puncturedOriginV W * puncturedOriginD W = puncturedOriginU W ^ 3 := by
  simpa only [map_mul, map_pow] using!
    congrArg (puncturedOriginMap W) (originParameterV_mul_D W)

theorem puncturedOriginD_isUnit : IsUnit (puncturedOriginD W) :=
  (originParameterD_isUnit W).map (puncturedOriginMap W)

/-- The specified localization inverse of the actual parameter. -/
def puncturedOriginInvU : PuncturedOriginRing W :=
  IsLocalization.Away.invSelf (originParameterU W)

theorem puncturedOriginInvU_spec :
    puncturedOriginU W * puncturedOriginInvU W = 1 :=
  IsLocalization.Away.mul_invSelf (originParameterU W)

/-- The full cubic supplies this inverse of the actual Y-chart coordinate V. -/
def puncturedOriginInvV : PuncturedOriginRing W :=
  puncturedOriginD W * puncturedOriginInvU W ^ 3

theorem puncturedOriginInvV_spec :
    puncturedOriginV W * puncturedOriginInvV W = 1 := by
  dsimp only [puncturedOriginInvV]
  calc
    puncturedOriginV W * (puncturedOriginD W * puncturedOriginInvU W ^ 3) =
        (puncturedOriginV W * puncturedOriginD W) * puncturedOriginInvU W ^ 3 := by
      ring
    _ = puncturedOriginU W ^ 3 * puncturedOriginInvU W ^ 3 := by
      rw [puncturedOriginV_mul_D]
    _ = (puncturedOriginU W * puncturedOriginInvU W) ^ 3 := by ring
    _ = 1 := by rw [puncturedOriginInvU_spec, one_pow]

/-- Normalize the actual homogeneous point by its now invertible V coordinate. -/
theorem puncturedOriginAffine_equation :
    (W.map (puncturedOriginBase W)).toAffine.Equation
      (puncturedOriginU W * puncturedOriginInvV W) (puncturedOriginInvV W) := by
  have h := yCoordinateRing_equation_map W (puncturedOriginYMap W)
  change (W.map (puncturedOriginBase W)).toProjective.Equation
    ![puncturedOriginU W, 1, puncturedOriginV W] at h
  have hs : (W.map (puncturedOriginBase W)).toProjective.Equation
      (fun i => ![puncturedOriginU W, 1, puncturedOriginV W] i *
        puncturedOriginInvV W) := by
    rw [WeierstrassCurve.Projective.equation_iff] at h ⊢
    linear_combination puncturedOriginInvV W ^ 3 * h
  have hscale :
      (fun i => ![puncturedOriginU W, 1, puncturedOriginV W] i *
        puncturedOriginInvV W) =
        ![puncturedOriginU W * puncturedOriginInvV W, puncturedOriginInvV W, 1] := by
    ext i
    fin_cases i
    · rfl
    · exact one_mul _
    · exact puncturedOriginInvV_spec W
  rw [hscale] at hs
  exact (WeierstrassCurve.Projective.equation_some _ _).mp hs

private theorem puncturedOriginAffine_relation :
    W.toAffine.polynomial.eval₂
      (Polynomial.eval₂RingHom (puncturedOriginBase W)
        (puncturedOriginU W * puncturedOriginInvV W))
      (puncturedOriginInvV W) = 0 := by
  rw [Polynomial.eval₂_eval₂RingHom_apply, ← WeierstrassCurve.Affine.map_polynomial]
  exact puncturedOriginAffine_equation W

/-- The map from the original affine-coordinate ring, descended through its
original defining equation on the actual punctured origin neighbourhood. -/
def puncturedOriginAffine : AffineCoordinateRing W →+* PuncturedOriginRing W :=
  AdjoinRoot.lift
    (Polynomial.eval₂RingHom (puncturedOriginBase W)
      (puncturedOriginU W * puncturedOriginInvV W))
    (puncturedOriginInvV W) (puncturedOriginAffine_relation W)

@[simp] theorem puncturedOriginAffine_X :
    puncturedOriginAffine W (affineX W) =
      puncturedOriginU W * puncturedOriginInvV W := by
  change AdjoinRoot.lift _ _ (puncturedOriginAffine_relation W)
    (AdjoinRoot.of W.toAffine.polynomial Polynomial.X) = _
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_X _ _

@[simp] theorem puncturedOriginAffine_Y :
    puncturedOriginAffine W (affineY W) = puncturedOriginInvV W := by
  change AdjoinRoot.lift _ _ (puncturedOriginAffine_relation W)
    (AdjoinRoot.root W.toAffine.polynomial) = _
  exact AdjoinRoot.lift_root _

@[simp] theorem puncturedOriginAffine_base (a : A) :
    puncturedOriginAffine W (algebraMap A (AffineCoordinateRing W) a) =
      puncturedOriginBase W a := by
  change AdjoinRoot.lift _ _ (puncturedOriginAffine_relation W)
    (AdjoinRoot.of W.toAffine.polynomial (Polynomial.C a)) = _
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_C _ _

theorem puncturedOriginAffine_comp_algebraMap :
    (puncturedOriginAffine W).comp (algebraMap A (AffineCoordinateRing W)) =
      puncturedOriginBase W := RingHom.ext (puncturedOriginAffine_base W)

/-- The original x coordinate equals d/U^2, using the actual localization inverse. -/
theorem puncturedOriginAffine_X_eq :
    puncturedOriginAffine W (affineX W) =
      puncturedOriginD W * puncturedOriginInvU W ^ 2 := by
  rw [puncturedOriginAffine_X, puncturedOriginInvV]
  calc
    puncturedOriginU W * (puncturedOriginD W * puncturedOriginInvU W ^ 3) =
        (puncturedOriginD W * puncturedOriginInvU W ^ 2) *
          (puncturedOriginU W * puncturedOriginInvU W) := by ring
    _ = _ := by rw [puncturedOriginInvU_spec, mul_one]

/-- The original y coordinate equals d/U^3, using the actual localization inverse. -/
theorem puncturedOriginAffine_Y_eq :
    puncturedOriginAffine W (affineY W) =
      puncturedOriginD W * puncturedOriginInvU W ^ 3 :=
  puncturedOriginAffine_Y W

theorem puncturedOriginAffine_X_mul_U_sq :
    puncturedOriginAffine W (affineX W) * puncturedOriginU W ^ 2 =
      puncturedOriginD W := by
  rw [puncturedOriginAffine_X_eq]
  calc
    (puncturedOriginD W * puncturedOriginInvU W ^ 2) * puncturedOriginU W ^ 2 =
        puncturedOriginD W * (puncturedOriginU W * puncturedOriginInvU W) ^ 2 := by ring
    _ = _ := by rw [puncturedOriginInvU_spec, one_pow, mul_one]

theorem puncturedOriginAffine_Y_mul_U_cube :
    puncturedOriginAffine W (affineY W) * puncturedOriginU W ^ 3 =
      puncturedOriginD W := by
  rw [puncturedOriginAffine_Y_eq]
  calc
    (puncturedOriginD W * puncturedOriginInvU W ^ 3) * puncturedOriginU W ^ 3 =
        puncturedOriginD W * (puncturedOriginU W * puncturedOriginInvU W) ^ 3 := by ring
    _ = _ := by rw [puncturedOriginInvU_spec, one_pow, mul_one]

end VasiuICM.WeierstrassCubic
