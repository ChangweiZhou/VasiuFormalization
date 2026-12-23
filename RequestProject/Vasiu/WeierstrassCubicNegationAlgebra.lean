import RequestProject.Vasiu.WeierstrassCubicHomogeneousNegationAlgebra
import RequestProject.Vasiu.WeierstrassCubicNormalizedChartData
import RequestProject.Vasiu.WeierstrassCubicInputCover

/-! # Literal negation on the two invariant affine domains

The second domain is D(-1-a₁u-a₃v) in the actual Y chart. Together with the
Z chart it covers the cubic, over any commutative ring. All maps descend
through the original quotient equations.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring
open AlgebraicGeometry CategoryTheory WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

section Constructors
variable {R : Type u} [CommRing R] (b : A →+* R) (x y : R)
variable (h : (W.map b).toAffine.Equation x y)


include h in
private theorem negationAffine_relation :
    W.toAffine.polynomial.eval₂ (Polynomial.eval₂RingHom b x) y = 0 := by
  rw [Polynomial.eval₂_eval₂RingHom_apply, ← WeierstrassCurve.Affine.map_polynomial]
  exact h

def negationAffineLift : AffineCoordinateRing W →+* R :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom b x) y (negationAffine_relation W b x y h)

@[simp] theorem negationAffineLift_X : negationAffineLift W b x y h (affineX W) = x := by
  change AdjoinRoot.lift _ _ _ (AdjoinRoot.of W.toAffine.polynomial Polynomial.X) = x
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_X _ _
@[simp] theorem negationAffineLift_Y : negationAffineLift W b x y h (affineY W) = y := by
  exact AdjoinRoot.lift_root _
@[simp] theorem negationAffineLift_base (a : A) :
    negationAffineLift W b x y h (algebraMap A (AffineCoordinateRing W) a) = b a := by
  change AdjoinRoot.lift _ _ _ (AdjoinRoot.of W.toAffine.polynomial (Polynomial.C a)) = _
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_C _ _

variable (hy : (W.map b).toProjective.Equation ![x, 1, y])
include hy in
private theorem negationY_relation :
    (yPolynomial W).eval₂ (Polynomial.eval₂RingHom b x) y = 0 := by
  rw [WeierstrassCurve.Projective.equation_iff] at hy
  simpa [Polynomial.eval₂_pow, yPolynomial, yDehomogenize,
    WeierstrassCurve.Projective.polynomial, WeierstrassCurve.map,
    WeierstrassCurve.Projective.fin3_def_ext] using hy

def negationYLift : YAffineRing W →+* R :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom b x) y (negationY_relation W b x y hy)
@[simp] theorem negationYLift_U : negationYLift W b x y hy (affineU W) = x := by
  change AdjoinRoot.lift _ _ _ (AdjoinRoot.of (yPolynomial W) Polynomial.X) = x
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_X _ _
@[simp] theorem negationYLift_V : negationYLift W b x y hy (affineV W) = y := by
  exact AdjoinRoot.lift_root _
@[simp] theorem negationYLift_base (a : A) :
    negationYLift W b x y hy ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) = b a := by
  change AdjoinRoot.lift _ _ _ (AdjoinRoot.of (yPolynomial W) (Polynomial.C a)) = _
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_C _ _
end Constructors

/-- Negation in the original affine coordinate quotient. -/
def affineNegationRingHom : AffineCoordinateRing W →+* AffineCoordinateRing W :=
  negationAffineLift W (algebraMap A (AffineCoordinateRing W)) (affineX W)
    (-affineY W - algebraMap A (AffineCoordinateRing W) W.a₁ * affineX W -
      algebraMap A (AffineCoordinateRing W) W.a₃) (by
    apply (WeierstrassCurve.Affine.equation_neg _ _).mpr
    simpa using! affineCoordinateRing_equation_map W (RingHom.id _))

@[simp] theorem affineNegationRingHom_X : affineNegationRingHom W (affineX W) = affineX W :=
  negationAffineLift_X ..
@[simp] theorem affineNegationRingHom_Y : affineNegationRingHom W (affineY W) =
    -affineY W - algebraMap A (AffineCoordinateRing W) W.a₁ * affineX W -
      algebraMap A (AffineCoordinateRing W) W.a₃ := negationAffineLift_Y ..
@[simp] theorem affineNegationRingHom_base (a : A) :
    affineNegationRingHom W (algebraMap A (AffineCoordinateRing W) a) =
      algebraMap A (AffineCoordinateRing W) a := negationAffineLift_base ..

theorem affineNegationRingHom_involutive :
    (affineNegationRingHom W).comp (affineNegationRingHom W) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change affineNegationRingHom W (affineNegationRingHom W
        (algebraMap A (AffineCoordinateRing W) a)) = algebraMap A (AffineCoordinateRing W) a
      simp only [affineNegationRingHom_base]
    · change affineNegationRingHom W (affineNegationRingHom W (affineX W)) = affineX W
      simp only [affineNegationRingHom_X]
  · change affineNegationRingHom W (affineNegationRingHom W (affineY W)) = affineY W
    simp only [affineNegationRingHom_Y, map_sub, map_neg, map_mul,
      affineNegationRingHom_X, affineNegationRingHom_base]
    ring

/-- The Y-coordinate of the negated normalized Y-chart point. -/
def negationYDenominator : YAffineRing W :=
  -1 - (algebraMap A (YAffineRing W) : A →+* YAffineRing W) W.a₁ * affineU W -
    (algebraMap A (YAffineRing W) : A →+* YAffineRing W) W.a₃ * affineV W

theorem negationY_cover_span :
    Ideal.span ({affineV W, negationYDenominator W} : Set (YAffineRing W)) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  let I := Ideal.span ({affineV W, negationYDenominator W} : Set (YAffineRing W))
  have hv : affineV W ∈ I := Ideal.subset_span (by simp)
  have hn : negationYDenominator W ∈ I := Ideal.subset_span (by simp)
  let a := (algebraMap A (YAffineRing W) : A →+* YAffineRing W)
  let u := affineU W
  let v := affineV W
  let e := 1 - a W.a₁ * u + (a W.a₁)^2 * u^2
  let q := 1 + a W.a₁*u + a W.a₃*v - a W.a₂*u^2 - a W.a₄*u*v - a W.a₆*v^2
  have hu : u^3 = v*q := by
    have h := yCoordinateRing_equation_map W (RingHom.id _)
    rw [WeierstrassCurve.Projective.equation_iff] at h
    dsimp only [q, u, v, a]
    simp only [RingHom.comp_id, RingHom.id_comp, RingHom.id_apply,
      WeierstrassCurve.map, WeierstrassCurve.Projective.fin3_def_ext] at h
    linear_combination -h
  have he : 1 = -(negationYDenominator W) * e - v*((a W.a₁)^3*q + a W.a₃*e) := by
    dsimp only [negationYDenominator, e, a, u, v] at *
    linear_combination -((algebraMap A (YAffineRing W) : A →+* YAffineRing W) W.a₁)^3 * hu
  rw [he]
  -- Mathlib v4.31: the two-sided instance for `I` is not found through the quotient path.
  haveI : I.IsTwoSided := ⟨fun b ha => mul_comm b _ ▸ I.mul_mem_left b ha⟩
  exact I.sub_mem (I.mul_mem_right e (I.neg_mem hn))
    (I.mul_mem_right _ hv)

abbrev NegationYRing := Localization.Away (negationYDenominator W)
private instance negationYRing_commRing : CommRing (NegationYRing W) :=
  inferInstanceAs (CommRing (Localization.Away (negationYDenominator W)))
def negationYMap : YAffineRing W →+* NegationYRing W := algebraMap _ _
def negationYBase : A →+* NegationYRing W :=
  (negationYMap W).comp ((algebraMap A (YAffineRing W) : A →+* YAffineRing W))
def negationYU : NegationYRing W := negationYMap W (affineU W)
def negationYV : NegationYRing W := negationYMap W (affineV W)
def negationYN : NegationYRing W := negationYMap W (negationYDenominator W)
def negationYInv : NegationYRing W :=
  IsLocalization.Away.invSelf (S := NegationYRing W) (negationYDenominator W)

theorem negationYInv_spec : negationYN W * negationYInv W = 1 :=
  IsLocalization.Away.mul_invSelf (S := NegationYRing W) (negationYDenominator W)

theorem negationYN_formula : negationYN W =
    -1 - negationYBase W W.a₁ * negationYU W - negationYBase W W.a₃ * negationYV W := by
  simp only [negationYN, negationYDenominator,
    RingHom.map_sub (α := YAffineRing W) (β := NegationYRing W) (negationYMap W), RingHom.map_neg (α := YAffineRing W) (β := NegationYRing W) (negationYMap W),
    RingHom.map_one (α := YAffineRing W) (β := NegationYRing W) (negationYMap W), RingHom.map_mul (α := YAffineRing W) (β := NegationYRing W) (negationYMap W)]
  rfl

theorem negationY_output_equation : (W.map (negationYBase W)).toProjective.Equation
    ![negationYU W * negationYInv W, 1, negationYV W * negationYInv W] := by
  have h := yCoordinateRing_equation_map W (negationYMap W)
  change (W.map (negationYBase W)).toProjective.Equation ![negationYU W, 1, negationYV W] at h
  have hn : (W.map (negationYBase W)).toProjective.Equation
      ![negationYU W, negationYN W, negationYV W] := by
    rw [WeierstrassCurve.Projective.equation_iff] at h ⊢
    rw [negationYN_formula]
    simp only [WeierstrassCurve.map, WeierstrassCurve.Projective.fin3_def_ext] at h ⊢
    linear_combination h
  have hs : (W.map (negationYBase W)).toProjective.Equation
      (fun i => (![negationYU W, negationYN W, negationYV W] : Fin 3 → NegationYRing W) i * negationYInv W) := by
    rw [WeierstrassCurve.Projective.equation_iff] at hn ⊢
    linear_combination negationYInv W ^ 3 * hn
  have hc : (fun i => (![negationYU W, negationYN W, negationYV W] : Fin 3 → NegationYRing W) i * negationYInv W) =
      ![negationYU W * negationYInv W, 1, negationYV W * negationYInv W] := by
    ext i
    fin_cases i <;> first | rfl | exact negationYInv_spec W
  rwa [hc] at hs

def negationYOutput : YAffineRing W →+* NegationYRing W :=
  negationYLift W (negationYBase W) (negationYU W * negationYInv W)
    (negationYV W * negationYInv W) (negationY_output_equation W)
@[simp] theorem negationYOutput_U : negationYOutput W (affineU W) = negationYU W * negationYInv W :=
  negationYLift_U ..
@[simp] theorem negationYOutput_V : negationYOutput W (affineV W) = negationYV W * negationYInv W :=
  negationYLift_V ..
@[simp] theorem negationYOutput_base (a : A) :
    negationYOutput W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) = negationYBase W a :=
  negationYLift_base ..

theorem negationYOutput_N : negationYOutput W (negationYDenominator W) = negationYInv W := by
  simp only [negationYDenominator,
    RingHom.map_sub (α := YAffineRing W) (β := NegationYRing W) (negationYOutput W), RingHom.map_neg (α := YAffineRing W) (β := NegationYRing W) (negationYOutput W),
    RingHom.map_one (α := YAffineRing W) (β := NegationYRing W) (negationYOutput W), RingHom.map_mul (α := YAffineRing W) (β := NegationYRing W) (negationYOutput W),
    negationYOutput_U, negationYOutput_V, negationYOutput_base]
  have hn := negationYInv_spec W
  rw [negationYN_formula] at hn
  linear_combination hn

def negationYEnd : NegationYRing W →+* NegationYRing W :=
  Localization.awayLift (negationYOutput W) (negationYDenominator W) (by
    rw [negationYOutput_N]
    refine ⟨⟨negationYInv W, negationYN W, ?_, negationYInv_spec W⟩, rfl⟩
    rw [mul_comm, negationYInv_spec])

@[simp] theorem negationYEnd_map (r : YAffineRing W) :
    negationYEnd W (negationYMap W r) = negationYOutput W r := by
  unfold negationYEnd negationYMap
  exact IsLocalization.Away.lift_eq _ _ _

@[simp] theorem negationYEnd_inv : negationYEnd W (negationYInv W) = negationYN W := by
  have h := congrArg (negationYEnd W) (negationYInv_spec W)
  simp only [map_mul, map_one, negationYN, negationYEnd_map, negationYOutput_N] at h
  calc
    negationYEnd W (negationYInv W) =
        (negationYN W * negationYInv W) * negationYEnd W (negationYInv W) := by rw [negationYInv_spec, one_mul]
    _ = negationYN W := by rw [mul_assoc, h, mul_one]

theorem negationYEnd_involutive : (negationYEnd W).comp (negationYEnd W) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (negationYDenominator W))
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change negationYEnd W (negationYEnd W (negationYMap W
        ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a))) = negationYBase W a
      simp only [negationYEnd_map, negationYOutput_base]
      change negationYEnd W (negationYMap W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a)) = _
      rw [negationYEnd_map, negationYOutput_base]
    · change negationYEnd W (negationYEnd W (negationYMap W (affineU W))) = negationYU W
      rw [negationYEnd_map, negationYOutput_U, map_mul, negationYEnd_inv]
      change negationYEnd W (negationYMap W (affineU W)) * _ = _
      rw [negationYEnd_map, negationYOutput_U]
      rw [mul_assoc, mul_comm (negationYInv W), negationYInv_spec, mul_one]
  · change negationYEnd W (negationYEnd W (negationYMap W (affineV W))) = negationYV W
    rw [negationYEnd_map, negationYOutput_V, map_mul, negationYEnd_inv]
    change negationYEnd W (negationYMap W (affineV W)) * _ = _
    rw [negationYEnd_map, negationYOutput_V]
    rw [mul_assoc, mul_comm (negationYInv W), negationYInv_spec, mul_one]

end VasiuICM.WeierstrassCubic
