import RequestProject.Vasiu.StandardModularUniversalYChartInverse

/-! # The zero section of the actual projective cubic

Evaluation at `(u, v) = (0, 0)` kills the full Y-chart equation over any
commutative coefficient ring. Its affine spectrum map, the checked Y-chart
isomorphism, and the actual open inclusion define the point `[0 : 1 : 0]`
as a section of the original projective structure morphism.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubicYChart

open WeierstrassCubic

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


/-- Evaluation of both Y-chart variables at zero. -/
def yEvalZero : AffinePolynomialRing (A := A) →+* A :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (RingHom.id A) 0) 0

/-- The full cubic equation vanishes at the origin of its Y-chart. -/
@[simp] theorem yEvalZero_yPolynomial : yEvalZero (yPolynomial W) = 0 := by
  simp [yEvalZero, yPolynomial, yDehomogenize, WeierstrassCurve.Projective.polynomial]
  rw [← Polynomial.C_pow, Polynomial.coeff_C_zero]
  simp

private theorem yIdeal_le_yEvalZero_ker :
    yIdeal W ≤ RingHom.ker (yEvalZero (A := A)) := by
  rw [yIdeal, Ideal.span_le]
  intro p hp
  rcases Set.mem_singleton_iff.mp hp with rfl
  exact yEvalZero_yPolynomial W

/-- The augmentation at the actual point `[0 : 1 : 0]`, in the Y-chart. -/
def yAugmentation : YAffineRing W →+* A :=
  Ideal.Quotient.lift (yIdeal W) yEvalZero
    (fun _ hp => yIdeal_le_yEvalZero_ker W hp)

@[simp] theorem yAugmentation_quotientMap (p : AffinePolynomialRing (A := A)) :
    yAugmentation W (yQuotientMap W p) = yEvalZero p := rfl

@[simp] theorem yAugmentation_affineU : yAugmentation W (affineU W) = 0 := by
  simp [affineU, yEvalZero]

@[simp] theorem yAugmentation_affineV : yAugmentation W (affineV W) = 0 := by
  simp [affineV, yEvalZero]

/-- Evaluation retains the original coefficient ring without any base change. -/
@[simp] theorem yAugmentation_base (a : A) :
    yAugmentation W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) = a := by
  change yEvalZero (Polynomial.C (Polynomial.C a)) = a
  simp [yEvalZero]

theorem yAugmentation_comp_algebraMap :
    (yAugmentation W).comp ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)) = RingHom.id A := by
  apply RingHom.ext
  exact yAugmentation_base W

end VasiuICM.WeierstrassCubicYChart

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The actual zero section, through the checked Y-chart and its open inclusion. -/
def zeroSection : Spec (CommRingCat.of A) ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom (yAugmentation W)) ≫
    (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι

/-- The constructed point is a section of the original structure morphism. -/
@[reassoc] theorem zeroSection_over :
    zeroSection W ≫ structureMorphism W = 𝟙 (Spec (CommRingCat.of A)) := by
  simp only [zeroSection, Category.assoc, yChartIso_over]
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)) ≫
      CommRingCat.ofHom (yAugmentation W) = 𝟙 (CommRingCat.of A) := by
    apply CommRingCat.hom_ext
    exact yAugmentation_comp_algebraMap W
  rw [h, Spec.map_id]

end VasiuICM.WeierstrassCubic

namespace VasiuICM.StandardModularUniversalProjectiveCurve

open AlgebraicGeometry CategoryTheory StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

/-- The zero section of the actual integral universal projective cubic. -/
def zeroSection : Spec (CommRingCat.of (CoordinateRing R)) ⟶ projectiveCurve R :=
  WeierstrassCubic.zeroSection (universalCurve R)

@[reassoc] theorem zeroSection_over :
    zeroSection R ≫ projectiveCurveToBase R =
      𝟙 (Spec (CommRingCat.of (CoordinateRing R))) :=
  WeierstrassCubic.zeroSection_over (universalCurve R)

end VasiuICM.StandardModularUniversalProjectiveCurve

#print axioms VasiuICM.WeierstrassCubicYChart.yAugmentation_base
#print axioms VasiuICM.WeierstrassCubic.zeroSection_over
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.zeroSection_over
