import RequestProject.Vasiu.StandardModularUniversalYChart
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.RingHom.Locally
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases

/-! # Smoothness of the actual Y-chart

The two partial derivatives of the dehomogenized cubic generate the unit ideal.
The proof passes to a maximal quotient field and uses the actual homogeneous
equation, Euler's identity, and the nonsingularity of the affine Weierstrass
equation. Each derivative open has the concrete one-relation submersive
presentation of this same quotient algebra.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubicYChart

open scoped Polynomial.Bivariate
open WeierstrassCubic

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring



@[simp] theorem yQuotientMap_C_C (a : A) :
    yQuotientMap W (Polynomial.C (Polynomial.C a)) =
      (algebraMap A (YAffineRing W) : A →+* YAffineRing W) a := by
  simpa only [Polynomial.algebraMap_apply, Algebra.algebraMap_self] using!
    (Ideal.Quotient.mkₐ A (yIdeal W)).commutes a

/-- The actual u and v derivatives, obtained from the homogeneous X and Z derivatives. -/
def yPartialPolynomial (i : Fin 2) : AffinePolynomialRing (A := A) :=
  yDehomogenize (if i = 0 then W.toProjective.polynomialX else W.toProjective.polynomialZ)

def yPartial (i : Fin 2) : YAffineRing W :=
  yQuotientMap W (yPartialPolynomial W i)

private theorem yQuotient_dehom_eval (p : PolynomialRing (A := A)) :
    yQuotientMap W (yDehomogenize p) =
      MvPolynomial.eval ![affineU W, 1, affineV W]
        (MvPolynomial.map ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)) p) := by
  rw [MvPolynomial.eval_map]
  have hc : (yQuotientMap W).comp (Polynomial.C.comp Polynomial.C) =
      (algebraMap A (YAffineRing W) : A →+* YAffineRing W) := by
    apply RingHom.ext
    intro a
    exact yQuotientMap_C_C W a
  have hx : (fun i : Fin 3 => yQuotientMap W
      (![Polynomial.C Polynomial.X, 1, Polynomial.X] i)) =
      ![affineU W, 1, affineV W] := by
    funext i
    fin_cases i
    · rfl
    · exact (yQuotientMap W).map_one
    · rfl
  change ((yQuotientMap W).comp
    (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      ![Polynomial.C Polynomial.X, 1, Polynomial.X])) p = _
  rw [MvPolynomial.comp_eval₂Hom, hc, hx]
  rfl

private theorem y_equation :
    (W.map ((algebraMap A (YAffineRing W) : A →+* YAffineRing W))).toProjective.Equation
      ![affineU W, 1, affineV W] := by
  rw [WeierstrassCurve.Projective.Equation,
    WeierstrassCurve.Projective.map_polynomial, ← yQuotient_dehom_eval]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))

private theorem y_partial_zero :
    MvPolynomial.eval ![affineU W, 1, affineV W]
      (W.map ((algebraMap A (YAffineRing W) : A →+* YAffineRing W))).toProjective.polynomialX = yPartial W 0 := by
  rw [WeierstrassCurve.Projective.map_polynomialX, ← yQuotient_dehom_eval]
  rfl

private theorem y_partial_one :
    MvPolynomial.eval ![affineU W, 1, affineV W]
      (W.map ((algebraMap A (YAffineRing W) : A →+* YAffineRing W))).toProjective.polynomialZ = yPartial W 1 := by
  rw [WeierstrassCurve.Projective.map_polynomialZ, ← yQuotient_dehom_eval]
  rfl

theorem universal_yPartial_zero (R : Type) [CommRing R] :
    yPartial (StandardModularIntegralLevelThree.universalCurve R) 0 =
      (algebraMap (StandardModularIntegralLevelThree.CoordinateRing R) (YAffineRing (StandardModularIntegralLevelThree.universalCurve R)) : StandardModularIntegralLevelThree.CoordinateRing R →+* YAffineRing (StandardModularIntegralLevelThree.universalCurve R)) (StandardModularIntegralLevelThree.a1Coord R) *
        affineV (StandardModularIntegralLevelThree.universalCurve R) -
      3 * affineU (StandardModularIntegralLevelThree.universalCurve R) ^ 2 := by
  rw [← y_partial_zero, WeierstrassCurve.Projective.eval_polynomialX]
  simp [StandardModularIntegralLevelThree.universalCurve, WeierstrassCurve.map, RingHom.map_zero, RingHom.map_one]
  ring

theorem universal_yPartial_one (R : Type) [CommRing R] :
    yPartial (StandardModularIntegralLevelThree.universalCurve R) 1 =
      1 + (algebraMap (StandardModularIntegralLevelThree.CoordinateRing R) (YAffineRing (StandardModularIntegralLevelThree.universalCurve R)) : StandardModularIntegralLevelThree.CoordinateRing R →+* YAffineRing (StandardModularIntegralLevelThree.universalCurve R)) (StandardModularIntegralLevelThree.a1Coord R) *
        affineU (StandardModularIntegralLevelThree.universalCurve R) +
      2 * (algebraMap (StandardModularIntegralLevelThree.CoordinateRing R) (YAffineRing (StandardModularIntegralLevelThree.universalCurve R)) : StandardModularIntegralLevelThree.CoordinateRing R →+* YAffineRing (StandardModularIntegralLevelThree.universalCurve R)) (StandardModularIntegralLevelThree.a3Coord R) *
        affineV (StandardModularIntegralLevelThree.universalCurve R) := by
  rw [← y_partial_one, WeierstrassCurve.Projective.eval_polynomialZ]
  simp [StandardModularIntegralLevelThree.universalCurve, WeierstrassCurve.map, RingHom.map_zero, RingHom.map_one]
  ring

/-- No maximal quotient of the actual Y-chart can kill both partial derivatives. -/
theorem yPartials_span_eq_top [W.IsElliptic] :
    Ideal.span ({yPartial W 0, yPartial W 1} : Set (YAffineRing W)) = ⊤ := by
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal
    (Ideal.span ({yPartial W 0, yPartial W 1} : Set (YAffineRing W))) h
  letI : M.IsMaximal := hM
  let Q := YAffineRing W ⧸ M
  letI : Field Q := Ideal.Quotient.field M
  let q : YAffineRing W →+* Q := Ideal.Quotient.mk M
  let V := (W.map ((algebraMap A (YAffineRing W) : A →+* YAffineRing W))).map q
  let P : Fin 3 → Q := q ∘ ![affineU W, 1, affineV W]
  have hPy : P 1 = 1 := by simp [P]
  have heq : V.toProjective.Equation P := (y_equation W).map q
  have hx : q (yPartial W 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
  have hz : q (yPartial W 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
  have hx' : MvPolynomial.eval P V.toProjective.polynomialX = 0 := by
    rw [WeierstrassCurve.Projective.map_polynomialX, MvPolynomial.eval_map,
      ← MvPolynomial.eval₂_comp, y_partial_zero, hx]
  have hz' : MvPolynomial.eval P V.toProjective.polynomialZ = 0 := by
    rw [WeierstrassCurve.Projective.map_polynomialZ, MvPolynomial.eval_map,
      ← MvPolynomial.eval₂_comp, y_partial_one, hz]
  have hy' : MvPolynomial.eval P V.toProjective.polynomialY = 0 := by
    have hEuler := V.toProjective.polynomial_relation P
    have heq' : MvPolynomial.eval P V.toProjective.polynomial = 0 := heq
    simpa only [heq', hx', hz', mul_zero, zero_add, add_zero, hPy, one_mul] using!
      hEuler.symm
  by_cases hPz : P 2 = 0
  · have hPx : P 0 = 0 := V.toProjective.X_eq_zero_of_Z_eq_zero heq hPz
    have hOne : MvPolynomial.eval P V.toProjective.polynomialZ = 1 := by
      rw [WeierstrassCurve.Projective.eval_polynomialZ, hPx, hPy, hPz]
      ring
    exact one_ne_zero (hOne.symm.trans hz')
  · have hn := V.toAffine.equation_iff_nonsingular.mp
      ((V.toProjective.equation_of_Z_ne_zero hPz).mp heq)
    have hxAffine := V.toProjective.eval_polynomialX_of_Z_ne_zero hPz
    have hyAffine := V.toProjective.eval_polynomialY_of_Z_ne_zero hPz
    rw [hx', zero_div] at hxAffine
    rw [hy', zero_div] at hyAffine
    exact hn.2.elim (fun h => h hxAffine.symm) (fun h => h hyAffine.symm)

private def yMvPolynomial : MvPolynomial (Fin 2) A :=
  Polynomial.Bivariate.equivMvPolynomial A (yPolynomial W)

private def yMvIdeal : Ideal (MvPolynomial (Fin 2) A) :=
  Ideal.span (Set.range (fun _ : Unit => yMvPolynomial W))

private def yMvQuotientEquiv :
    (MvPolynomial (Fin 2) A ⧸ yMvIdeal W) ≃ₐ[A] YAffineRing W :=
  Ideal.quotientEquivAlg (yMvIdeal W) (yIdeal W)
    (Polynomial.Bivariate.equivMvPolynomial A).symm (by
      simp [yMvIdeal, yIdeal, Ideal.map_span, yMvPolynomial])

private def yNaivePresentation (i : Fin 2) :
    Algebra.PreSubmersivePresentation A
      (MvPolynomial (Fin 2) A ⧸ yMvIdeal W) (Fin 2) Unit :=
  .naive (v := fun _ : Unit => yMvPolynomial W) (fun _ => i)
    (fun _ _ _ => Subsingleton.elim _ _)

private def yPrePresentation (i : Fin 2) :
    Algebra.PreSubmersivePresentation A (YAffineRing W) (Fin 2) Unit :=
  (yNaivePresentation W i).ofAlgEquiv (yMvQuotientEquiv W)

private theorem yMvPolynomial_pderiv (i : Fin 2) :
    MvPolynomial.pderiv i (yMvPolynomial W) =
      Polynomial.Bivariate.equivMvPolynomial A (yPartialPolynomial W i) := by
  fin_cases i <;>
    simp [yMvPolynomial, yPolynomial, yPartialPolynomial, yDehomogenize,
      WeierstrassCurve.Projective.polynomial,
      WeierstrassCurve.Projective.polynomialX_eq,
      WeierstrassCurve.Projective.polynomialZ_eq,
      map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_C] <;> ring

private theorem yPrePresentation_jacobian (i : Fin 2) :
    (yPrePresentation W i).jacobian = yPartial W i := by
  rw [yPrePresentation, Algebra.PreSubmersivePresentation.jacobian_ofAlgEquiv,
    Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
    Matrix.det_unique, Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change yMvQuotientEquiv W
    (Ideal.Quotient.mk (yMvIdeal W)
      (MvPolynomial.pderiv i (yMvPolynomial W))) = _
  rw [yMvPolynomial_pderiv]
  simp [yMvQuotientEquiv, yPartial, yQuotientMap]

/-- Either actual derivative open is standard smooth over the original coefficient ring. -/
theorem yPartial_smooth (i : Fin 2) :
    Algebra.Smooth A (Localization.Away (yPartial W i)) := by
  let P := yPrePresentation W i
  let d := yPartial W i
  have hd : P.jacobian = d := yPrePresentation_jacobian W i
  have hu : IsUnit (algebraMap (YAffineRing W) (Localization.Away d) d) :=
    IsLocalization.Away.algebraMap_isUnit _
  let Q : Algebra.SubmersivePresentation A (Localization.Away d) _ _ :=
    { toPreSubmersivePresentation :=
        .comp (.localizationAway (Localization.Away d) d) P
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
          Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def, hd]
        exact hu.mul hu }
  letI : Algebra.IsStandardSmooth A (Localization.Away d) := Q.isStandardSmooth
  change Algebra.Smooth A (Localization.Away d)
  exact Algebra.instSmoothOfIsStandardSmooth

/-- The genuine Y-chart of an elliptic Weierstrass cubic is smooth. -/
theorem yAffineRing_smooth [W.IsElliptic] : Algebra.Smooth A (YAffineRing W) := by
  rw [← RingHom.smooth_algebraMap]
  apply RingHom.Smooth.ofLocalizationSpanTarget
    ((algebraMap A (YAffineRing W) : A →+* YAffineRing W))
    ({yPartial W 0, yPartial W 1} : Set (YAffineRing W))
    (yPartials_span_eq_top W)
  rintro ⟨r, hr⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · change RingHom.Smooth (algebraMap A (Localization.Away (yPartial W 0)))
    exact RingHom.smooth_algebraMap.mpr (yPartial_smooth W 0)
  · change RingHom.Smooth (algebraMap A (Localization.Away (yPartial W 1)))
    exact RingHom.smooth_algebraMap.mpr (yPartial_smooth W 1)

/-- In particular this proves smoothness for the actual integral universal curve. -/
theorem universal_yAffineRing_smooth (R : Type) [CommRing R] :
    Algebra.Smooth (StandardModularIntegralLevelThree.CoordinateRing R)
      (YAffineRing (StandardModularIntegralLevelThree.universalCurve R)) := by
  letI := StandardModularIntegralLevelThree.universalCurve_isElliptic R
  exact yAffineRing_smooth _

/-- Each derivative localization has two original variables and one original relation,
so the actual chart is standard smooth of relative dimension one there. -/
theorem yPartial_standardSmoothOfRelativeDimension (i : Fin 2) :
    Algebra.IsStandardSmoothOfRelativeDimension 1 A (Localization.Away (yPartial W i)) := by
  let P := yPrePresentation W i
  let d := yPartial W i
  have hd : P.jacobian = d := yPrePresentation_jacobian W i
  have hu : IsUnit (algebraMap (YAffineRing W) (Localization.Away d) d) :=
    IsLocalization.Away.algebraMap_isUnit _
  let Q : Algebra.SubmersivePresentation A (Localization.Away d) _ _ :=
    { toPreSubmersivePresentation :=
        .comp (.localizationAway (Localization.Away d) d) P
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
          Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def, hd]
        exact hu.mul hu }
  exact Q.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])

/-- The derivative opens certify relative dimension one for the genuine chart. -/
theorem yAffineRing_locally_standardSmoothOfRelativeDimension [W.IsElliptic] :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      ((algebraMap A (YAffineRing W) : A →+* YAffineRing W)) := by
  refine ⟨{yPartial W 0, yPartial W 1}, yPartials_span_eq_top W, ?_⟩
  intro r hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · change RingHom.IsStandardSmoothOfRelativeDimension 1
      (algebraMap A (Localization.Away (yPartial W 0)))
    exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr
      (yPartial_standardSmoothOfRelativeDimension W 0)
  · change RingHom.IsStandardSmoothOfRelativeDimension 1
      (algebraMap A (Localization.Away (yPartial W 1)))
    exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr
      (yPartial_standardSmoothOfRelativeDimension W 1)

end VasiuICM.WeierstrassCubicYChart

#print axioms VasiuICM.WeierstrassCubicYChart.yPartials_span_eq_top
#print axioms VasiuICM.WeierstrassCubicYChart.universal_yAffineRing_smooth
