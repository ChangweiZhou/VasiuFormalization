import RequestProject.Vasiu.WeierstrassCubicChartAlgebra
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.RingHom.Locally
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.Tactic.FinCases

/-! # Smoothness of the genuine affine Weierstrass chart

The two partial derivatives generate the unit ideal when the discriminant is
invertible. Localizing the actual one-relation presentation at either partial
gives a submersive presentation. All coefficient maps are the original maps
from the coefficient ring, and the quotient is the existing nested polynomial
quotient used in the projective cubic's Z-chart.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open scoped Polynomial.Bivariate

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

@[simp] theorem affineQuotientMap_C_C (a : A) :
    affineQuotientMap W (Polynomial.C (Polynomial.C a)) =
      algebraMap A (AffineCoordinateRing W) a := by
  simpa only [Polynomial.algebraMap_apply, Algebra.algebraMap_self] using!
    (Ideal.Quotient.mkₐ A (affineIdeal W)).commutes a

/-- The two actual partial derivatives in the existing affine quotient. -/
def affinePartial (i : Fin 2) : AffineCoordinateRing W :=
  affineQuotientMap W
    (if i = 0 then W.toAffine.polynomialX else W.toAffine.polynomialY)

private theorem affine_equation :
    (W.map (algebraMap A (AffineCoordinateRing W))).toAffine.Equation
      (affineX W) (affineY W) := by
  rw [WeierstrassCurve.Affine.equation_iff']
  have h : affineQuotientMap W W.toAffine.polynomial = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
  simpa [WeierstrassCurve.Affine.polynomial, affineX, affineY,
    WeierstrassCurve.map, map_add, map_sub, map_mul, map_pow, add_mul, add_assoc] using h

private theorem affine_partial_zero :
    (W.map (algebraMap A (AffineCoordinateRing W))).toAffine.polynomialX.evalEval
      (affineX W) (affineY W) = affinePartial W 0 := by
  rw [WeierstrassCurve.Affine.evalEval_polynomialX]
  simp [affinePartial,
    WeierstrassCurve.Affine.polynomialX, affineX, affineY, WeierstrassCurve.map,
    map_add, map_sub, map_mul, map_pow, map_ofNat]

private theorem affine_partial_one :
    (W.map (algebraMap A (AffineCoordinateRing W))).toAffine.polynomialY.evalEval
      (affineX W) (affineY W) = affinePartial W 1 := by
  rw [WeierstrassCurve.Affine.evalEval_polynomialY]
  simp [affinePartial,
    WeierstrassCurve.Affine.polynomialY, affineX, affineY, WeierstrassCurve.map,
    map_add, map_mul, map_ofNat, add_assoc]

/-- Unit discriminant excludes a proper quotient where both actual partials vanish. -/
theorem affinePartials_span_eq_top [W.IsElliptic] :
    Ideal.span ({affinePartial W 0, affinePartial W 1} : Set (AffineCoordinateRing W)) =
      ⊤ := by
  by_contra h
  let J : Ideal (AffineCoordinateRing W) :=
    Ideal.span {affinePartial W 0, affinePartial W 1}
  let Q := AffineCoordinateRing W ⧸ J
  let q : AffineCoordinateRing W →+* Q := Ideal.Quotient.mk J
  letI : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr h
  let V := (W.map (algebraMap A (AffineCoordinateRing W))).map q
  have heq : V.toAffine.Equation (q (affineX W)) (q (affineY W)) :=
    (affine_equation W).map q
  have hn := (V.toAffine.equation_iff_nonsingular).mp heq
  have hx : q (affinePartial W 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hy : q (affinePartial W 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hx' : V.toAffine.polynomialX.evalEval (q (affineX W)) (q (affineY W)) = 0 := by
    rw [WeierstrassCurve.Affine.map_polynomialX,
      Polynomial.map_mapRingHom_evalEval, affine_partial_zero, hx]
  have hy' : V.toAffine.polynomialY.evalEval (q (affineX W)) (q (affineY W)) = 0 := by
    rw [WeierstrassCurve.Affine.map_polynomialY,
      Polynomial.map_mapRingHom_evalEval, affine_partial_one, hy]
  exact hn.2.elim (fun hx => hx hx') (fun hy => hy hy')

private def affineMvPolynomial : MvPolynomial (Fin 2) A :=
  Polynomial.Bivariate.equivMvPolynomial A W.toAffine.polynomial

private def affineMvIdeal : Ideal (MvPolynomial (Fin 2) A) :=
  Ideal.span (Set.range (fun _ : Unit => affineMvPolynomial W))

/-- The presentation changes polynomial notation, without changing the quotient. -/
private def affineMvQuotientEquiv :
    (MvPolynomial (Fin 2) A ⧸ affineMvIdeal W) ≃ₐ[A] AffineCoordinateRing W :=
  Ideal.quotientEquivAlg (affineMvIdeal W) (affineIdeal W)
    (Polynomial.Bivariate.equivMvPolynomial A).symm (by
      simp [affineMvIdeal, affineIdeal, Ideal.map_span, affineMvPolynomial])

private def affineNaivePresentation (i : Fin 2) :
    Algebra.PreSubmersivePresentation A
      (MvPolynomial (Fin 2) A ⧸ affineMvIdeal W) (Fin 2) Unit :=
  .naive (v := fun _ : Unit => affineMvPolynomial W) (fun _ => i)
    (fun _ _ _ => Subsingleton.elim _ _)

private def affinePrePresentation (i : Fin 2) :
    Algebra.PreSubmersivePresentation A (AffineCoordinateRing W) (Fin 2) Unit :=
  (affineNaivePresentation W i).ofAlgEquiv (affineMvQuotientEquiv W)

private theorem affineMvPolynomial_pderiv (i : Fin 2) :
    MvPolynomial.pderiv i (affineMvPolynomial W) =
      Polynomial.Bivariate.equivMvPolynomial A
        (if i = 0 then W.toAffine.polynomialX else W.toAffine.polynomialY) := by
  fin_cases i <;>
    simp [affineMvPolynomial, WeierstrassCurve.Affine.polynomial,
      WeierstrassCurve.Affine.polynomialX, WeierstrassCurve.Affine.polynomialY,
      map_add, map_sub, map_mul, map_pow, map_ofNat] <;> ring

private theorem affinePrePresentation_jacobian (i : Fin 2) :
    (affinePrePresentation W i).jacobian = affinePartial W i := by
  rw [affinePrePresentation, Algebra.PreSubmersivePresentation.jacobian_ofAlgEquiv,
    Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
    Matrix.det_unique, Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  change affineMvQuotientEquiv W
    (Ideal.Quotient.mk (affineMvIdeal W)
      (MvPolynomial.pderiv i (affineMvPolynomial W))) = _
  rw [affineMvPolynomial_pderiv]
  simp [affineMvQuotientEquiv, affinePartial, affineQuotientMap]

/-- On either partial-derivative open, the actual affine algebra is standard smooth. -/
theorem affinePartial_smooth (i : Fin 2) :
    Algebra.Smooth A (Localization.Away (affinePartial W i)) := by
  let P := affinePrePresentation W i
  let d := affinePartial W i
  have hd : P.jacobian = d := affinePrePresentation_jacobian W i
  have hu : IsUnit (algebraMap (AffineCoordinateRing W) (Localization.Away d) d) :=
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

/-- An elliptic Weierstrass equation has a smooth genuine affine coordinate algebra. -/
theorem affineCoordinateRing_smooth [W.IsElliptic] :
    Algebra.Smooth A (AffineCoordinateRing W) := by
  rw [← RingHom.smooth_algebraMap]
  apply RingHom.Smooth.ofLocalizationSpanTarget
    (algebraMap A (AffineCoordinateRing W))
    ({affinePartial W 0, affinePartial W 1} : Set (AffineCoordinateRing W))
    (affinePartials_span_eq_top W)
  rintro ⟨r, hr⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · change RingHom.Smooth (algebraMap A (Localization.Away (affinePartial W 0)))
    exact RingHom.smooth_algebraMap.mpr (affinePartial_smooth W 0)
  · change RingHom.Smooth (algebraMap A (Localization.Away (affinePartial W 1)))
    exact RingHom.smooth_algebraMap.mpr (affinePartial_smooth W 1)

/-- Each derivative localization has two original variables and one original relation,
so the actual chart is standard smooth of relative dimension one there. -/
theorem affinePartial_standardSmoothOfRelativeDimension (i : Fin 2) :
    Algebra.IsStandardSmoothOfRelativeDimension 1 A (Localization.Away (affinePartial W i)) := by
  let P := affinePrePresentation W i
  let d := affinePartial W i
  have hd : P.jacobian = d := affinePrePresentation_jacobian W i
  have hu : IsUnit (algebraMap (AffineCoordinateRing W) (Localization.Away d) d) :=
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
theorem affineCoordinateRing_locally_standardSmoothOfRelativeDimension [W.IsElliptic] :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap A (AffineCoordinateRing W)) := by
  refine ⟨{affinePartial W 0, affinePartial W 1}, affinePartials_span_eq_top W, ?_⟩
  intro r hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · change RingHom.IsStandardSmoothOfRelativeDimension 1
      (algebraMap A (Localization.Away (affinePartial W 0)))
    exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr
      (affinePartial_standardSmoothOfRelativeDimension W 0)
  · change RingHom.IsStandardSmoothOfRelativeDimension 1
      (algebraMap A (Localization.Away (affinePartial W 1)))
    exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr
      (affinePartial_standardSmoothOfRelativeDimension W 1)

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.affinePartials_span_eq_top
#print axioms VasiuICM.WeierstrassCubic.affineCoordinateRing_smooth
