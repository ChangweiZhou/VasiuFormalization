import RequestProject.Vasiu.StandardModularFineLevelThreeComponentCurve

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

/-!
# The affine-line presentation of a cyclotomic component over an arbitrary base field

Informal source references.

* `Vasiu_integral_models_streamlined.tex`, §8.1, proof of Proposition
  `prop:tame-going-up`: every geometric connected component of the relevant
  fibre must be handled, not just one, and the argument is run after extending
  the base field.
* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: the geometric-connectedness clause is
  asked of the selected component of the cover, over the comparison base.

`RequestProject/Vasiu/StandardModularFineLevelThreeComponentCurve.lean` presents
the *first* factor `R ⧸ firstIdeal` of the complex fine level-three base as the
localization `Localization.Away denom` of `ℂ[X]`.  That development uses the
base field `ℂ` and the chosen primitive cube root `root` only through the
relation `root² + root + 1 = 0`.  This module repeats it for an arbitrary
characteristic-zero base field `K` and an arbitrary `w : K` with
`w² + w + 1 = 0`.  Consequently it applies

* to either component of the complex base — the second one, attached to
  `secondRoot = -root - 1`, is the "scalar twist" of the first; and
* to the arithmetically relevant bases, e.g. `K = ℚ(ζ₃)`, over which the fine
  level-three base already splits.

Main results.

* `VasiuICM.LevelThreeComponentCurveGeneric.componentEquiv` — the `K`-algebra
  isomorphism `Base K ⧸ ⟨universalRoot - w⟩ ≃ Localization.Away (denom w)`;
* `VasiuICM.LevelThreeComponentCurveGeneric.component_isDomain`;
* `VasiuICM.LevelThreeComponentCurveGeneric.secondFactorEquiv`,
  `secondFactor_isDomain'` — the presentation of the *second* complex component.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

namespace VasiuICM.LevelThreeComponentCurveGeneric

open StandardModularFineLevelThreeScheme StandardModularLevelThreeComponentSplit
open Polynomial
open scoped TensorProduct

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


section Generic

variable {K : Type} [Field K] [CharZero K] [Algebra ℚ K]

/-- The scalar extension of the fine level-three coordinate ring to a base field
`K` containing a primitive cube root of unity. -/
abbrev Base (K : Type) [Field K] [Algebra ℚ K] := K ⊗[ℚ] CoordinateRing

/-- The universal cube root inside the scalar-extended coordinate ring. -/
def universalRootBase (K : Type) [Field K] [Algebra ℚ K] : Base K :=
  Algebra.TensorProduct.includeRight zeta

variable (w : K)

/-- The linear factor of the cyclotomic splitting attached to a primitive cube
root `w`: for `w = root` this is `firstFactor`, for `w = -root - 1` it is
`secondFactor` (source: the two components of §8.1). -/
def factor : Base K := universalRootBase K - algebraMap K (Base K) w

/-- The ideal cutting out the component attached to `w`. -/
def componentIdeal : Ideal (Base K) := Ideal.span {factor w}

/-- The coordinate ring of the component attached to `w`. -/
abbrev Comp := Base K ⧸ componentIdeal w
-- Mathlib v4.31: `algebraMap K (Comp w)` is written with its ring-hom type below, so the
-- quotient's semiring instance is found before the `Algebra` search runs.

/-- The tautological map from the rational coordinate ring to the component. -/
def qMap : CoordinateRing →ₐ[ℚ] Comp w :=
  (Ideal.Quotient.mkₐ ℚ (componentIdeal w)).comp Algebra.TensorProduct.includeRight

/-- The parameter `λ = w / (1 - w)` of the affine chart. -/
def lam : K := w / (1 - w)

variable {w} (hw : w ^ 2 + w + 1 = 0)

include hw

omit [Algebra ℚ K] in
theorem one_sub_ne_zero : 1 - w ≠ 0 := by
  intro h
  have he : w = 1 := by linear_combination -h
  rw [he] at hw
  norm_num at hw

omit [Algebra ℚ K] in
theorem lam_relation : 3 * lam w ^ 2 + 3 * lam w + 1 = 0 := by
  unfold lam
  field_simp [one_sub_ne_zero hw]
  linear_combination hw

omit [Algebra ℚ K] in
theorem lam_ne_zero : lam w ≠ 0 := by
  intro h
  have hr := lam_relation hw
  rw [h] at hr
  norm_num at hr

omit hw

omit [CharZero K] in
theorem qMap_zeta : qMap w zeta = (algebraMap K (Comp w) : K →+* Comp w) w := by
  have h : Ideal.Quotient.mk (componentIdeal w) (factor w) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  change Ideal.Quotient.mk (componentIdeal w) (universalRootBase K - algebraMap K (Base K) w) = 0 at h
  rw [map_sub] at h
  exact sub_eq_zero.mp h

include hw

theorem qMap_b : qMap w b = (algebraMap K (Comp w) : K →+* Comp w) (lam w) * qMap w c := by
  have h : zeta * (b + c) = b := by
    unfold zeta
    calc b * bcInv * (b + c) = b * ((b + c) * bcInv) := by ring
         _ = b := by rw [bc_mul_bcInv, mul_one]
  have hq := congrArg (qMap w) h
  rw [map_mul, map_add, qMap_zeta] at hq
  have he : (1 - w) * lam w = w := by
    unfold lam
    exact mul_div_cancel₀ w (one_sub_ne_zero hw)
  have heq := congrArg (algebraMap K (Comp w) : K →+* Comp w) he
  simp only [map_mul, map_sub, map_one] at heq
  have hu : IsUnit (1 - (algebraMap K (Comp w) : K →+* Comp w) w) := by
    simpa only [map_sub, map_one] using!
      (isUnit_iff_ne_zero.mpr (one_sub_ne_zero hw)).map (algebraMap K (Comp w) : K →+* Comp w)
  apply hu.mul_left_cancel
  calc
    _ = (algebraMap K (Comp w) : K →+* Comp w) w * qMap w c := by linear_combination -hq
    _ = (1 - (algebraMap K (Comp w) : K →+* Comp w) w) * (algebraMap K (Comp w) (lam w) * qMap w c) :=
      (congrArg (fun t : Comp w => t * qMap w c) heq).symm.trans
        (mul_assoc (1 - (algebraMap K (Comp w) : K →+* Comp w) w) (algebraMap K (Comp w) (lam w)) (qMap w c))

omit hw

/-- The cubic coefficient of the chart, as a polynomial in the affine parameter. -/
def a3Poly (w : K) : K[X] := X * (-C (lam w) - 3 * (1 + C (lam w)) * X)

/-- The smoothness discriminant of the chart. -/
def smoothPoly (w : K) : K[X] := (3 * X - 1) ^ 3 - 27 * a3Poly w

/-- The polynomial inverted in the affine-line presentation of the component. -/
def denom (w : K) : K[X] := X * a3Poly w * smoothPoly w

include hw

omit [Algebra ℚ K] in
theorem denom_ne_zero : denom w ≠ 0 := by
  have hlin : -C (lam w) - 3 * (1 + C (lam w)) * X ≠ 0 := by
    intro h
    have hh := congrArg (Polynomial.eval 0) h
    simp only [eval_sub, eval_neg, eval_C, eval_mul, eval_add, eval_ofNat, eval_one,
      eval_X, mul_zero, sub_zero, eval_zero] at hh
    exact lam_ne_zero hw (neg_eq_zero.mp hh)
  have ha : a3Poly w ≠ 0 := mul_ne_zero X_ne_zero hlin
  have hs : smoothPoly w ≠ 0 := by
    intro h
    have hh := congrArg (Polynomial.eval 0) h
    norm_num [smoothPoly, a3Poly] at hh
  exact mul_ne_zero (mul_ne_zero X_ne_zero ha) hs

omit hw

/-- The affine-line localization presenting the component attached to `w`. -/
abbrev CurveRing (w : K) := Localization.Away (denom w)

/-- Evaluation of a polynomial at the image of the coordinate `c`. -/
def evalPoly (w : K) : K[X] →ₐ[K] Comp w := Polynomial.aeval (qMap w c)

include hw

theorem evalPoly_denom : evalPoly w (denom w) = qMap w (c * a3 * smoothFactor) := by
  have hs : smoothFactor = a1 ^ 3 - 27 * a3 := by
    unfold smoothFactor smoothFactorBase a1 a3
    rw [map_sub, map_pow, map_mul, map_ofNat]
  rw [denom, a3Poly, smoothPoly, a3Poly]
  simp only [map_mul, map_sub, map_neg, map_add, map_pow, map_ofNat, map_one,
    evalPoly, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [hs, a1_formula, a3_formula]
  simp only [map_mul, map_sub, map_neg, map_pow, map_ofNat, map_one, qMap_b hw]
  ring

theorem evalPoly_denom_unit : IsUnit (evalPoly w (denom w)) := by
  rw [evalPoly_denom hw]
  exact ((c_isUnit.mul a3_isUnit).mul smoothFactor_isUnit).map (qMap w)

/-- The inverse chart, from the localized polynomial ring to the component. -/
def fromCurve : CurveRing w →+* Comp w :=
  IsLocalization.Away.lift (denom w) (evalPoly_denom_unit hw)

/-- The inverse chart as a `K`-algebra map. -/
def fromCurveAlg : CurveRing w →ₐ[K] Comp w where
  toRingHom := fromCurve hw
  commutes' z := by
    rw [IsScalarTower.algebraMap_apply K K[X] (CurveRing w)]
    change fromCurve hw (algebraMap K[X] (CurveRing w) (C z)) = _
    rw [fromCurve, IsLocalization.Away.lift_eq]
    exact Polynomial.aeval_C (qMap w c) z

omit hw

/-- The affine parameter of the chart. -/
def t (w : K) : CurveRing w := algebraMap K[X] (CurveRing w) X

/-- The second chart coordinate. -/
def beta (w : K) : CurveRing w := algebraMap K (CurveRing w) (lam w) * t w

include hw

omit [Algebra ℚ K] in
theorem parameter_relation : beta w ^ 3 = (beta w + t w) ^ 3 := by
  have h := congrArg (algebraMap K (CurveRing w)) (lam_relation hw)
  simp only [map_add, map_mul, map_pow, map_ofNat, map_one, map_zero] at h
  unfold beta
  linear_combination -(t w ^ 3) * h

theorem parameter_denom :
    affineParameterEval (beta w) (t w) (parameter_relation hw) denominatorBase =
      algebraMap K[X] (CurveRing w) (denom w) := by
  simp only [denominatorBase, smoothFactorBase, a1Base, a3Base, map_mul, map_sub,
    map_pow, map_neg, map_ofNat, map_one]
  have hb : affineParameterEval (beta w) (t w) (parameter_relation hw) bBase = beta w := by
    simp [affineParameterEval, bBase, parameterEval, bPolynomial]
  have hc : affineParameterEval (beta w) (t w) (parameter_relation hw) cBase = t w := by
    simp [affineParameterEval, cBase, parameterEval, cPolynomial]
  rw [hb, hc]
  simp only [denom, smoothPoly, a3Poly, map_mul, map_sub, map_pow, map_neg, map_add,
    map_ofNat, map_one]
  change t w * (-3 * t w ^ 2 - beta w - 3 * beta w * t w) *
      ((3 * t w - 1) ^ 3 - 27 * (-3 * t w ^ 2 - beta w - 3 * beta w * t w)) =
    t w * (t w * (-algebraMap K (CurveRing w) (lam w) -
        3 * (1 + algebraMap K (CurveRing w) (lam w)) * t w)) *
      ((3 * t w - 1) ^ 3 - 27 * (t w * (-algebraMap K (CurveRing w) (lam w) -
        3 * (1 + algebraMap K (CurveRing w) (lam w)) * t w)))
  unfold beta
  ring

theorem parameter_denom_unit :
    IsUnit (affineParameterEval (beta w) (t w) (parameter_relation hw) denominatorBase) := by
  rw [parameter_denom hw]
  exact IsLocalization.Away.algebraMap_isUnit (denom w)

/-- The chart from the rational coordinate ring to the localized polynomial ring. -/
def chart : CoordinateRing →+* CurveRing w :=
  coordinateRingMap (beta w) (t w) (parameter_relation hw) (parameter_denom_unit hw)

theorem chart_b : chart hw b = beta w := coordinateRingMap_b _ _ _ _

theorem chart_c : chart hw c = t w := coordinateRingMap_c _ _ _ _

theorem chart_zeta : chart hw zeta = algebraMap K (CurveRing w) w := by
  have h : zeta * (b + c) = b := by
    unfold zeta
    calc b * bcInv * (b + c) = b * ((b + c) * bcInv) := by ring
         _ = b := by rw [bc_mul_bcInv, mul_one]
  have hr : w * (lam w + 1) = lam w := by
    unfold lam
    field_simp [one_sub_ne_zero hw]
    ring
  have hr' := congrArg (algebraMap K (CurveRing w)) hr
  simp only [map_mul, map_add, map_one] at hr'
  apply (b_add_c_isUnit.map (chart hw)).mul_right_cancel
  have hh := congrArg (chart hw) h
  simp only [map_mul, map_add] at hh
  rw [map_add, hh, chart_b hw, chart_c hw]
  unfold beta
  calc
    _ = (algebraMap K (CurveRing w) w * (algebraMap K (CurveRing w) (lam w) + 1)) * t w := by
          rw [hr']
    _ = _ := by ring

/-- The chart extended to the scalar-extended coordinate ring `Base K`. -/
def tensorChart : Base K →ₐ[K] CurveRing w :=
  Algebra.TensorProduct.lift (Algebra.ofId K (CurveRing w)) (chart hw).toRatAlgHom
    (fun _ _ => Commute.all _ _)

theorem tensorChart_factor : tensorChart hw (factor w) = 0 := by
  rw [factor, map_sub, (tensorChart hw).commutes]
  change algebraMap K (CurveRing w) 1 * chart hw zeta - algebraMap K (CurveRing w) w = 0
  rw [map_one, one_mul, chart_zeta hw, sub_self]

/-- The chart descends to the component. -/
def toCurve : Comp w →ₐ[K] CurveRing w :=
  Ideal.Quotient.liftₐ (componentIdeal w) (tensorChart hw) (by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    simp only [map_mul, tensorChart_factor hw, zero_mul])

theorem toCurve_q (x : CoordinateRing) : toCurve hw (qMap w x) = chart hw x := by
  change algebraMap K (CurveRing w) 1 * chart hw x = chart hw x
  rw [map_one, one_mul]

theorem fromCurve_t : fromCurveAlg hw (t w) = qMap w c := by
  change fromCurve hw (algebraMap K[X] (CurveRing w) X) = qMap w c
  rw [fromCurve, IsLocalization.Away.lift_eq]
  exact Polynomial.aeval_X _

theorem fromCurve_chart (x : CoordinateRing) : fromCurveAlg hw (chart hw x) = qMap w x := by
  have he := coordinateRing_ringHom_ext ((fromCurveAlg hw).toRingHom.comp (chart hw))
    (qMap w).toRingHom
    (by
      change fromCurveAlg hw (chart hw b) = qMap w b
      rw [chart_b hw, beta, map_mul, (fromCurveAlg hw).commutes, fromCurve_t hw, qMap_b hw])
    (by
      change fromCurveAlg hw (chart hw c) = qMap w c
      rw [chart_c hw, fromCurve_t hw])
  exact DFunLike.congr_fun he x

theorem from_to : (fromCurveAlg hw).comp (toCurve hw) = AlgHom.id K (Comp w) := by
  apply Ideal.Quotient.algHom_ext
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro z
    change fromCurveAlg hw (toCurve hw ((algebraMap K (Comp w) : K →+* Comp w) z)) = (algebraMap K (Comp w) : K →+* Comp w) z
    rw [(toCurve hw).commutes, (fromCurveAlg hw).commutes]
  · apply AlgHom.ext
    intro x
    change fromCurveAlg hw (toCurve hw (qMap w x)) = qMap w x
    rw [toCurve_q hw, fromCurve_chart hw]

theorem to_from : (toCurve hw).comp (fromCurveAlg hw) = AlgHom.id K (CurveRing w) := by
  apply IsLocalization.algHom_ext (Submonoid.powers (denom w))
  apply Polynomial.algHom_ext
  change toCurve hw (fromCurveAlg hw (t w)) = t w
  rw [fromCurve_t hw, toCurve_q hw, chart_c hw]

/-- **The component attached to a primitive cube root `w` is an affine-line
localization.**

Informal source: the explicit presentation of a cyclotomic component of the fine
level-three base, used in §8.1 of `Vasiu_integral_models_streamlined.tex` and in
Va3 6.2.3.  For `w = root` this is the first component, for `w = -root - 1` the
second one. -/
def componentEquiv : Comp w ≃ₐ[K] CurveRing w :=
  AlgEquiv.ofAlgHom (toCurve hw) (fromCurveAlg hw) (to_from hw) (from_to hw)

omit [Algebra ℚ K] in
theorem curveRing_isDomain : IsDomain (CurveRing w) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (CurveRing w)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (denom_ne_zero hw))

theorem component_isDomain : IsDomain (Comp w) :=
  haveI := curveRing_isDomain hw
  Function.Injective.isDomain (componentEquiv hw).toRingHom (componentEquiv hw).injective


end Generic

section SecondComponent

open StandardModularLevelThreeComponentSplit

/-- The second primitive cube root: the "scalar twist" of `root`. -/
def secondRoot : ℂ := -root - 1

theorem secondRoot_relation : secondRoot ^ 2 + secondRoot + 1 = 0 := by
  have hr := root_relation
  unfold secondRoot
  linear_combination hr

theorem universalRootBase_complex : universalRootBase ℂ = universalRoot := rfl

/-- The linear factor attached to `secondRoot` is exactly the source's
`secondFactor`. -/
theorem factor_secondRoot : factor secondRoot = secondFactor := by
  unfold factor secondFactor secondRoot
  rw [map_sub, map_neg, map_one, universalRootBase_complex]
  ring

theorem componentIdeal_secondRoot : componentIdeal secondRoot = secondIdeal := by
  unfold componentIdeal secondIdeal
  rw [factor_secondRoot]

/-- **The second cyclotomic component is an affine-line localization.**

Informal source: the second of the two components of §8.1 of
`Vasiu_integral_models_streamlined.tex` (the scalar twist of the first one). -/
def secondFactorEquiv :
    (R ⧸ secondIdeal) ≃ₐ[ℂ] CurveRing secondRoot :=
  (Ideal.quotientEquivAlgOfEq ℂ componentIdeal_secondRoot.symm).trans
    (componentEquiv secondRoot_relation)

theorem secondFactor_isDomain' : IsDomain (R ⧸ secondIdeal) :=
  haveI := curveRing_isDomain secondRoot_relation
  Function.Injective.isDomain secondFactorEquiv.toRingHom secondFactorEquiv.injective

end SecondComponent

end VasiuICM.LevelThreeComponentCurveGeneric

end
