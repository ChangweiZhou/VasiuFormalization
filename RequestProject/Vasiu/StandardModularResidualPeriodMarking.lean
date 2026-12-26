import RequestProject.Vasiu.StandardModularMarkedPeriodComparison
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Pi

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# Residual level-three markings on represented period curves

Every GL2(ZMod 3) basis gives an actual full three-torsion marking and a point
of the fixed level-three scheme. The column-vector action, its composition,
and its integer-lift formula are proved. The actual integral Hodge action on
one-third-period arguments uses the adjugate coefficient matrix.

Curve-level covariance and principal-level adelic quotient descent are not
asserted here; the constructed map retains the residual marking for that work.
-/

namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularPeriodWeierstrass
open StandardModularFineLevelThreeScheme WeierstrassCurve
noncomputable section

abbrev ResidualLevelThreeBasis := Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)

/-- Column-vector convention: the marked generators are the columns of g. -/
def residualBasisChange (g : ResidualLevelThreeBasis) :
    (ZMod 3 × ZMod 3) ≃+ (ZMod 3 × ZMod 3) :=
  (LinearEquiv.finTwoArrow (ZMod 3) (ZMod 3)).symm.toAddEquiv.trans
    ((Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.toAddEquiv.trans
      (LinearEquiv.finTwoArrow (ZMod 3) (ZMod 3)).toAddEquiv)

theorem residualBasisChange_apply (g : ResidualLevelThreeBasis) (x : ZMod 3 × ZMod 3) :
    residualBasisChange g x =
      (g 0 0 * x.1 + g 0 1 * x.2, g 1 0 * x.1 + g 1 1 * x.2) := by
  change ((Matrix.mulVec g.val ![x.1, x.2]) 0,
    (Matrix.mulVec g.val ![x.1, x.2]) 1) = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem residualBasisChange_mul (g h : ResidualLevelThreeBasis) (x : ZMod 3 × ZMod 3) :
    residualBasisChange (g*h) x = residualBasisChange g (residualBasisChange h x) := by
  simp only [residualBasisChange_apply, Matrix.GeneralLinearGroup.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> ring

def residualPeriodBasis (J : HodgeDomain) (g : ResidualLevelThreeBasis) :
    (ZMod 3 × ZMod 3) ≃+ periodThreeTorsion J :=
  (residualBasisChange g).trans (periodThreeTorsionEquiv J)

def residualPeriodPoint (J : HodgeDomain) (g : ResidualLevelThreeBasis)
    (x : ZMod 3 × ZMod 3) : (model J).toAffine.Point :=
  (residualPeriodBasis J g x).val

theorem residualPeriodPoint_eq_zero_iff (J : HodgeDomain) (g : ResidualLevelThreeBasis)
    (x : ZMod 3 × ZMod 3) : residualPeriodPoint J g x = 0 ↔ x = 0 := by
  change (residualPeriodBasis J g x).val = (0 : periodThreeTorsion J).val ↔ _
  rw [Subtype.val_inj, (residualPeriodBasis J g).map_eq_zero_iff]

theorem residualPeriodPoint_injective (J : HodgeDomain) (g : ResidualLevelThreeBasis) :
    Function.Injective (residualPeriodPoint J g) := by
  intro x y h
  exact (residualPeriodBasis J g).injective (Subtype.ext h)

theorem residualPeriodPoint_order (J : HodgeDomain) (g : ResidualLevelThreeBasis)
    (x : ZMod 3 × ZMod 3) (hx : x ≠ 0) : addOrderOf (residualPeriodPoint J g x) = 3 := by
  apply (addOrderOf_eq_prime_iff (p := 3)).mpr
  exact ⟨(residualPeriodBasis J g x).property,
    fun h => hx ((residualPeriodPoint_eq_zero_iff J g x).mp h)⟩

theorem residualPeriodPoint_neg (J : HodgeDomain) (g : ResidualLevelThreeBasis)
    (x : ZMod 3 × ZMod 3) : residualPeriodPoint J g (-x) = -residualPeriodPoint J g x := by
  exact congrArg Subtype.val ((residualPeriodBasis J g).map_neg x)

theorem residualPeriodPoints_affine (J : HodgeDomain) (g : ResidualLevelThreeBasis) :
    ∃ x0 y0 x1 y1 : ℂ,
      ∃ hP : (model J).toAffine.Nonsingular x0 y0,
      ∃ hQ : (model J).toAffine.Nonsingular x1 y1,
        Affine.Point.some _ _ hP = residualPeriodPoint J g (1,0) ∧
        Affine.Point.some _ _ hQ = residualPeriodPoint J g (0,1) ∧ x1 ≠ x0 := by
  have hp : residualPeriodPoint J g (1,0) ≠ 0 := by
    simp only [ne_eq, residualPeriodPoint_eq_zero_iff]; decide
  have hq : residualPeriodPoint J g (0,1) ≠ 0 := by
    simp only [ne_eq, residualPeriodPoint_eq_zero_iff]; decide
  have hne : residualPeriodPoint J g (1,0) ≠ residualPeriodPoint J g (0,1) := by
    intro h
    have := residualPeriodPoint_injective J g h
    norm_num at this
  have hn : residualPeriodPoint J g (1,0) ≠ -residualPeriodPoint J g (0,1) := by
    rw [← residualPeriodPoint_neg]
    intro h
    have := residualPeriodPoint_injective J g h
    norm_num at this
  cases hP : residualPeriodPoint J g (1,0) with
  | zero => exact (hp hP).elim
  | @some x0 y0 hPns =>
    cases hQ : residualPeriodPoint J g (0,1) with
    | zero => exact (hq hQ).elim
    | @some x1 y1 hQns =>
      refine ⟨x0,y0,x1,y1,hPns,hQns,rfl,rfl,?_⟩
      intro hx
      obtain hy | hy := Affine.Y_eq_of_X_eq hPns.1 hQns.1 hx.symm
      · apply hne
        rw [hP,hQ]
        cases hx
        cases hy
        rfl
      · apply hn
        rw [hP,hQ,Affine.Point.neg_some]
        cases hx
        cases hy
        rfl

theorem exists_residualPeriodClassifyingMap (J : HodgeDomain) (g : ResidualLevelThreeBasis) :
    ∃ phi : CoordinateRing →ₐ[ℚ] ℂ,
      ∃ V : VariableChange ℂ, ∃ x0 y0 x1 y1 : ℂ,
      ∃ hP : (model J).toAffine.Nonsingular x0 y0,
      ∃ hQ : (model J).toAffine.Nonsingular x1 y1,
        Affine.Point.some _ _ hP = residualPeriodPoint J g (1,0) ∧
        Affine.Point.some _ _ hQ = residualPeriodPoint J g (0,1) ∧
        V • model J = fibreCurve phi ∧
        variableChangeX V x0 = 0 ∧ variableChangeY V x0 y0 = 0 ∧
        variableChangeX V x1 = phi c ∧ variableChangeY V x1 y1 = phi (b+c) := by
  obtain ⟨x0,y0,x1,y1,hP,hQ,hp,hq,hx⟩ := residualPeriodPoints_affine J g
  have hd : (model J).Δ ≠ 0 :=
    (periodPair_discriminantNeZero J).weierstrassCurveFLT_Δ_ne_zero
  obtain ⟨p, ⟨had, V, hV, hpx, hpy, hqx, hqy⟩, _⟩ :=
    existsUnique_param_of_levelThreeBasis hd hP
      (hp ▸ residualPeriodPoint_order J g (1,0) (by decide)) hQ
      (hq ▸ residualPeriodPoint_order J g (0,1) (by decide)) hx
  let phi := (paramHom p.1 p.2 had.rel had.gamma_ne had.a3_ne had.smooth_ne).toRatAlgHom
  refine ⟨phi,V,x0,y0,x1,y1,hP,hQ,hp,hq,?_,hpx,hpy,?_,?_⟩
  · exact hV.trans (paramCurve_eq_fibreCurve p.1 p.2 had.rel had.gamma_ne
      had.a3_ne had.smooth_ne).symm
  · exact hqx.trans (paramCurve_sections p.1 p.2 had.rel had.gamma_ne
      had.a3_ne had.smooth_ne).1.symm
  · exact hqy.trans (paramCurve_sections p.1 p.2 had.rel had.gamma_ne
      had.a3_ne had.smooth_ne).2.symm

def residualPeriodClassifyingMap (J : HodgeDomain) (g : ResidualLevelThreeBasis) :
    CoordinateRing →ₐ[ℚ] ℂ := (exists_residualPeriodClassifyingMap J g).choose

theorem residualPeriodClassifyingMap_spec (J : HodgeDomain) (g : ResidualLevelThreeBasis) :
    ∃ V : VariableChange ℂ, ∃ x0 y0 x1 y1 : ℂ,
      ∃ hP : (model J).toAffine.Nonsingular x0 y0,
      ∃ hQ : (model J).toAffine.Nonsingular x1 y1,
        Affine.Point.some _ _ hP = residualPeriodPoint J g (1,0) ∧
        Affine.Point.some _ _ hQ = residualPeriodPoint J g (0,1) ∧
        V • model J = fibreCurve (residualPeriodClassifyingMap J g) ∧
        variableChangeX V x0 = 0 ∧ variableChangeY V x0 y0 = 0 ∧
        variableChangeX V x1 = residualPeriodClassifyingMap J g c ∧
        variableChangeY V x1 y1 = residualPeriodClassifyingMap J g (b+c) :=
  (exists_residualPeriodClassifyingMap J g).choose_spec

theorem residualPeriodPoint_integral (J : HodgeDomain)
    (g : Matrix.GeneralLinearGroup (Fin 2) ℤ) (m n : ℤ) :
    residualPeriodPoint J (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) g)
      ((m : ZMod 3),(n : ZMod 3)) =
      thirdPeriodPoint J (g 0 0 * m + g 0 1 * n) (g 1 0 * m + g 1 1 * n) := by
  change (periodThreeTorsionEquiv J (residualBasisChange _ _)).val = _
  rw [residualBasisChange_apply]
  have h : (((g 0 0 * m + g 0 1 * n : ℤ) : ZMod 3),
      ((g 1 0 * m + g 1 1 * n : ℤ) : ZMod 3)) =
      ((Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) g) 0 0 * (m : ZMod 3) +
        (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) g) 0 1 * (n : ZMod 3),
        (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) g) 1 0 * (m : ZMod 3) +
        (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) g) 1 1 * (n : ZMod 3)) := by
    simp
  rw [← h]
  exact periodThreeTorsionMap_intCast J _ _

theorem residualPeriodPoint_mul (J : HodgeDomain) (g h : ResidualLevelThreeBasis)
    (x : ZMod 3 × ZMod 3) :
    residualPeriodPoint J (g*h) x = residualPeriodPoint J g (residualBasisChange h x) := by
  change (periodThreeTorsionEquiv J (residualBasisChange (g*h) x)).val =
    (periodThreeTorsionEquiv J (residualBasisChange g (residualBasisChange h x))).val
  rw [residualBasisChange_mul]

open StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularFullLevelReduction StandardModularRationalHodgeStabilizer

/-- The actual integral Hodge action transforms period coefficients by the
adjugate matrix, not by the original matrix. -/
theorem integral_thirdPeriodArgument (z : IntegralMatrixGL2) (J : HodgeDomain) (m n : ℤ) :
    ((z 1 1 : ℂ) - (z 1 0 : ℂ) * period J) *
      (((m : ℂ) + n * period (rationalConjugateHodgePoint (integralMatrixPoint z) J)) / 3) =
      (((z 1 1 * m - z 0 1 * n : ℤ) : ℂ) +
        (z 0 0 * n - z 1 0 * m : ℤ) * period J) / 3 := by
  let K := rationalConjugateHodgePoint (integralMatrixPoint z) J
  have hperiod := period_rational_conjugation (integralMatrixPoint z) J
  have hmatrix := rationalToRealGL2_integralMatrixPoint z
  have hperiod' : period K =
      ((z 0 0 : ℂ) * period J - (z 0 1 : ℂ)) /
        ((z 1 1 : ℂ) - (z 1 0 : ℂ) * period J) := by
    simpa [K, hmatrix, integralMatrixToReals] using! hperiod
  have hden : (z 1 1 : ℂ) - (z 1 0 : ℂ) * period J ≠ 0 := by
    intro h
    have hz : period K = 0 := by rw [hperiod', h]; simp
    exact period_im_ne_zero K (by simp [hz])
  change ((z 1 1 : ℂ) - (z 1 0 : ℂ) * period J) *
    (((m : ℂ) + n * period K) / 3) = _
  rw [hperiod']
  push_cast
  field_simp
  ring

theorem integral_thirdPeriodPoint (z : IntegralMatrixGL2) (J : HodgeDomain) (m n : ℤ) :
    uniformizationAddHom J (((z 1 1 : ℂ) - (z 1 0 : ℂ) * period J) *
      (((m : ℂ) + n * period (rationalConjugateHodgePoint (integralMatrixPoint z) J)) / 3)) =
      thirdPeriodPoint J (z 1 1 * m - z 0 1 * n) (z 0 0 * n - z 1 0 * m) := by
  rw [integral_thirdPeriodArgument]
  rfl

end
end VasiuICM.StandardModularPeriodUniformization
