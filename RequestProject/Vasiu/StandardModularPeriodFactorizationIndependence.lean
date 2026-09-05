import RequestProject.Vasiu.StandardModularPeriodClassifierEquivariance
import RequestProject.Vasiu.StandardModularIntegralMatrixResidueThree

/-!
# Independence of marked period maps from adelic factorization

The central involution removes the determinant sign in adjugate covariance.
The rational/integral intersection theorem supplies the actual integer
transition between two rational-times-integral factorizations. Reduction
compatibility then proves equality of the marked classifying algebra maps.
This does not yet construct the map on the Shimura double quotient.
-/

namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularFullLevelReduction
open StandardModularRationalHodgeStabilizer StandardModularHodgePeriod
open StandardModularEllipticLattice
noncomputable section

theorem residualPeriodClassifyingMap_neg (J : HodgeDomain) (g : ResidualLevelThreeBasis) :
    residualPeriodClassifyingMap J (-g) = residualPeriodClassifyingMap J g := by
  have hr : integralMatrixToReals (-1) = -1 := by
    apply Units.ext
    ext i j
    simp [integralMatrixToReals, Matrix.GeneralLinearGroup.map, Matrix.one_apply]
  have hJ : rationalConjugateHodgePoint (integralMatrixPoint (-1)) J = J := by
    apply Subtype.ext
    change (rationalToRealGL2 (integralMatrixPoint (-1)) : RealGL2) * J.val *
      (rationalToRealGL2 (integralMatrixPoint (-1)))⁻¹ = J.val
    rw [rationalToRealGL2_integralMatrixPoint, hr]
    simp
  have ha : Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3))
      (integralAdjugate (-1)) = -1 := by
    apply Units.ext
    ext i j
    change (((-1 : Matrix (Fin 2) (Fin 2) ℤ).adjugate i j : ℤ) : ZMod 3) =
      (-1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.adjugate_fin_two, Matrix.one_apply]
  have h := residualPeriodClassifyingMap_integral (-1) J g
  rw [hJ, ha, neg_one_mul] at h
  exact h.symm

theorem residualPeriodClassifyingMap_simultaneous_integral
    (z : IntegralMatrixGL2) (J : HodgeDomain) (g : ResidualLevelThreeBasis) :
    residualPeriodClassifyingMap (rationalConjugateHodgePoint (integralMatrixPoint z) J)
      ((Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) z) * g) =
        residualPeriodClassifyingMap J g := by
  rw [residualPeriodClassifyingMap_integral, ← mul_assoc, ← map_mul]
  have hu : IsUnit z.val.det := (Matrix.GeneralLinearGroup.det z).isUnit
  rcases Int.isUnit_iff.mp hu with hp | hn
  · have hz : integralAdjugate z * z = 1 := by
      apply Units.ext
      change z.val.adjugate * z.val = 1
      rw [Matrix.adjugate_mul, hp, one_smul]
    rw [hz, map_one, one_mul]
  · have hz : integralAdjugate z * z = -1 := by
      apply Units.ext
      change z.val.adjugate * z.val = -1
      rw [Matrix.adjugate_mul, hn, neg_one_smul]
    have hr : Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3))
        (-1 : IntegralMatrixGL2) = -1 := by
      apply Units.ext
      ext i j
      simp [Matrix.GeneralLinearGroup.map, Matrix.one_apply]
    rw [hz, hr, neg_one_mul, residualPeriodClassifyingMap_neg]

theorem exists_integral_factorization_transition
    (q r : RationalMatrixGL2) (k l : FiniteAdeleMatrixGL2)
    (hk : generalLinearTwoMatrixIntegral k) (hl : generalLinearTwoMatrixIntegral l)
    (h : rationalMatrixToFiniteAdeles q * k = rationalMatrixToFiniteAdeles r * l) :
    ∃ z : IntegralMatrixGL2, integralMatrixToRationals z = q⁻¹ * r ∧
      k = rationalMatrixToFiniteAdeles (integralMatrixToRationals z) * l := by
  have he : rationalMatrixToFiniteAdeles (q⁻¹ * r) = k * l⁻¹ := by
    rw [map_mul, map_inv]
    calc
      (rationalMatrixToFiniteAdeles q)⁻¹ * rationalMatrixToFiniteAdeles r =
          ((rationalMatrixToFiniteAdeles q)⁻¹ * (rationalMatrixToFiniteAdeles r * l)) * l⁻¹ := by
            group
      _ = ((rationalMatrixToFiniteAdeles q)⁻¹ * (rationalMatrixToFiniteAdeles q * k)) * l⁻¹ := by
            rw [← h]
      _ = k * l⁻¹ := by group
  have hint : generalLinearTwoMatrixIntegral (rationalMatrixToFiniteAdeles (q⁻¹ * r)) := by
    rw [he]
    exact generalLinearTwoMatrixIntegral_mul hk (generalLinearTwoMatrixIntegral_inv hl)
  obtain ⟨z,hz⟩ := (rationalMatrix_mem_integral_iff_exists_integral (q⁻¹ * r)).mp hint
  refine ⟨z,hz,?_⟩
  rw [hz,he]
  group

theorem residualPeriodClassifyingMap_adelic_integral_transition
    (z : IntegralMatrixGL2) (J : HodgeDomain)
    (k l : generalLinearTwoMatrixIntegralSubgroup)
    (h : k.val = rationalMatrixToFiniteAdeles (integralMatrixToRationals z) * l.val) :
    residualPeriodClassifyingMap (rationalConjugateHodgePoint (integralMatrixPoint z) J)
      (integralMatrixModThree k) = residualPeriodClassifyingMap J (integralMatrixModThree l) := by
  have hcast : rationalMatrixToFiniteAdeles (integralMatrixToRationals z) =
      Matrix.GeneralLinearGroup.map (Int.castRingHom RationalFiniteAdeleRing) z := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change algebraMap ℚ RationalFiniteAdeleRing (z.val i j : ℚ) =
      (z.val i j : RationalFiniteAdeleRing)
    exact map_intCast (algebraMap ℚ RationalFiniteAdeleRing) _
  rw [hcast] at h
  rw [integralMatrixModThree_integer_transition z k l h]
  exact residualPeriodClassifyingMap_simultaneous_integral z J (integralMatrixModThree l)

private theorem rationalConjugateHodgePoint_mul (q r : RationalGL2) (J : HodgeDomain) :
    rationalConjugateHodgePoint (q * r) J =
      rationalConjugateHodgePoint q (rationalConjugateHodgePoint r J) := by
  apply Subtype.ext
  simp only [rationalConjugateHodgePoint, map_mul, mul_inv_rev, mul_assoc]

theorem residualPeriodClassifyingMap_factorization_independent
    (q r : RationalMatrixGL2) (k l : generalLinearTwoMatrixIntegralSubgroup) (J : HodgeDomain)
    (h : rationalMatrixToFiniteAdeles q * k.val = rationalMatrixToFiniteAdeles r * l.val) :
    residualPeriodClassifyingMap
      (rationalConjugateHodgePoint
        ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm q)⁻¹ J)
      (integralMatrixModThree k) =
    residualPeriodClassifyingMap
      (rationalConjugateHodgePoint
        ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm r)⁻¹ J)
      (integralMatrixModThree l) := by
  obtain ⟨z,hz,hkl⟩ := exists_integral_factorization_transition q r k.val l.val
    k.property l.property h
  let e := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ (A := ℚ)
  have hrat : integralMatrixPoint z * (e.symm r)⁻¹ = (e.symm q)⁻¹ := by
    change e.symm (integralMatrixToRationals z) * (e.symm r)⁻¹ = (e.symm q)⁻¹
    rw [hz, map_mul, map_inv]
    group
  have hJ : rationalConjugateHodgePoint (integralMatrixPoint z)
      (rationalConjugateHodgePoint (e.symm r)⁻¹ J) =
        rationalConjugateHodgePoint (e.symm q)⁻¹ J := by
    rw [← rationalConjugateHodgePoint_mul, hrat]
  have hh := residualPeriodClassifyingMap_adelic_integral_transition z
    (rationalConjugateHodgePoint (e.symm r)⁻¹ J) k l hkl
  rw [hJ] at hh
  exact hh

end
end VasiuICM.StandardModularPeriodUniformization
