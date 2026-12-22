import RequestProject.Vasiu.StandardModularPeriodFactorizationIndependence

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularFullLevelReduction
open StandardModularRationalHodgeStabilizer StandardModularHodgePeriod
open StandardModularEllipticLattice StandardModularFineLevelThreeScheme
noncomputable section

def adelicPeriodClassifyingMap (J : HodgeDomain) (g : FiniteAdeleMatrixGL2) :
    CoordinateRing →ₐ[ℚ] ℂ :=
  residualPeriodClassifyingMap
    (rationalConjugateHodgePoint
      ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm
        (rationalAdelicLatticeBasisChange g))⁻¹ J)
    (integralMatrixModThree ⟨rationalAdelicLatticeIntegralFactor g,
      rationalAdelicLatticeIntegralFactor_integral g⟩)

theorem adelicPeriodClassifyingMap_of_factorization (J : HodgeDomain)
    (g : FiniteAdeleMatrixGL2) (q : RationalMatrixGL2)
    (k : generalLinearTwoMatrixIntegralSubgroup)
    (h : rationalMatrixToFiniteAdeles q * k.val = g) :
    adelicPeriodClassifyingMap J g = residualPeriodClassifyingMap
      (rationalConjugateHodgePoint
        ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm q)⁻¹ J)
      (integralMatrixModThree k) := by
  apply residualPeriodClassifyingMap_factorization_independent
  exact (rationalAdelicLatticeLeftFactor_factorization g).trans h.symm

theorem adelicPeriodClassifyingMap_rational_left (J : HodgeDomain)
    (g : FiniteAdeleMatrixGL2) (q : RationalMatrixGL2) :
    adelicPeriodClassifyingMap
      (rationalConjugateHodgePoint
        ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm q) J)
      (rationalMatrixToFiniteAdeles q * g) = adelicPeriodClassifyingMap J g := by
  let r := rationalAdelicLatticeBasisChange g
  let k : generalLinearTwoMatrixIntegralSubgroup :=
    ⟨rationalAdelicLatticeIntegralFactor g, rationalAdelicLatticeIntegralFactor_integral g⟩
  have hf : rationalMatrixToFiniteAdeles (q * r) * k.val =
      rationalMatrixToFiniteAdeles q * g := by
    rw [map_mul, mul_assoc]
    exact congrArg (rationalMatrixToFiniteAdeles q * ·)
      (rationalAdelicLatticeLeftFactor_factorization g)
  rw [adelicPeriodClassifyingMap_of_factorization _ _ (q * r) k hf]
  change residualPeriodClassifyingMap _ (integralMatrixModThree k) =
    residualPeriodClassifyingMap _ (integralMatrixModThree k)
  apply congrArg (fun J => residualPeriodClassifyingMap J (integralMatrixModThree k))
  apply Subtype.ext
  simp only [map_mul, mul_inv_rev, map_inv, rationalConjugateHodgePoint]
  group
  rfl

theorem adelicPeriodClassifyingMap_principal_right (J : HodgeDomain)
    (g : FiniteAdeleMatrixGL2) (u : generalLinearTwoMatrixPrincipalLevel 3) :
    adelicPeriodClassifyingMap J (g * u.val) = adelicPeriodClassifyingMap J g := by
  let q := rationalAdelicLatticeBasisChange g
  let k : generalLinearTwoMatrixIntegralSubgroup :=
    ⟨rationalAdelicLatticeIntegralFactor g, rationalAdelicLatticeIntegralFactor_integral g⟩
  let v : generalLinearTwoMatrixIntegralSubgroup := ⟨u.val, u.property.1⟩
  have hv : integralMatrixModThree v = 1 := by
    have hm : v ∈ integralMatrixModThree.ker := by
      rw [integralMatrixModThree_ker]
      exact u.property
    exact hm
  have hf : rationalMatrixToFiniteAdeles q * (k * v).val = g * u.val := by
    change rationalMatrixToFiniteAdeles q * (k.val * u.val) = g * u.val
    rw [← mul_assoc, rationalAdelicLatticeLeftFactor_factorization g]
  rw [adelicPeriodClassifyingMap_of_factorization _ _ q (k * v) hf,
    map_mul, hv, mul_one]
  rfl

def principalThreePeriodClassifyingMap :
    ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3) →
      (CoordinateRing →ₐ[ℚ] ℂ) :=
  Quotient.lift (fun x => adelicPeriodClassifyingMap x.1
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ x.2)) (by
      intro x y h
      obtain ⟨q, u, hJ, hg⟩ := h
      have hJy : y.1 = rationalConjugateHodgePoint q x.1 := Subtype.ext hJ
      let e := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
        (A := RationalFiniteAdeleRing)
      let v : generalLinearTwoMatrixPrincipalLevel 3 := ⟨e u.val, u.property⟩
      change adelicPeriodClassifyingMap x.1 (e x.2) =
        adelicPeriodClassifyingMap y.1 (e y.2)
      rw [hJy, hg, map_mul, map_mul, rationalToFiniteAdeles_matrix]
      rw [adelicPeriodClassifyingMap_principal_right _ _ v]
      have hh := adelicPeriodClassifyingMap_rational_left x.1 (e x.2)
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ q)
      rw [MulEquiv.symm_apply_apply] at hh
      exact hh.symm)

theorem principalThreePeriodClassifyingMap_mk (x : ComplexUniformizationPairs) :
    principalThreePeriodClassifyingMap
      (Quotient.mk (complexUniformizationSetoid (generalLinearTwoFiniteAdelePrincipalLevel 3)) x) =
        adelicPeriodClassifyingMap x.1
          (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ x.2) := rfl

def modularPrincipalThreePeriodClassifyingMap (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ComplexShimuraPoints
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5)).subgroup →
      (CoordinateRing →ₐ[ℚ] ℂ) := by
  rw [standardModularCoverPrimeToPFiniteAdelicLevel_subgroup_eq_principal]
  exact principalThreePeriodClassifyingMap


end
end VasiuICM.StandardModularPeriodUniformization

