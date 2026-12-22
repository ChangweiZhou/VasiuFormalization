import RequestProject.Vasiu.StandardModularMarkedPeriodSurjectivity
import RequestProject.Vasiu.StandardModularAdelicPeriodComparison

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularFullLevelReduction
open StandardModularFineLevelThreeScheme StandardModularHodgePeriod
noncomputable section

theorem principalThreePeriodClassifyingMap_surjective :
    Function.Surjective principalThreePeriodClassifyingMap := by
  intro phi
  obtain ⟨⟨J,g⟩,hg⟩ := residualPeriodClassifyingMap_surjective phi
  obtain ⟨k,hk⟩ := integralMatrixModThree_surjective g
  let e := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
    (A := RationalFiniteAdeleRing)
  refine ⟨Quotient.mk (complexUniformizationSetoid
    (generalLinearTwoFiniteAdelePrincipalLevel 3)) (J,e.symm k.val), ?_⟩
  rw [principalThreePeriodClassifyingMap_mk, MulEquiv.apply_symm_apply]
  rw [adelicPeriodClassifyingMap_of_factorization J k.val 1 k (by simp)]
  have hJ : rationalConjugateHodgePoint
      ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm 1)⁻¹ J = J := by
    apply Subtype.ext
    simp [rationalConjugateHodgePoint]
  rw [hJ,hk]
  exact hg

def principalThreePeriodSection (phi : CoordinateRing →ₐ[ℚ] ℂ) :
    ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3) :=
  (principalThreePeriodClassifyingMap_surjective phi).choose

theorem principalThreePeriodSection_right_inverse :
    Function.RightInverse principalThreePeriodSection principalThreePeriodClassifyingMap :=
  fun phi => (principalThreePeriodClassifyingMap_surjective phi).choose_spec

private theorem surjective_cast_domain {A B C : Type} (h : A = B) (f : B → C)
    (hf : Function.Surjective f) :
    Function.Surjective (cast (congrArg (fun T : Type => T → C) h.symm) f) := by
  cases h
  exact hf

theorem modularPrincipalThreePeriodClassifyingMap_surjective
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Function.Surjective (modularPrincipalThreePeriodClassifyingMap p hp hp5) := by
  exact surjective_cast_domain
    (congrArg ComplexShimuraPoints
      (standardModularCoverPrimeToPFiniteAdelicLevel_subgroup_eq_principal p hp
        (ModularPrincipalLevelIndex.three p hp hp5)))
    principalThreePeriodClassifyingMap principalThreePeriodClassifyingMap_surjective

def modularPrincipalThreePeriodSection (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (phi : CoordinateRing →ₐ[ℚ] ℂ) :
    ComplexShimuraPoints
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5)).subgroup :=
  (modularPrincipalThreePeriodClassifyingMap_surjective p hp hp5 phi).choose

theorem modularPrincipalThreePeriodSection_right_inverse
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Function.RightInverse (modularPrincipalThreePeriodSection p hp hp5)
      (modularPrincipalThreePeriodClassifyingMap p hp hp5) :=
  fun phi => (modularPrincipalThreePeriodClassifyingMap_surjective p hp hp5 phi).choose_spec


end
end VasiuICM.StandardModularPeriodUniformization

