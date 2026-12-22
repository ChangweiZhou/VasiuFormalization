import RequestProject.Vasiu.StandardModularResidualMarkedRigidity
import RequestProject.Vasiu.StandardModularAdelicPeriodSection

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
/-!
# Exact marked principal-level period equivalence

Equality of marked classifying maps recovers a simultaneous integral change
of Hodge point and residual basis. Its reduction kernel gives the actual
principal-level double-quotient relation. This proves injectivity of the
constructed adelic map and the remaining round trip for its section.

This is a point-valued comparison, not a family or arithmetic canonicity theorem.
-/

namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularFullLevelReduction
open StandardModularRationalHodgeStabilizer StandardModularHodgePeriod
open StandardModularFineLevelThreeScheme GeneralLinearCoordinate
noncomputable section

theorem principal_relation_of_integral_classifying_eq (J K : HodgeDomain)
    (k l : generalLinearTwoMatrixIntegralSubgroup)
    (h : residualPeriodClassifyingMap J (integralMatrixModThree k) =
      residualPeriodClassifyingMap K (integralMatrixModThree l)) :
    ComplexUniformizationRel (generalLinearTwoFiniteAdelePrincipalLevel 3)
      (J,(affineGroupPointsMulEquiv (Fin 2) ℚ).symm k.val)
      (K,(affineGroupPointsMulEquiv (Fin 2) ℚ).symm l.val) := by
  obtain ⟨z,hK,hl⟩ := simultaneous_integral_transition_of_classifyingMap_eq J K _ _ h
  let a : generalLinearTwoMatrixIntegralSubgroup :=
    ⟨rationalMatrixToFiniteAdeles (integralMatrixToRationals z),
      (rationalMatrix_mem_integral_iff_exists_integral _).mpr ⟨z,rfl⟩⟩
  have ha : integralMatrixModThree a = Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) z := by
    apply integralMatrixModThree_of_integer z a
    apply Units.ext
    apply Matrix.ext
    intro i j
    change algebraMap ℚ RationalFiniteAdeleRing (z.val i j : ℚ) = (z.val i j : RationalFiniteAdeleRing)
    exact map_intCast (algebraMap ℚ RationalFiniteAdeleRing) _
  let u := k⁻¹ * a⁻¹ * l
  have hu : u ∈ integralMatrixModThree.ker := by
    change integralMatrixModThree (k⁻¹ * a⁻¹ * l) = 1
    rw [map_mul, map_mul, map_inv, map_inv, ha, hl]
    group
  rw [integralMatrixModThree_ker] at hu
  let e := affineGroupPointsMulEquiv (Fin 2) ℚ (A := RationalFiniteAdeleRing)
  let v : generalLinearTwoFiniteAdelePrincipalLevel 3 := ⟨e.symm u.val, by
    change e (e.symm u.val) ∈ generalLinearTwoMatrixPrincipalLevel 3
    rw [e.apply_symm_apply]
    exact hu⟩
  refine ⟨integralMatrixPoint z,v,congrArg Subtype.val hK,?_⟩
  apply e.injective
  rw [map_mul, map_mul, rationalToFiniteAdeles_matrix]
  simp only [v, integralMatrixPoint, e, MulEquiv.apply_symm_apply]
  change l.val = a.val * k.val * u.val
  change l.val = a.val * k.val * (k.val⁻¹ * a.val⁻¹ * l.val)
  group

theorem exists_integral_marked_representative (x : ComplexUniformizationPairs) :
    ∃ (J : HodgeDomain) (k : generalLinearTwoMatrixIntegralSubgroup),
      ComplexUniformizationRel (generalLinearTwoFiniteAdelePrincipalLevel 3)
        x (J,(affineGroupPointsMulEquiv (Fin 2) ℚ).symm k.val) ∧
      adelicPeriodClassifyingMap x.1 (affineGroupPointsMulEquiv (Fin 2) ℚ x.2) =
        residualPeriodClassifyingMap J (integralMatrixModThree k) := by
  let e := affineGroupPointsMulEquiv (Fin 2) ℚ (A := RationalFiniteAdeleRing)
  let q := (affineGroupPointsMulEquiv (Fin 2) ℚ (A := ℚ)).symm
    (rationalAdelicLatticeBasisChange (e x.2))
  let k : generalLinearTwoMatrixIntegralSubgroup :=
    ⟨rationalAdelicLatticeIntegralFactor (e x.2), rationalAdelicLatticeIntegralFactor_integral (e x.2)⟩
  refine ⟨rationalConjugateHodgePoint q⁻¹ x.1,k,?_,rfl⟩
  refine ⟨q⁻¹,⟨1,(generalLinearTwoFiniteAdelePrincipalLevel 3).one_mem⟩,rfl,?_⟩
  have hf : rationalToFiniteAdeles q * e.symm k.val = x.2 := by
    apply e.injective
    rw [map_mul, rationalToFiniteAdeles_matrix, e.apply_symm_apply]
    simp only [q, MulEquiv.apply_symm_apply]
    change rationalMatrixToFiniteAdeles (rationalAdelicLatticeBasisChange (e x.2)) * k.val = e x.2
    exact rationalAdelicLatticeLeftFactor_factorization (e x.2)
  change e.symm k.val = rationalToFiniteAdeles q⁻¹ * x.2 * 1
  rw [← hf, map_inv]
  group

theorem principalThreePeriodClassifyingMap_injective :
    Function.Injective principalThreePeriodClassifyingMap := by
  intro x y h
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      obtain ⟨J,k,hx,hfx⟩ := exists_integral_marked_representative x
      obtain ⟨K,l,hy,hfy⟩ := exists_integral_marked_representative y
      change adelicPeriodClassifyingMap x.1 (affineGroupPointsMulEquiv (Fin 2) ℚ x.2) =
        adelicPeriodClassifyingMap y.1 (affineGroupPointsMulEquiv (Fin 2) ℚ y.2) at h
      rw [hfx,hfy] at h
      exact Quotient.sound (complexUniformizationRel_trans _ hx
        (complexUniformizationRel_trans _ (principal_relation_of_integral_classifying_eq J K k l h)
          (complexUniformizationRel_symm _ hy)))

private theorem injective_cast_domain {A B C : Type} (h : A = B) (f : B → C)
    (hf : Function.Injective f) :
    Function.Injective (cast (congrArg (fun T : Type => T → C) h.symm) f) := by
  cases h
  exact hf

theorem modularPrincipalThreePeriodClassifyingMap_injective
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Function.Injective (modularPrincipalThreePeriodClassifyingMap p hp hp5) := by
  exact injective_cast_domain
    (congrArg ComplexShimuraPoints
      (standardModularCoverPrimeToPFiniteAdelicLevel_subgroup_eq_principal p hp
        (ModularPrincipalLevelIndex.three p hp hp5)))
    principalThreePeriodClassifyingMap principalThreePeriodClassifyingMap_injective

theorem modularPrincipalThreePeriodSection_left_inverse
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Function.LeftInverse (modularPrincipalThreePeriodSection p hp hp5)
      (modularPrincipalThreePeriodClassifyingMap p hp hp5) := by
  intro x
  apply modularPrincipalThreePeriodClassifyingMap_injective p hp hp5
  exact modularPrincipalThreePeriodSection_right_inverse p hp hp5 _

def modularPrincipalThreePeriodEquiv (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ComplexShimuraPoints
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp hp5)).subgroup ≃
      (CoordinateRing →ₐ[ℚ] ℂ) where
  toFun := modularPrincipalThreePeriodClassifyingMap p hp hp5
  invFun := modularPrincipalThreePeriodSection p hp hp5
  left_inv := modularPrincipalThreePeriodSection_left_inverse p hp hp5
  right_inv := modularPrincipalThreePeriodSection_right_inverse p hp hp5

end
end VasiuICM.StandardModularPeriodUniformization

