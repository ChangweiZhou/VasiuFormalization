import RequestProject.Vasiu.StandardModularAdelicPeriodComparison
import RequestProject.Vasiu.StandardModularResidualPeriodSwap

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# Actual adelic right translation by the marked swap

The integer swap matrix is mapped into the actual integral finite-adelic
matrix subgroup. Its reduction is the checked residual swap. Factorization
independence then proves the right-translation law for the actual adelic
classifier. The residue-kernel description proves preservation of principal
level three, so this particular translation descends to that double quotient.

This does not identify the legacy D marking with S or replace the level-erasing
production generic-model boundary. General translations still change levels.
-/

noncomputable section
namespace VasiuICM.StandardModularPeriodUniformization

open ModularCurveShimura StandardModularFullLevelReduction
open StandardModularRationalHodgeStabilizer StandardModularHodgePeriod
open StandardModularEllipticLattice StandardModularFineLevelThreeScheme
open StandardModularDeckInvolution GeneralLinearTwoFiniteAdeleCompactness

/-- The actual integer matrix swapping the two marked columns. -/
def integerSwapMatrix : Matrix.GeneralLinearGroup (Fin 2) ℤ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by decide
  inv_val := by decide

/-- Its actual integral finite-adelic lift, retaining entrywise integrality
of the matrix and its inverse. -/
def adelicSwapLift : generalLinearTwoMatrixIntegralSubgroup :=
  let z := Matrix.GeneralLinearGroup.map
    (Int.castRingHom RationalFiniteAdeleIntegralProduct) integerSwapMatrix
  ⟨Matrix.GeneralLinearGroup.map integralRingHom z, by
    constructor
    · intro i j
      exact ⟨z.val i j, rfl⟩
    · intro i j
      exact ⟨z.inv i j, rfl⟩⟩

theorem adelicSwapLift_eq_integer :
    adelicSwapLift.val = Matrix.GeneralLinearGroup.map
      (Int.castRingHom RationalFiniteAdeleRing) integerSwapMatrix := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change integralRingHom (integerSwapMatrix.val i j : RationalFiniteAdeleIntegralProduct) =
    (integerSwapMatrix.val i j : RationalFiniteAdeleRing)
  exact map_intCast integralRingHom _

/-- The residue is derived from the explicit integral lift. -/
theorem adelicSwapLift_modThree :
    integralMatrixModThree adelicSwapLift = residualSwapMatrix := by
  rw [integralMatrixModThree_of_integer integerSwapMatrix adelicSwapLift
    adelicSwapLift_eq_integer]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Right translation of the actual adelic classifier agrees with the
explicit coordinate involution. No equivariance equation is an input. -/
theorem adelicPeriodClassifyingMap_swap (J : HodgeDomain) (g : FiniteAdeleMatrixGL2) :
    adelicPeriodClassifyingMap J (g * adelicSwapLift.val) =
      (adelicPeriodClassifyingMap J g).comp sigmaAlg := by
  let q := rationalAdelicLatticeBasisChange g
  let k : generalLinearTwoMatrixIntegralSubgroup :=
    ⟨rationalAdelicLatticeIntegralFactor g, rationalAdelicLatticeIntegralFactor_integral g⟩
  have hf : rationalMatrixToFiniteAdeles q * (k * adelicSwapLift).val =
      g * adelicSwapLift.val := by
    change rationalMatrixToFiniteAdeles q * (k.val * adelicSwapLift.val) = _
    rw [← mul_assoc, rationalAdelicLatticeLeftFactor_factorization g]
  rw [adelicPeriodClassifyingMap_of_factorization _ _ q (k * adelicSwapLift) hf,
    map_mul, adelicSwapLift_modThree, residualPeriodClassifyingMap_swap]
  rfl

/-- The same integral lift as a point of the represented group. -/
def adelicSwapPoint : generalLinearTwoFiniteAdeleIntegralLevel :=
  let e := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
    (A := RationalFiniteAdeleRing)
  ⟨e.symm adelicSwapLift.val, by
    change e (e.symm adelicSwapLift.val) ∈ generalLinearTwoMatrixIntegralSubgroup
    rw [e.apply_symm_apply]
    exact adelicSwapLift.property⟩

theorem adelicSwapPoint_matrix :
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
      adelicSwapPoint.val = adelicSwapLift.val :=
  MulEquiv.apply_symm_apply _ _

/-- Principal level three is preserved by conjugation with this actual
integral point, by the proved residue-kernel description. -/
theorem principalThree_conjugate_swap (u : FiniteAdelicGL2)
    (hu : u ∈ generalLinearTwoFiniteAdelePrincipalLevel 3) :
    adelicSwapPoint.val⁻¹ * u * adelicSwapPoint.val ∈
      generalLinearTwoFiniteAdelePrincipalLevel 3 := by
  let v : generalLinearTwoFiniteAdeleIntegralLevel := ⟨u, hu.1⟩
  have hv : v ∈ integralPointModThree.ker := by
    rw [integralPointModThree_ker]
    exact hu
  have hc : adelicSwapPoint⁻¹ * v * adelicSwapPoint ∈ integralPointModThree.ker := by
    change integralPointModThree (adelicSwapPoint⁻¹ * v * adelicSwapPoint) = 1
    have hv' : integralPointModThree v = 1 := hv
    simp only [map_mul, map_inv, hv', mul_one, inv_mul_cancel]
  rw [integralPointModThree_ker] at hc
  exact hc

/-- Actual right translation on the principal-three double quotient. Its
well-definedness uses the proved preservation of that level. -/
def principalThreePeriodSwap :
    ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3) →
      ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3) :=
  Quotient.map (fun x => (x.1, x.2 * adelicSwapPoint.val)) (by
    intro x y h
    obtain ⟨q, u, hJ, hg⟩ := h
    refine ⟨q, ⟨adelicSwapPoint.val⁻¹ * u.val * adelicSwapPoint.val,
      principalThree_conjugate_swap u.val u.property⟩, hJ, ?_⟩
    change y.2 * adelicSwapPoint.val = rationalToFiniteAdeles q *
      (x.2 * adelicSwapPoint.val) *
        (adelicSwapPoint.val⁻¹ * u.val * adelicSwapPoint.val)
    rw [hg]
    group)

/-- The principal-level quotient projection intertwines the actual right
translation on representatives with the descended map. -/
theorem principalThreePeriodSwap_mk (x : ComplexUniformizationPairs) :
    principalThreePeriodSwap
      (Quotient.mk (complexUniformizationSetoid (generalLinearTwoFiniteAdelePrincipalLevel 3)) x) =
      Quotient.mk (complexUniformizationSetoid (generalLinearTwoFiniteAdelePrincipalLevel 3))
        (x.1, x.2 * adelicSwapPoint.val) := rfl

/-- The actual quotient projection and classifier commute with the actual
principal-level right translation and coordinate involution. -/
theorem principalThreePeriodClassifyingMap_swap
    (x : ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel 3)) :
    principalThreePeriodClassifyingMap (principalThreePeriodSwap x) =
      (principalThreePeriodClassifyingMap x).comp sigmaAlg := by
  induction x using Quotient.inductionOn with
  | _ x =>
    change adelicPeriodClassifyingMap x.1
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
        (x.2 * adelicSwapPoint.val)) = _
    rw [map_mul, adelicSwapPoint_matrix]
    exact adelicPeriodClassifyingMap_swap x.1 _

end VasiuICM.StandardModularPeriodUniformization

#print axioms VasiuICM.StandardModularPeriodUniformization.adelicSwapLift_modThree
#print axioms VasiuICM.StandardModularPeriodUniformization.adelicPeriodClassifyingMap_swap
#print axioms VasiuICM.StandardModularPeriodUniformization.principalThreePeriodClassifyingMap_swap
