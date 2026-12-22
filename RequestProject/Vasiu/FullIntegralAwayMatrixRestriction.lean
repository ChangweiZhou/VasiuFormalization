import RequestProject.Vasiu.AwayPeriodPositiveSourceNormalization
import RequestProject.Vasiu.StandardModularPeriodFactorizationIndependence

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Restriction of GENUINELY full-integral finite-adelic matrices to the
original away-integral subgroup, including exact integer transition readback.
No assertion about away-only rational intersections is made. -/
noncomputable section
namespace VasiuICM
open GeneralLinearTwoAwayFromPCompactness StandardModularFullLevelReduction

def fullIntegralAwayMatrixRestriction (p : ℕ) (hp : p.Prime) :
    generalLinearTwoMatrixIntegralSubgroup →*
      generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp) where
  toFun k := ⟨Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp) k.val,by
    constructor
    · intro i j
      apply (RationalAwayFromPIntegralSet.mem_iff _).mpr
      intro v
      change (k.val i j) v.val ∈ v.val.adicCompletionIntegers ℚ
      exact (RationalFiniteAdeleIntegralSet.mem_iff (k.val i j)).mp (k.property.1 i j) v.val
    · intro i j
      rw [← map_inv]
      apply (RationalAwayFromPIntegralSet.mem_iff _).mpr
      intro v
      change ((k.val⁻¹) i j) v.val ∈ v.val.adicCompletionIntegers ℚ
      exact (RationalFiniteAdeleIntegralSet.mem_iff ((k.val⁻¹) i j)).mp (k.property.2 i j) v.val⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' a b := by apply Subtype.ext; exact map_mul _ _ _

theorem fullIntegralAwayMatrixRestriction_integer_transition (p : ℕ) (hp : p.Prime)
    (z : Matrix.GeneralLinearGroup (Fin 2) ℤ) (k l : generalLinearTwoMatrixIntegralSubgroup)
    (h : k.val = rationalMatrixToFiniteAdeles (integralMatrixToRationals z)*l.val) :
    fullIntegralAwayMatrixRestriction p hp k =
      awayIntegralIntegerMatrix p hp z * fullIntegralAwayMatrixRestriction p hp l := by
  have hz : rationalMatrixToFiniteAdeles (integralMatrixToRationals z) =
      Matrix.GeneralLinearGroup.map (Int.castRingHom RationalFiniteAdeleRing) z := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact map_intCast (algebraMap ℚ RationalFiniteAdeleRing) (z i j)
  have hz' : Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp)
      (Matrix.GeneralLinearGroup.map (Int.castRingHom RationalFiniteAdeleRing) z) =
      Matrix.GeneralLinearGroup.map (Int.castRingHom (RationalAwayFromPAdeleRing p hp)) z := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact map_intCast (rationalFiniteAdeleAwayRestriction p hp) (z i j)
  apply Subtype.ext
  change Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp) k.val =
    (awayIntegralIntegerMatrix p hp z).val *
      Matrix.GeneralLinearGroup.map (rationalFiniteAdeleAwayRestriction p hp) l.val
  rw [h,hz,map_mul,hz',awayIntegralIntegerMatrix_val]

end VasiuICM
#print axioms VasiuICM.fullIntegralAwayMatrixRestriction
#print axioms VasiuICM.fullIntegralAwayMatrixRestriction_integer_transition
