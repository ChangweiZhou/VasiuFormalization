import RequestProject.Vasiu.AwayIntegralUnsignedSwapConjugation
import RequestProject.Vasiu.AwayPrincipalThreeCompatibleKernelHom

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual unsigned-swap conjugation preserves the ORIGINAL represented K3.
The conjugating swap itself is not asserted to belong to K3. -/
noncomputable section
namespace VasiuICM
open GeneralLinearCoordinate ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

 theorem awayPrincipalThreeIntegralMatrixHom_injective :
    Function.Injective (awayPrincipalThreeIntegralMatrixHom p hp) := by
  intro g h he
  apply Subtype.ext
  apply (affineGroupPointsMulEquiv (Fin 2) ℚ).injective
  exact congrArg Subtype.val he

def originalPrincipalThreeUnsignedSwapPoint
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    generalLinearTwoAwayFromPPrincipalLevel p hp 3 :=
  awayIntegralMatrixPrincipalPoint p hp
    (awayIntegralUnsignedSwapConjugate p hp (awayPrincipalThreeIntegralMatrixHom p hp g))
    (awayIntegralUnsignedSwapConjugate_principalThree p hp hp5 g)

theorem originalPrincipalThreeUnsignedSwapPoint_matrix
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    awayPrincipalThreeIntegralMatrixHom p hp (originalPrincipalThreeUnsignedSwapPoint p hp hp5 g) =
      awayIntegralUnsignedSwapConjugate p hp (awayPrincipalThreeIntegralMatrixHom p hp g) :=
  awayIntegralMatrixPrincipalPoint_matrix p hp _ _

def originalPrincipalThreeUnsignedSwapConjugate :
    generalLinearTwoAwayFromPPrincipalLevel p hp 3 →*
      generalLinearTwoAwayFromPPrincipalLevel p hp 3 where
  toFun := originalPrincipalThreeUnsignedSwapPoint p hp hp5
  map_one' := by
    apply awayPrincipalThreeIntegralMatrixHom_injective p hp
    simp only [originalPrincipalThreeUnsignedSwapPoint_matrix, map_one]
  map_mul' g h := by
    apply awayPrincipalThreeIntegralMatrixHom_injective p hp
    rw [originalPrincipalThreeUnsignedSwapPoint_matrix, map_mul, map_mul,
      map_mul, originalPrincipalThreeUnsignedSwapPoint_matrix,
      originalPrincipalThreeUnsignedSwapPoint_matrix]

theorem originalPrincipalThreeUnsignedSwapConjugate_matrix
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    (awayPrincipalThreeIntegralMatrixHom p hp
      (originalPrincipalThreeUnsignedSwapConjugate p hp hp5 g)).val =
    unsignedSwapConjugate (RationalAwayFromPAdeleRing p hp)
      (awayPrincipalThreeIntegralMatrixHom p hp g).val := by
  change (awayPrincipalThreeIntegralMatrixHom p hp
    (originalPrincipalThreeUnsignedSwapPoint p hp hp5 g)).val = _
  rw [originalPrincipalThreeUnsignedSwapPoint_matrix, awayIntegralUnsignedSwapConjugate_matrix]

theorem originalPrincipalThreeUnsignedSwapConjugate_residue
    (n : ℕ) (hn : n ≠ 0) (hnp : Nat.Coprime n p)
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    awayIntegralMatrixResidue p hp n hn hnp
      (awayPrincipalThreeIntegralMatrixHom p hp
        (originalPrincipalThreeUnsignedSwapConjugate p hp hp5 g)) =
    unsignedSwapConjugate (ZMod n)
      (awayIntegralMatrixResidue p hp n hn hnp (awayPrincipalThreeIntegralMatrixHom p hp g)) := by
  change awayIntegralMatrixResidue p hp n hn hnp
    (awayPrincipalThreeIntegralMatrixHom p hp
      (originalPrincipalThreeUnsignedSwapPoint p hp hp5 g)) = _
  rw [originalPrincipalThreeUnsignedSwapPoint_matrix, awayIntegralUnsignedSwapConjugate_residue]

theorem originalPrincipalThreeUnsignedSwapConjugate_index_inverse
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp 3) :
    (awayPrincipalThreeOriginalIndexResidue p hp hp5 i
      (originalPrincipalThreeUnsignedSwapConjugate p hp hp5 g)⁻¹).val =
    unsignedSwapConjugate (ZMod i.val.val)
      (awayPrincipalThreeOriginalIndexResidue p hp hp5 i g⁻¹).val := by
  rw [← map_inv (originalPrincipalThreeUnsignedSwapConjugate p hp hp5)]
  exact originalPrincipalThreeUnsignedSwapConjugate_residue p hp hp5 i.val.val
    (by have := i.val.two_le; omega)
    (originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 i.val) g⁻¹

end VasiuICM
#print axioms VasiuICM.originalPrincipalThreeUnsignedSwapConjugate
#print axioms VasiuICM.originalPrincipalThreeUnsignedSwapConjugate_matrix
#print axioms VasiuICM.originalPrincipalThreeUnsignedSwapConjugate_index_inverse
