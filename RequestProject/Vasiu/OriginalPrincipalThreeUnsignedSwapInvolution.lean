import RequestProject.Vasiu.OriginalPrincipalThreeUnsignedSwapConjugation

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The constructed original principal-three conjugation is involutive,
hence an actual automorphism of the original subgroup. -/
noncomputable section
namespace VasiuICM

theorem unsignedSwapConjugate_involutive (R : Type*) [CommRing R] :
    Function.Involutive (unsignedSwapConjugate R) := by
  intro A
  apply Units.ext
  ext i j
  rw [unsignedSwapConjugate_val_apply, unsignedSwapConjugate_val_apply]
  simp only [Fin.rev_rev]

theorem originalPrincipalThreeUnsignedSwapConjugate_involutive
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Function.Involutive (originalPrincipalThreeUnsignedSwapConjugate p hp hp5) := by
  intro g
  apply awayPrincipalThreeIntegralMatrixHom_injective p hp
  apply Subtype.ext
  rw [originalPrincipalThreeUnsignedSwapConjugate_matrix,
    originalPrincipalThreeUnsignedSwapConjugate_matrix]
  exact unsignedSwapConjugate_involutive _ _

def originalPrincipalThreeUnsignedSwapEquiv
    (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    generalLinearTwoAwayFromPPrincipalLevel p hp 3 ≃*
      generalLinearTwoAwayFromPPrincipalLevel p hp 3 where
  toFun := originalPrincipalThreeUnsignedSwapConjugate p hp hp5
  invFun := originalPrincipalThreeUnsignedSwapConjugate p hp hp5
  left_inv := originalPrincipalThreeUnsignedSwapConjugate_involutive p hp hp5
  right_inv := originalPrincipalThreeUnsignedSwapConjugate_involutive p hp hp5
  map_mul' := map_mul (originalPrincipalThreeUnsignedSwapConjugate p hp hp5)

end VasiuICM
#print axioms VasiuICM.originalPrincipalThreeUnsignedSwapConjugate_involutive
#print axioms VasiuICM.originalPrincipalThreeUnsignedSwapEquiv
