import RequestProject.Vasiu.AwayPrincipalThreeResidueHom

/-! Map an actual integral-product GL2 matrix into the ORIGINAL represented
integral subgroup; the chosen integral lift is exactly the original matrix. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
open GeneralLinearTwoAwayFromPCompactness GeneralLinearCoordinate
variable (p : ℕ) (hp : p.Prime)

def awayIntegralMatrixImage :
    Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPIntegralProduct p) →*
      generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp) where
  toFun M := ⟨Matrix.GeneralLinearGroup.map (integralRingHom (hell := hp)) M,by
    constructor
    · intro i j; exact ⟨M.val i j,rfl⟩
    · intro i j; exact ⟨M.inv i j,rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' M N := Subtype.ext (map_mul _ M N)

theorem awayIntegralMatrixLift_image
    (M : Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPIntegralProduct p)) :
    awayIntegralMatrixLift p hp (awayIntegralMatrixImage p hp M) = M := by
  apply awayIntegralMatrixMap_injective p hp
  rw [awayIntegralMatrixLift_spec]
  rfl

theorem awayIntegralMatrixResidue_image (N : ℕ) (hN : N ≠ 0) (hNp : Nat.Coprime N p)
    (M : Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPIntegralProduct p)) :
    awayIntegralMatrixResidue p hp N hN hNp (awayIntegralMatrixImage p hp M) =
      Matrix.GeneralLinearGroup.map (rationalAwayIntegralResidue p hp N hN hNp) M := by
  change Matrix.GeneralLinearGroup.map (rationalAwayIntegralResidue p hp N hN hNp)
    (awayIntegralMatrixLift p hp (awayIntegralMatrixImage p hp M)) = _
  rw [awayIntegralMatrixLift_image]

def awayIntegralMatrixPrincipalPoint
    (g : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp))
    (hg : generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp 3 g.val) :
    generalLinearTwoAwayFromPPrincipalLevel p hp 3 :=
  ⟨(affineGroupPointsMulEquiv (Fin 2) ℚ).symm g.val,by
    change generalLinearTwoAwayFromPMatrixIntegral
        ((affineGroupPointsMulEquiv (Fin 2) ℚ) ((affineGroupPointsMulEquiv (Fin 2) ℚ).symm g.val)) ∧
      generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp 3
        ((affineGroupPointsMulEquiv (Fin 2) ℚ) ((affineGroupPointsMulEquiv (Fin 2) ℚ).symm g.val))
    rw [MulEquiv.apply_symm_apply]
    exact ⟨g.property,hg⟩⟩

theorem awayIntegralMatrixPrincipalPoint_matrix
    (g : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp))
    (hg : generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp 3 g.val) :
    awayPrincipalThreeIntegralMatrixHom p hp (awayIntegralMatrixPrincipalPoint p hp g hg) = g := by
  apply Subtype.ext
  exact (affineGroupPointsMulEquiv (Fin 2) ℚ).apply_symm_apply g.val

end VasiuICM
#print axioms VasiuICM.awayIntegralMatrixLift_image
#print axioms VasiuICM.awayIntegralMatrixResidue_image
#print axioms VasiuICM.awayIntegralMatrixPrincipalPoint_matrix
