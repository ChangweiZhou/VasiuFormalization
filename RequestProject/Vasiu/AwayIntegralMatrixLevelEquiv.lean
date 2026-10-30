import RequestProject.Vasiu.AwayIntegralLevelOriginalResidues

/-! The original represented integral subgroup and its existing matrix
realization are multiplicatively equivalent, not merely injected. -/
noncomputable section
namespace VasiuICM
open GeneralLinearCoordinate
variable (p : ℕ) (hp : p.Prime)

def awayIntegralMatrixToLevel
    (g : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp)) :
    generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp) := by
  refine ⟨(affineGroupPointsMulEquiv (Fin 2) ℚ).symm g.val,?_⟩
  change generalLinearTwoAwayFromPMatrixIntegral
    ((affineGroupPointsMulEquiv (Fin 2) ℚ)
      ((affineGroupPointsMulEquiv (Fin 2) ℚ).symm g.val))
  rw [MulEquiv.apply_symm_apply]
  exact g.property

@[simp] theorem awayIntegralMatrixToLevel_matrix
    (g : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp)) :
    awayIntegralLevelMatrixHom p hp (awayIntegralMatrixToLevel p hp g) = g := by
  apply Subtype.ext
  exact (affineGroupPointsMulEquiv (Fin 2) ℚ).apply_symm_apply _

def awayIntegralLevelMatrixEquiv :
    generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp) ≃*
      generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp) where
  toFun := awayIntegralLevelMatrixHom p hp
  invFun := awayIntegralMatrixToLevel p hp
  left_inv g := by
    apply awayIntegralLevelMatrixHom_injective p hp
    exact awayIntegralMatrixToLevel_matrix p hp _
  right_inv := awayIntegralMatrixToLevel_matrix p hp
  map_mul' := map_mul (awayIntegralLevelMatrixHom p hp)

end VasiuICM
#print axioms VasiuICM.awayIntegralLevelMatrixEquiv
