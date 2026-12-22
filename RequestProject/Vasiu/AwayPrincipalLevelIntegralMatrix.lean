import RequestProject.Vasiu.AwayIntegralMatrixImage

/-! Literal matrix realization of the ORIGINAL represented K^p(N), for arbitrary N. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace VasiuICM
open GeneralLinearCoordinate
variable (p : ℕ) (hp : p.Prime) (N : ℕ)

def awayPrincipalLevelIntegralMatrixHom : generalLinearTwoAwayFromPPrincipalLevel p hp N →*
    generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp) where
  toFun g := ⟨affineGroupPointsMulEquiv (Fin 2) ℚ g.val,g.property.1⟩
  map_one' := Subtype.ext (map_one (affineGroupPointsMulEquiv (Fin 2) ℚ))
  map_mul' g h := Subtype.ext (map_mul (affineGroupPointsMulEquiv (Fin 2) ℚ) g.val h.val)

theorem awayPrincipalLevelIntegralMatrixHom_congruent
    (g : generalLinearTwoAwayFromPPrincipalLevel p hp N) :
    generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N
      (awayPrincipalLevelIntegralMatrixHom p hp N g).val := g.property.2

def awayIntegralMatrixPrincipalLevelPoint
    (g : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp))
    (hg : generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N g.val) :
    generalLinearTwoAwayFromPPrincipalLevel p hp N :=
  ⟨(affineGroupPointsMulEquiv (Fin 2) ℚ).symm g.val,by
    change generalLinearTwoAwayFromPMatrixIntegral
        ((affineGroupPointsMulEquiv (Fin 2) ℚ) ((affineGroupPointsMulEquiv (Fin 2) ℚ).symm g.val)) ∧
      generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N
        ((affineGroupPointsMulEquiv (Fin 2) ℚ) ((affineGroupPointsMulEquiv (Fin 2) ℚ).symm g.val))
    rw [MulEquiv.apply_symm_apply]
    exact ⟨g.property,hg⟩⟩

theorem awayIntegralMatrixPrincipalLevelPoint_matrix
    (g : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp))
    (hg : generalLinearTwoAwayFromPMatrixPrincipalCongruent p hp N g.val) :
    awayPrincipalLevelIntegralMatrixHom p hp N (awayIntegralMatrixPrincipalLevelPoint p hp N g hg) = g := by
  apply Subtype.ext
  exact (affineGroupPointsMulEquiv (Fin 2) ℚ).apply_symm_apply g.val

end VasiuICM
#print axioms VasiuICM.awayPrincipalLevelIntegralMatrixHom
#print axioms VasiuICM.awayIntegralMatrixPrincipalLevelPoint_matrix
