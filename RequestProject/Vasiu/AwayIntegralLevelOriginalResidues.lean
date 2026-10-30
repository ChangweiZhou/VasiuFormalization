import RequestProject.Vasiu.AwayIntegralMatrixResidue
import RequestProject.Vasiu.ModularCoordinateUnitIndexConverse
import RequestProject.Vasiu.OriginalThreeDivisibleDrinfeldLevels

/-! Finite residues of the ORIGINAL represented away-integral GL2 subgroup.
The carrier is the existing integral level of affine-group points, not a new
matrix surrogate or a principal-three kernel. -/
noncomputable section
namespace VasiuICM
open GeneralLinearCoordinate ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime)

def awayIntegralLevelMatrixHom :
    generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp) →*
      generalLinearTwoAwayFromPMatrixIntegralSubgroup (q := p) (hq := hp) where
  toFun g := ⟨affineGroupPointsMulEquiv (Fin 2) ℚ g.val, g.property⟩
  map_one' := Subtype.ext (map_one (affineGroupPointsMulEquiv (Fin 2) ℚ))
  map_mul' g h := Subtype.ext (map_mul (affineGroupPointsMulEquiv (Fin 2) ℚ) g.val h.val)

theorem awayIntegralLevelMatrixHom_injective :
    Function.Injective (awayIntegralLevelMatrixHom p hp) := by
  intro g h he
  apply Subtype.ext
  apply (affineGroupPointsMulEquiv (Fin 2) ℚ).injective
  exact congrArg Subtype.val he

def awayIntegralLevelOriginalIndexResidue (hp5 : 5 ≤ p)
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp) →*
      Matrix.GeneralLinearGroup (Fin 2) (ZMod i.val.val) :=
  (awayIntegralMatrixResidue p hp i.val.val (by have := i.val.two_le; omega)
    (originalArithmeticUnitDrinfeldLevel_coprime p hp hp5 i.val)).comp
    (awayIntegralLevelMatrixHom p hp)

theorem awayIntegralLevelOriginalIndexResidue_compatible (hp5 : 5 ≤ p)
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp))
    {i j : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)} (h : i ≤ j) :
    Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod i.val.val))
      (awayIntegralLevelOriginalIndexResidue p hp hp5 j g) =
      awayIntegralLevelOriginalIndexResidue p hp hp5 i g :=
  awayIntegralMatrixResidue_reduce p hp i.val.val j.val.val _ _ _ _ h
    (awayIntegralLevelMatrixHom p hp g)

@[simp] theorem awayIntegralLevelOriginalIndexResidue_one (hp5 : 5 ≤ p)
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    awayIntegralLevelOriginalIndexResidue p hp hp5 i 1 = 1 := map_one _

theorem awayIntegralLevelOriginalIndexResidue_mul (hp5 : 5 ≤ p)
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (g h : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp)) :
    awayIntegralLevelOriginalIndexResidue p hp hp5 i (g*h) =
      awayIntegralLevelOriginalIndexResidue p hp hp5 i g *
      awayIntegralLevelOriginalIndexResidue p hp hp5 i h := map_mul _ g h

@[simp] theorem awayIntegralLevelOriginalIndexResidue_inv (hp5 : 5 ≤ p)
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (g : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp)) :
    awayIntegralLevelOriginalIndexResidue p hp hp5 i g⁻¹ =
      (awayIntegralLevelOriginalIndexResidue p hp hp5 i g)⁻¹ := map_inv _ g

theorem awayIntegralLevelOriginalIndexResidue_inverse_mul (hp5 : 5 ≤ p)
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))
    (g h : generalLinearTwoAwayFromPIntegralLevel (q := p) (hq := hp)) :
    awayIntegralLevelOriginalIndexResidue p hp hp5 i (g*h)⁻¹ =
      awayIntegralLevelOriginalIndexResidue p hp hp5 i h⁻¹ *
      awayIntegralLevelOriginalIndexResidue p hp hp5 i g⁻¹ := by
  rw [mul_inv_rev, map_mul]

end VasiuICM
#print axioms VasiuICM.awayIntegralLevelMatrixHom
#print axioms VasiuICM.awayIntegralLevelOriginalIndexResidue
#print axioms VasiuICM.awayIntegralLevelOriginalIndexResidue_compatible
#print axioms VasiuICM.awayIntegralLevelOriginalIndexResidue_inverse_mul
