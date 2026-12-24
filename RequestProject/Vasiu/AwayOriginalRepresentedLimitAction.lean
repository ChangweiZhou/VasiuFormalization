import RequestProject.Vasiu.AwayOriginalRationalLimitAction
import RequestProject.Vasiu.AwayIntegralLevelOriginalLimitAction

/-! Algebraic full-group action on the unchanged original
limit, transported to the EXISTING represented affine group. Its restriction
to the original represented integral subgroup agrees with the checked action.
No topological continuity or quotient/source identification is asserted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5≤p)

def awayOriginalRepresentedLimitAction :
    GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp) →*
      awayOriginalLimitGroundAut p hp :=
  (awayOriginalRationalLimitAction p hp hp5).comp
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).toMonoidHom

@[simp] theorem awayOriginalRepresentedLimitAction_apply
    (g : GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :
    awayOriginalRepresentedLimitAction p hp hp5 g =
      awayOriginalRationalLimitAction p hp hp5
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g) := rfl

/-- A genuine inverse normal form for an element of the original integral subgroup. -/
def awayOriginalRationalNormalForm_integral
    (k : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp)) :
    AwayOriginalRationalNormalFormData p hp (awayIntegralLevelMatrixHom p hp k).val where
  a := 1
  b := 1
  d := 1
  a_pos := by decide
  b_pos := by decide
  d_pos := by decide
  a_coprime := Nat.coprime_one_left p
  b_coprime := Nat.coprime_one_left p
  d_coprime := Nat.coprime_one_left p
  L := k
  U := 1
  factorization := by
    simp only [map_one, Subgroup.coe_one, Units.val_one, mul_one, Nat.cast_one,
      div_one, Units.mul_inv, one_mul] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp

theorem awayOriginalRationalNormalForm_integral_autCandidate
    (k : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp)) :
    AwayOriginalRationalNormalFormData.autCandidate p hp
      (awayIntegralLevelMatrixHom p hp k).val hp5
      (awayOriginalRationalNormalForm_integral p hp k) =
      awayIntegralLevelOriginalLimitAction p hp hp5 k := by
  change awayIntegralLevelOriginalLimitAction p hp hp5 1 *
    originalPositiveDegreeLimitAction ((basePrime p hp).localRing) 1 *
      awayIntegralLevelOriginalLimitAction p hp hp5 k = _
  simp only [map_one, one_mul]

theorem awayOriginalRationalLimitAction_integral
    (k : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp)) :
    awayOriginalRationalLimitAction p hp hp5 (awayIntegralLevelMatrixHom p hp k).val =
      awayIntegralLevelOriginalLimitAction p hp hp5 k := by
  rw [awayOriginalRationalLimitAction_of_normalForm p hp hp5
    (awayIntegralLevelMatrixHom p hp k).val (awayOriginalRationalNormalForm_integral p hp k)]
  exact awayOriginalRationalNormalForm_integral_autCandidate p hp hp5 k

theorem awayOriginalRepresentedLimitAction_integral
    (k : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp)) :
    awayOriginalRepresentedLimitAction p hp hp5 k.val =
      awayIntegralLevelOriginalLimitAction p hp hp5 k := by
  change awayOriginalRationalLimitAction p hp hp5 (awayIntegralLevelMatrixHom p hp k).val = _
  exact awayOriginalRationalLimitAction_integral p hp hp5 k

theorem awayOriginalRepresentedLimitAction_integral_hom
    (k : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp)) :
    (awayOriginalRepresentedLimitAction p hp hp5 k.val).asIso.hom.left =
      awayIntegralLevelOriginalLimitMap p hp hp5 k := by
  rw [awayOriginalRepresentedLimitAction_integral,
    awayIntegralLevelOriginalLimitAction_hom]

end VasiuICM
#print axioms VasiuICM.awayOriginalRepresentedLimitAction
#print axioms VasiuICM.awayOriginalRationalNormalForm_integral_autCandidate
#print axioms VasiuICM.awayOriginalRepresentedLimitAction_integral
