import RequestProject.Vasiu.AwayOriginalRationalNormalFormProduct

/-! Package the independently proved normal-form identity
and multiplication laws as an actual action on the unchanged original limit
over its original ground. This file's domain is the existing matrix group;
transport to the existing represented group is a separate named bridge. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime)

def awayOriginalRationalNormalForm_one :
    AwayOriginalRationalNormalFormData p hp
      (1 : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp)) where
  a := 1
  b := 1
  d := 1
  a_pos := by decide
  b_pos := by decide
  d_pos := by decide
  a_coprime := Nat.coprime_one_left p
  b_coprime := Nat.coprime_one_left p
  d_coprime := Nat.coprime_one_left p
  L := 1
  U := 1
  factorization := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

variable (hp5 : 5≤p)

theorem awayOriginalRationalNormalForm_one_autCandidate :
    AwayOriginalRationalNormalFormData.autCandidate p hp 1 hp5
      (awayOriginalRationalNormalForm_one p hp) = 1 := by
  change awayIntegralLevelOriginalLimitAction p hp hp5 1 *
    originalPositiveDegreeLimitAction ((basePrime p hp).localRing) 1 *
      awayIntegralLevelOriginalLimitAction p hp hp5 1 = 1
  simp only [map_one, mul_one]

def awayOriginalRationalLimitAction :
    GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp) →* awayOriginalLimitGroundAut p hp where
  toFun g := AwayOriginalRationalNormalFormData.autCandidate p hp g hp5
    (awayOriginalRationalNormalFormData_chosen p hp g)
  map_one' := by
    exact (awayOriginalRationalNormalForm_autCandidate_independent p hp hp5 1
      (awayOriginalRationalNormalFormData_chosen p hp 1)
      (awayOriginalRationalNormalForm_one p hp)).trans
      (awayOriginalRationalNormalForm_one_autCandidate p hp hp5)
  map_mul' g h :=
    awayOriginalRationalNormalForm_autCandidate_product p hp g h
      (awayOriginalRationalNormalFormData_chosen p hp g)
      (awayOriginalRationalNormalFormData_chosen p hp h)
      (awayOriginalRationalNormalFormData_chosen p hp (g*h)) hp5

/-- The packaged action can be evaluated with any genuine inverse normal form. -/
theorem awayOriginalRationalLimitAction_of_normalForm
    (g : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp))
    (t : AwayOriginalRationalNormalFormData p hp g) :
    awayOriginalRationalLimitAction p hp hp5 g =
      AwayOriginalRationalNormalFormData.autCandidate p hp g hp5 t :=
  awayOriginalRationalNormalForm_autCandidate_independent p hp hp5 g
    (awayOriginalRationalNormalFormData_chosen p hp g) t

theorem awayOriginalRationalLimitAction_hom
    (g : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp))
    (t : AwayOriginalRationalNormalFormData p hp g) :
    (awayOriginalRationalLimitAction p hp hp5 g).asIso.hom.left =
      AwayOriginalRationalNormalFormData.schemeCandidate p hp g hp5 t := by
  rw [awayOriginalRationalLimitAction_of_normalForm p hp hp5 g t,
    AwayOriginalRationalNormalFormData.autCandidate_hom]

end VasiuICM
#print axioms VasiuICM.awayOriginalRationalNormalForm_one_autCandidate
#print axioms VasiuICM.awayOriginalRationalLimitAction
#print axioms VasiuICM.awayOriginalRationalLimitAction_of_normalForm
