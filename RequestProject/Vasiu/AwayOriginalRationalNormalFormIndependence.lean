import RequestProject.Vasiu.AwayOriginalRationalNormalFormMatrix
import RequestProject.Vasiu.AwayIntegralPositiveOuterWordComparison
import RequestProject.Vasiu.PositiveRationalMatrixScalarClearing

/-! Arbitrary represented inverse normal forms of the SAME
matrix give the same original-ground automorphism. Single-degree words are
embedded literally with middle integral element and second degree equal to one. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree

theorem awayIntegralOuterInverseMatrix_single (p : ℕ) (hp : p.Prime) (d : ℕ)
    (L U : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp)) :
    awayIntegralOuterInverseMatrix p hp d 1 L 1 U =
      (awayIntegralLevelMatrixHom p hp L⁻¹).val.val * weightedDiagonalTwo d *
        (awayIntegralLevelMatrixHom p hp U⁻¹).val.val := by
  have hdiag : (weightedDiagonalTwo 1 : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp))=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [weightedDiagonalTwo]
  simp only [awayIntegralOuterInverseMatrix, inv_one, map_one,
    Subgroup.coe_one, Units.val_one, hdiag, mul_one]

variable (p : ℕ) (hp : p.Prime) (hp5 : 5≤p)
variable (g : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp))
variable (t t' : AwayOriginalRationalNormalFormData p hp g)

theorem awayOriginalRationalNormalForm_singleWord :
    awayIntegralPositiveOuterWord p hp hp5 t.d 1 t.d_pos (by decide)
      t.d_coprime (Nat.coprime_one_left p) t.L 1 t.U =
    AwayOriginalRationalNormalFormData.schemeCandidate p hp g hp5 t := by
  have hOne : awayPrimePositiveDegree p hp 1 (by decide) (Nat.coprime_one_left p)=1 :=
    Subtype.ext rfl
  unfold awayIntegralPositiveOuterWord
  rw [hOne, originalPositiveDegreeLimitMap_one, awayIntegralLevelOriginalLimitMap_one]
  simp only [Category.id_comp, AwayOriginalRationalNormalFormData.schemeCandidate,
    AwayOriginalRationalNormalFormData.positiveDegree, awayPrimePositiveDegree]

theorem awayOriginalRationalNormalForm_schemeCandidate_independent :
    AwayOriginalRationalNormalFormData.schemeCandidate p hp g hp5 t =
      AwayOriginalRationalNormalFormData.schemeCandidate p hp g hp5 t' := by
  have hrat := (awayOriginalRationalNormalForm_inverseMatrix p hp g t).trans
    (awayOriginalRationalNormalForm_inverseMatrix p hp g t').symm
  have hclear := positiveRationalMatrixScalarClearing t.a t.b t'.a t'.b
    t.b_pos t'.b_pos _ _ hrat
  have hweighted : ((t.a*t'.b:ℕ):RationalAwayFromPAdeleRing p hp) •
      awayIntegralOuterInverseMatrix p hp t.d 1 t.L 1 t.U =
    ((t'.a*t.b:ℕ):RationalAwayFromPAdeleRing p hp) •
      awayIntegralOuterInverseMatrix p hp t'.d 1 t'.L 1 t'.U := by
    simpa only [awayIntegralOuterInverseMatrix_single, Nat.cast_mul] using! hclear
  have hwords := awayIntegralPositiveOuterWord_comparison p hp hp5
    (t.a*t'.b) t.d 1 (t'.a*t.b) t'.d 1
    (Nat.mul_pos t.a_pos t'.b_pos) t.d_pos (by decide)
    (Nat.mul_pos t'.a_pos t.b_pos) t'.d_pos (by decide)
    (t.a_coprime.mul_left t'.b_coprime) t.d_coprime (Nat.coprime_one_left p)
    (t'.a_coprime.mul_left t.b_coprime) t'.d_coprime (Nat.coprime_one_left p)
    t.L 1 t.U t'.L 1 t'.U hweighted
  exact (awayOriginalRationalNormalForm_singleWord p hp hp5 g t).symm.trans
    (hwords.trans (awayOriginalRationalNormalForm_singleWord p hp hp5 g t'))

theorem awayOriginalRationalNormalForm_autCandidate_independent :
    AwayOriginalRationalNormalFormData.autCandidate p hp g hp5 t =
      AwayOriginalRationalNormalFormData.autCandidate p hp g hp5 t' := by
  apply Aut.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  rw [AwayOriginalRationalNormalFormData.autCandidate_hom,
    AwayOriginalRationalNormalFormData.autCandidate_hom]
  exact awayOriginalRationalNormalForm_schemeCandidate_independent p hp hp5 g t t'

end VasiuICM
#print axioms VasiuICM.awayIntegralOuterInverseMatrix_single
#print axioms VasiuICM.awayOriginalRationalNormalForm_singleWord
#print axioms VasiuICM.awayOriginalRationalNormalForm_schemeCandidate_independent
#print axioms VasiuICM.awayOriginalRationalNormalForm_autCandidate_independent
