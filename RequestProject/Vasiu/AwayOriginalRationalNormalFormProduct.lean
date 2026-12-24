import RequestProject.Vasiu.AwayOriginalRationalNormalFormIndependence

/-! Multiplication for arbitrary original inverse normal
forms is proved from their literal ordered matrix identities, not assumed
from choice-independence. Scheme composition is contravariant. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime)
variable (g h : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp))
variable (tg : AwayOriginalRationalNormalFormData p hp g)
variable (th : AwayOriginalRationalNormalFormData p hp h)
variable (tgh : AwayOriginalRationalNormalFormData p hp (g*h))

/-- The matrix of candidate(h) followed by candidate(g), with the genuine
middle integral factor L_g*U_h. -/
theorem awayOriginalRationalNormalForm_product_inverseMatrix :
    algebraMap ℚ (RationalAwayFromPAdeleRing p hp)
      (((th.a*tg.a:ℕ):ℚ)/((th.b*tg.b:ℕ):ℚ)) •
      awayIntegralOuterInverseMatrix p hp th.d tg.d th.L (tg.L*th.U) tg.U =
        ((g*h)⁻¹).val := by
  have hh := congrArg₂ (fun X Y : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp) => X*Y)
    (awayOriginalRationalNormalForm_inverseMatrix p hp h th)
    (awayOriginalRationalNormalForm_inverseMatrix p hp g tg)
  try dsimp only at hh
  rw [orderedMatrix_rationalScalar_mul] at hh
  have hrat : ((th.a:ℚ)/(th.b:ℚ))*((tg.a:ℚ)/(tg.b:ℚ)) =
      (((th.a*tg.a:ℕ):ℚ)/((th.b*tg.b:ℕ):ℚ)) := by
    push_cast
    exact div_mul_div_comm _ _ _ _
  rw [hrat] at hh
  simpa only [awayIntegralOuterInverseMatrix, mul_inv_rev, map_mul,
    Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc] using hh

variable (hp5 : 5≤p)

theorem awayOriginalRationalNormalForm_schemeCandidate_product :
    AwayOriginalRationalNormalFormData.schemeCandidate p hp h hp5 th ≫
      AwayOriginalRationalNormalFormData.schemeCandidate p hp g hp5 tg =
    AwayOriginalRationalNormalFormData.schemeCandidate p hp (g*h) hp5 tgh := by
  have hrat := (awayOriginalRationalNormalForm_product_inverseMatrix p hp g h tg th).trans
    (awayOriginalRationalNormalForm_inverseMatrix p hp (g*h) tgh).symm
  have hclear := positiveRationalMatrixScalarClearing (th.a*tg.a) (th.b*tg.b)
    tgh.a tgh.b (Nat.mul_pos th.b_pos tg.b_pos) tgh.b_pos _ _ hrat
  have hweighted : (((th.a*tg.a)*tgh.b:ℕ):RationalAwayFromPAdeleRing p hp) •
      awayIntegralOuterInverseMatrix p hp th.d tg.d th.L (tg.L*th.U) tg.U =
    ((tgh.a*(th.b*tg.b):ℕ):RationalAwayFromPAdeleRing p hp) •
      awayIntegralOuterInverseMatrix p hp tgh.d 1 tgh.L 1 tgh.U := by
    simpa only [awayIntegralOuterInverseMatrix_single, Nat.cast_mul] using! hclear
  have hwords := awayIntegralPositiveOuterWord_comparison p hp hp5
    ((th.a*tg.a)*tgh.b) th.d tg.d (tgh.a*(th.b*tg.b)) tgh.d 1
    (Nat.mul_pos (Nat.mul_pos th.a_pos tg.a_pos) tgh.b_pos) th.d_pos tg.d_pos
    (Nat.mul_pos tgh.a_pos (Nat.mul_pos th.b_pos tg.b_pos)) tgh.d_pos (by decide)
    ((th.a_coprime.mul_left tg.a_coprime).mul_left tgh.b_coprime) th.d_coprime tg.d_coprime
    (tgh.a_coprime.mul_left (th.b_coprime.mul_left tg.b_coprime)) tgh.d_coprime (Nat.coprime_one_left p)
    th.L (tg.L*th.U) tg.U tgh.L 1 tgh.U hweighted
  have hproductWord :
      awayIntegralPositiveOuterWord p hp hp5 th.d tg.d th.d_pos tg.d_pos th.d_coprime tg.d_coprime
        th.L (tg.L*th.U) tg.U =
      AwayOriginalRationalNormalFormData.schemeCandidate p hp h hp5 th ≫
        AwayOriginalRationalNormalFormData.schemeCandidate p hp g hp5 tg := by
    simp only [awayIntegralPositiveOuterWord, AwayOriginalRationalNormalFormData.schemeCandidate,
      AwayOriginalRationalNormalFormData.positiveDegree, awayPrimePositiveDegree,
      awayIntegralLevelOriginalLimitMap_mul, Category.assoc]
  exact hproductWord.symm.trans
    (hwords.trans (awayOriginalRationalNormalForm_singleWord p hp hp5 (g*h) tgh))

/-- Native Aut multiplication reverses the underlying displayed scheme maps. -/
theorem awayOriginalRationalNormalForm_autCandidate_product :
    AwayOriginalRationalNormalFormData.autCandidate p hp (g*h) hp5 tgh =
      AwayOriginalRationalNormalFormData.autCandidate p hp g hp5 tg *
        AwayOriginalRationalNormalFormData.autCandidate p hp h hp5 th := by
  apply Aut.ext
  apply Iso.ext
  apply Over.OverMorphism.ext
  change (AwayOriginalRationalNormalFormData.autCandidate p hp (g*h) hp5 tgh).asIso.hom.left =
    (AwayOriginalRationalNormalFormData.autCandidate p hp h hp5 th).asIso.hom.left ≫
      (AwayOriginalRationalNormalFormData.autCandidate p hp g hp5 tg).asIso.hom.left
  rw [AwayOriginalRationalNormalFormData.autCandidate_hom,
    AwayOriginalRationalNormalFormData.autCandidate_hom,
    AwayOriginalRationalNormalFormData.autCandidate_hom]
  exact (awayOriginalRationalNormalForm_schemeCandidate_product p hp g h tg th tgh hp5).symm

end VasiuICM
#print axioms VasiuICM.awayOriginalRationalNormalForm_product_inverseMatrix
#print axioms VasiuICM.awayOriginalRationalNormalForm_schemeCandidate_product
#print axioms VasiuICM.awayOriginalRationalNormalForm_autCandidate_product
