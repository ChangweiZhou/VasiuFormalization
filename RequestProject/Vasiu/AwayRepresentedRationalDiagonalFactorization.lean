import RequestProject.Vasiu.AwayAdelicRationalDiagonalFactorization
import RequestProject.Vasiu.AwayIntegralMatrixLevelEquiv

/-! The actual rational diagonal factorization has integral factors in the
ORIGINAL represented affine group, precisely the carrier of the existing action. -/
noncomputable section
namespace VasiuICM
variable (p : ℕ) (hp : p.Prime)
variable (g : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp))

theorem awayAdelicMatrix_represented_rational_factorization :
    ∃ a b d : ℕ, 0<a ∧ 0<b ∧ 0<d ∧
      Nat.Coprime a p ∧ Nat.Coprime b p ∧ Nat.Coprime d p ∧
      ∃ L U : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp),
        (awayIntegralLevelMatrixHom p hp L).val.val * g.val *
          (awayIntegralLevelMatrixHom p hp U).val.val =
          Matrix.diagonal ![algebraMap ℚ (RationalAwayFromPAdeleRing p hp) ((a:ℚ)/(b:ℚ)),
            (d : RationalAwayFromPAdeleRing p hp) *
              algebraMap ℚ (RationalAwayFromPAdeleRing p hp) ((a:ℚ)/(b:ℚ))] := by
  obtain ⟨a,b,d,ha,hb,hd,hap,hbp,hdp,L,U,h⟩ :=
    awayAdelicMatrix_rational_diagonal_factorization p hp g
  refine ⟨a,b,d,ha,hb,hd,hap,hbp,hdp,awayIntegralMatrixToLevel p hp L,
    awayIntegralMatrixToLevel p hp U,?_⟩
  simpa only [awayIntegralMatrixToLevel_matrix] using! h

end VasiuICM
#print axioms VasiuICM.awayAdelicMatrix_represented_rational_factorization
