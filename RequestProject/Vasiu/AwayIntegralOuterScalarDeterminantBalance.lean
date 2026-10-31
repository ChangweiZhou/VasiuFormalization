import RequestProject.Vasiu.RationalAwayPositiveNaturalAssociated
import RequestProject.Vasiu.AwayIntegralOuterScalarWeightedRelation

/-! Determinants of the genuine ordered outer weighted
relation produce scalar balance; the integral matrix determinants are units. -/
noncomputable section
namespace VasiuICM

theorem awayIntegralProduct_outerScalar_balance
    (p : ℕ) (hp : p.Prime) (b e d b' e' d' : ℕ)
    (hb : 0<b) (he : 0<e) (hd : 0<d)
    (hb' : 0<b') (he' : 0<e') (hd' : 0<d')
    (hbp : Nat.Coprime b p) (hep : Nat.Coprime e p) (hdp : Nat.Coprime d p)
    (hbp' : Nat.Coprime b' p) (hep' : Nat.Coprime e' p) (hdp' : Nat.Coprime d' p)
    (P F Q P' F' Q' : Matrix.GeneralLinearGroup (Fin 2) (RationalAwayFromPIntegralProduct p))
    (h : (b:RationalAwayFromPIntegralProduct p) •
        (P.val*weightedDiagonalTwo e*F.val*weightedDiagonalTwo d*Q.val) =
      (b':RationalAwayFromPIntegralProduct p) •
        (P'.val*weightedDiagonalTwo e'*F'.val*weightedDiagonalTwo d'*Q'.val)) :
    b*b*(e*d)=b'*b'*(e'*d') := by
  let u := Matrix.GeneralLinearGroup.det P * Matrix.GeneralLinearGroup.det F * Matrix.GeneralLinearGroup.det Q
  let v := Matrix.GeneralLinearGroup.det P' * Matrix.GeneralLinearGroup.det F' * Matrix.GeneralLinearGroup.det Q'
  have hdiag (a : ℕ) : Matrix.det (weightedDiagonalTwo a : Matrix (Fin 2) (Fin 2) (RationalAwayFromPIntegralProduct p)) = (a:RationalAwayFromPIntegralProduct p) := by
    simp [weightedDiagonalTwo, Matrix.det_fin_two]
  apply rationalAway_positive_nat_associated_eq p hp (b*b*(e*d)) (b'*b'*(e'*d'))
    (Nat.mul_pos (Nat.mul_pos hb hb) (Nat.mul_pos he hd))
    (Nat.mul_pos (Nat.mul_pos hb' hb') (Nat.mul_pos he' hd'))
    ((hbp.mul_left hbp).mul_left (hep.mul_left hdp))
    ((hbp'.mul_left hbp').mul_left (hep'.mul_left hdp')) u v
  calc
    ((b*b*(e*d):ℕ):RationalAwayFromPIntegralProduct p) * (u:RationalAwayFromPIntegralProduct p) =
        Matrix.det ((b:RationalAwayFromPIntegralProduct p) •
          (P.val*weightedDiagonalTwo e*F.val*weightedDiagonalTwo d*Q.val)) := by
      simp only [u, Units.val_mul, Matrix.GeneralLinearGroup.val_det_apply,
        Matrix.det_smul, Matrix.det_mul, hdiag, Fintype.card_fin, Nat.cast_mul]
      ring
    _ = Matrix.det ((b':RationalAwayFromPIntegralProduct p) •
          (P'.val*weightedDiagonalTwo e'*F'.val*weightedDiagonalTwo d'*Q'.val)) := congrArg Matrix.det h
    _ = ((b'*b'*(e'*d'):ℕ):RationalAwayFromPIntegralProduct p) * (v:RationalAwayFromPIntegralProduct p) := by
      simp only [v, Units.val_mul, Matrix.GeneralLinearGroup.val_det_apply,
        Matrix.det_smul, Matrix.det_mul, hdiag, Fintype.card_fin, Nat.cast_mul]
      ring

end VasiuICM
#print axioms VasiuICM.awayIntegralProduct_outerScalar_balance
