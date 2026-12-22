import RequestProject.Vasiu.AwayIntegralPositiveOuterWordNormalization
import RequestProject.Vasiu.AwayIntegralOuterWeightedLimitWord

/-! Positive-degree original outer words, including degree
one, depend only on their ordered rational matrix up to a positive prime-to-p
scalar. The normalizer produces all higher-degree inputs to the checked
no-balance receiver. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree

theorem awayIntegralPositiveOuterWord_comparison
    (p : ℕ) (hp : p.Prime) (hp5 : 5≤p)
    (b e d b' e' d' : ℕ)
    (hb : 0<b) (he : 0<e) (hd : 0<d)
    (hb' : 0<b') (he' : 0<e') (hd' : 0<d')
    (hbp : Nat.Coprime b p) (hep : Nat.Coprime e p) (hdp : Nat.Coprime d p)
    (hbp' : Nat.Coprime b' p) (hep' : Nat.Coprime e' p) (hdp' : Nat.Coprime d' p)
    (a g c a' g' c' : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp))
    (hW : (b:RationalAwayFromPAdeleRing p hp) • awayIntegralOuterInverseMatrix p hp e d a g c =
      (b':RationalAwayFromPAdeleRing p hp) • awayIntegralOuterInverseMatrix p hp e' d' a' g' c') :
    awayIntegralPositiveOuterWord p hp hp5 e d he hd hep hdp a g c =
      awayIntegralPositiveOuterWord p hp hp5 e' d' he' hd' hep' hdp' a' g' c' := by
  obtain ⟨X⟩ := awayIntegralPositiveOuterWord_normalization_exists p hp hp5 e d he hd hep hdp a g c
  obtain ⟨Y⟩ := awayIntegralPositiveOuterWord_normalization_exists p hp hp5 e' d' he' hd' hep' hdp' a' g' c'
  have hnormalized : ((b*Y.scale:ℕ):RationalAwayFromPAdeleRing p hp) •
      awayIntegralOuterInverseMatrix p hp X.E X.D X.A X.G X.C =
    ((b'*X.scale:ℕ):RationalAwayFromPAdeleRing p hp) •
      awayIntegralOuterInverseMatrix p hp Y.E Y.D Y.A Y.G Y.C := by
    rw [X.matrix_eq, Y.matrix_eq]
    simpa only [smul_smul, Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm] using!
      congrArg (fun M : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp) =>
        ((X.scale:RationalAwayFromPAdeleRing p hp)*(Y.scale:RationalAwayFromPAdeleRing p hp)) • M) hW
  have hwords := awayIntegralOuterWeighted_limitWord_eq p hp hp5
    (b*Y.scale) X.E X.D (b'*X.scale) Y.E Y.D
    (Nat.mul_pos hb Y.scale_pos) X.E_two_le X.D_two_le
    (Nat.mul_pos hb' X.scale_pos) Y.E_two_le Y.D_two_le
    (hbp.mul_left Y.scale_coprime) X.E_coprime X.D_coprime
    (hbp'.mul_left X.scale_coprime) Y.E_coprime Y.D_coprime
    X.A X.G X.C Y.A Y.G Y.C hnormalized
  exact X.word_eq.trans (hwords.trans Y.word_eq.symm)

end VasiuICM
#print axioms VasiuICM.awayIntegralPositiveOuterWord_comparison
