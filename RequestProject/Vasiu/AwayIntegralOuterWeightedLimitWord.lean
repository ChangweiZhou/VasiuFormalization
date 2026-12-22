import RequestProject.Vasiu.AwayIntegralOuterScalarDeterminantBalance
import RequestProject.Vasiu.AwayIntegralOuterScalarBalancedLimitWord
import RequestProject.Vasiu.ModularPrimeUnitDrinfeldIndex

/-! The total rational weighted relation alone, with
positive prime-to-p scalar weights and prime-to-p degrees, identifies the
actual five-factor original limit words. Balance and coordinate units are
produced; common doubling ensures both geometric padding bounds. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree
variable (p : ℕ) (hp : p.Prime) (hp5 : 5≤p)
variable (b e d b' e' d' : ℕ)
variable (hb : 0<b) (he : 2≤e) (hd : 2≤d)
variable (hb' : 0<b') (he' : 2≤e') (hd' : 2≤d')
variable (hbp : Nat.Coprime b p) (hep : Nat.Coprime e p) (hdp : Nat.Coprime d p)
variable (hbp' : Nat.Coprime b' p) (hep' : Nat.Coprime e' p) (hdp' : Nat.Coprime d' p)
variable (a g c a' g' c' : generalLinearTwoAwayFromPIntegralLevel (q:=p) (hq:=hp))
variable (hW : (b:RationalAwayFromPAdeleRing p hp) •
    ((awayIntegralLevelMatrixHom p hp a⁻¹).val.val * weightedDiagonalTwo e *
      (awayIntegralLevelMatrixHom p hp g⁻¹).val.val * weightedDiagonalTwo d *
      (awayIntegralLevelMatrixHom p hp c⁻¹).val.val) =
  (b':RationalAwayFromPAdeleRing p hp) •
    ((awayIntegralLevelMatrixHom p hp a'⁻¹).val.val * weightedDiagonalTwo e' *
      (awayIntegralLevelMatrixHom p hp g'⁻¹).val.val * weightedDiagonalTwo d' *
      (awayIntegralLevelMatrixHom p hp c'⁻¹).val.val))

include hb he hd hb' he' hd' hbp hep hdp hbp' hep' hdp' hW in
 theorem awayIntegralOriginal_outerScalar_balance :
    b*b*(e*d)=b'*b'*(e'*d') := by
  have hLift := awayIntegralMatrixLift_outerScalarWeighted p hp b e d b' e' d'
    (awayIntegralLevelMatrixHom p hp a⁻¹) (awayIntegralLevelMatrixHom p hp g⁻¹)
    (awayIntegralLevelMatrixHom p hp c⁻¹) (awayIntegralLevelMatrixHom p hp a'⁻¹)
    (awayIntegralLevelMatrixHom p hp g'⁻¹) (awayIntegralLevelMatrixHom p hp c'⁻¹) hW
  exact awayIntegralProduct_outerScalar_balance p hp b e d b' e' d'
    hb (by omega) (by omega) hb' (by omega) (by omega) hbp hep hdp hbp' hep' hdp'
    (awayIntegralMatrixLift p hp (awayIntegralLevelMatrixHom p hp a⁻¹))
    (awayIntegralMatrixLift p hp (awayIntegralLevelMatrixHom p hp g⁻¹))
    (awayIntegralMatrixLift p hp (awayIntegralLevelMatrixHom p hp c⁻¹))
    (awayIntegralMatrixLift p hp (awayIntegralLevelMatrixHom p hp a'⁻¹))
    (awayIntegralMatrixLift p hp (awayIntegralLevelMatrixHom p hp g'⁻¹))
    (awayIntegralMatrixLift p hp (awayIntegralLevelMatrixHom p hp c'⁻¹)) hLift

include hp5 hb hb' hbp hbp' hW in
 theorem awayIntegralOuterWeighted_limitWord_eq :
    (awayIntegralLevelOriginalLimitMap p hp hp5 a ≫
      originalCyclicOutgoingLimitMap ((basePrime p hp).localRing) e he
        (modularCoordinate_natCast_isUnit_of_coprime p hp e hep) ≫
      awayIntegralLevelOriginalLimitMap p hp hp5 g ≫
      originalCyclicOutgoingLimitMap ((basePrime p hp).localRing) d hd
        (modularCoordinate_natCast_isUnit_of_coprime p hp d hdp) ≫
      awayIntegralLevelOriginalLimitMap p hp hp5 c) =
    (awayIntegralLevelOriginalLimitMap p hp hp5 a' ≫
      originalCyclicOutgoingLimitMap ((basePrime p hp).localRing) e' he'
        (modularCoordinate_natCast_isUnit_of_coprime p hp e' hep') ≫
      awayIntegralLevelOriginalLimitMap p hp hp5 g' ≫
      originalCyclicOutgoingLimitMap ((basePrime p hp).localRing) d' hd'
        (modularCoordinate_natCast_isUnit_of_coprime p hp d' hdp') ≫
      awayIntegralLevelOriginalLimitMap p hp hp5 c') := by
  have hbal := awayIntegralOriginal_outerScalar_balance p hp b e d b' e' d'
    hb he hd hb' he' hd' hbp hep hdp hbp' hep' hdp' a g c a' g' c' hW
  have h2p : Nat.Coprime 2 p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hp2
    have hle := Nat.le_of_dvd (by decide : 0<2) hp2
    omega
  have hB : 2≤2*b := by omega
  have hB' : 2≤2*b' := by omega
  have hBp : Nat.Coprime (2*b) p := h2p.mul_left hbp
  have hbalanced : (2*b)*(2*b)*(e*d)=(2*b')*(2*b')*(e'*d') := by
    calc
      _ = 4*(b*b*(e*d)) := by ring
      _ = 4*(b'*b'*(e'*d')) := congrArg (fun n : ℕ => 4*n) hbal
      _ = _ := by ring
  have hscaled : ((2*b:ℕ):RationalAwayFromPAdeleRing p hp) •
      ((awayIntegralLevelMatrixHom p hp a⁻¹).val.val * weightedDiagonalTwo e *
        (awayIntegralLevelMatrixHom p hp g⁻¹).val.val * weightedDiagonalTwo d *
        (awayIntegralLevelMatrixHom p hp c⁻¹).val.val) =
    ((2*b':ℕ):RationalAwayFromPAdeleRing p hp) •
      ((awayIntegralLevelMatrixHom p hp a'⁻¹).val.val * weightedDiagonalTwo e' *
        (awayIntegralLevelMatrixHom p hp g'⁻¹).val.val * weightedDiagonalTwo d' *
        (awayIntegralLevelMatrixHom p hp c'⁻¹).val.val) := by
    simpa only [smul_smul, Nat.cast_mul] using!
      congrArg (fun M : Matrix (Fin 2) (Fin 2) (RationalAwayFromPAdeleRing p hp) =>
        (2:RationalAwayFromPAdeleRing p hp) • M) hW
  exact awayIntegralOuterScalarBalanced_limitWord_eq p hp hp5 e d (2*b) e' d' (2*b')
    he hd hB he' hd' hB'
    (modularCoordinate_natCast_isUnit_of_coprime p hp e hep)
    (modularCoordinate_natCast_isUnit_of_coprime p hp d hdp)
    (modularCoordinate_natCast_isUnit_of_coprime p hp (2*b) hBp)
    (modularCoordinate_natCast_isUnit_of_coprime p hp e' hep')
    (modularCoordinate_natCast_isUnit_of_coprime p hp d' hdp')
    hbalanced a g c a' g' c' hscaled

end VasiuICM
#print axioms VasiuICM.awayIntegralOriginal_outerScalar_balance
#print axioms VasiuICM.awayIntegralOuterWeighted_limitWord_eq
