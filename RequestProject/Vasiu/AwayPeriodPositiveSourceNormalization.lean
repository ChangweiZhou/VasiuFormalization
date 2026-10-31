import RequestProject.Vasiu.PeriodNativeFiniteDiagonalizationGroup
import RequestProject.Vasiu.AwayIntegralDiagonalConjugation

/-! Exact arbitrary-integral-marking source normalization for a positive
rational diagonal. One produced SL2(Z) lift simultaneously determines the
native source GROUP isomorphism and the actual adelic factorization kD=ZD h'.
The integral h' and its low reduced-unit label are proved, not assumed. This
is NOT yet the final native cyclic-quotient classifier comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open GeneralLinearTwoAwayFromPCompactness IntegralMatrixReduction

def awayIntegralIntegerMatrix (p : ℕ) (hp : p.Prime)
    (z : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp) :=
  awayIntegralMatrixOfProduct p hp
    (Matrix.GeneralLinearGroup.map (Int.castRingHom (RationalAwayFromPIntegralProduct p)) z)

theorem awayIntegralIntegerMatrix_val (p : ℕ) (hp : p.Prime)
    (z : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    (awayIntegralIntegerMatrix p hp z).val =
      Matrix.GeneralLinearGroup.map (Int.castRingHom (RationalAwayFromPAdeleRing p hp)) z := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact map_intCast (integralRingHom (hell:=hp)) (z i j)

theorem awayIntegralIntegerMatrix_residue (p : ℕ) (hp : p.Prime)
    (N : ℕ) (hN : N ≠ 0) (hNp : Nat.Coprime N p)
    (z : Matrix.GeneralLinearGroup (Fin 2) ℤ) :
    awayIntegralMatrixResidue p hp N hN hNp (awayIntegralIntegerMatrix p hp z) =
      Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod N)) z := by
  change Matrix.GeneralLinearGroup.map (rationalAwayIntegralResidue p hp N hN hNp)
    (awayIntegralMatrixLift p hp (awayIntegralMatrixOfProduct p hp
      (Matrix.GeneralLinearGroup.map (Int.castRingHom (RationalAwayFromPIntegralProduct p)) z))) = _
  rw [awayIntegralMatrixLift_ofProduct]
  ext i j
  exact map_intCast (rationalAwayIntegralResidue p hp N hN hNp) (z i j)

namespace StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodWeierstrass StandardModularFullLevelReduction
open StandardModularRationalHodgeStabilizer WeierstrassCubic
local instance awayPositiveSourceNormalizationElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

theorem exists_awayPeriodPositiveSourceNormalization
    (p : ℕ) (hp : p.Prime) (J : HodgeDomain)
    (d m : ℕ) (hd : 0 < d) (hm : 0 < m) (hprod : Nat.Coprime (d*m) p)
    (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp)) :
    let A := awayIntegralMatrixResidue p hp (d*m) (Nat.ne_of_gt (Nat.mul_pos hd hm)) hprod k
    let u := Matrix.GeneralLinearGroup.det A
    let D := Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
      (positiveRationalDiagonalUnit d hd)
    ∃ E : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      let z := Matrix.SpecialLinearGroup.toGL E
      let K := rationalConjugateHodgePoint (integralMatrixPoint z⁻¹) J
      ∃ G : Grp.mk (projectiveCommGroupScheme (model J)).overObj ≅
          Grp.mk (projectiveCommGroupScheme (model K)).overObj,
      ∃ k' : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp),
        k.val*D = (Matrix.GeneralLinearGroup.map (Int.castRingHom (RationalAwayFromPAdeleRing p hp)) z)*D*k'.val ∧
        awayIntegralMatrixResidue p hp m (Nat.ne_of_gt hm) (Nat.coprime_mul_iff_left.mp hprod).2 k' =
          diagonalUnit (Units.map (ZMod.castHom (dvd_mul_left m d) (ZMod m)) u) ∧
        ∀ x : ZMod (d*m)×ZMod (d*m),
          (affinePointToSection (model J) (periodLevelMatrixPoint J (d*m) (Nat.mul_pos hd hm) A x)).val ≫ G.hom.hom.hom.left =
          (affinePointToSection (model K) (periodLevelMatrixPoint K (d*m) (Nat.mul_pos hd hm) (diagonalUnit u) x)).val := by
  let A := awayIntegralMatrixResidue p hp (d*m) (Nat.ne_of_gt (Nat.mul_pos hd hm)) hprod k
  let u := Matrix.GeneralLinearGroup.det A
  let D := Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
    (positiveRationalDiagonalUnit d hd)
  obtain ⟨E,G,hE,hpoint⟩ := exists_periodNativeFiniteDiagonalizationGroup J (d*m) (Nat.mul_pos hd hm) A
  let z := Matrix.SpecialLinearGroup.toGL E
  let Z := awayIntegralIntegerMatrix p hp z
  let h := Z⁻¹*k
  have hdiag : awayIntegralMatrixResidue p hp (d*m) (Nat.ne_of_gt (Nat.mul_pos hd hm)) hprod h = diagonalUnit u := by
    change awayIntegralMatrixResidue p hp (d*m) (Nat.ne_of_gt (Nat.mul_pos hd hm)) hprod (Z⁻¹*k) = _
    rw [map_mul,map_inv,awayIntegralIntegerMatrix_residue]
    change (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod (d*m))) z)⁻¹*A=diagonalUnit u
    calc
      _ = (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod (d*m))) z)⁻¹*
          ((Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod (d*m))) z)*diagonalUnit u) :=
        congrArg (fun B : Matrix.GeneralLinearGroup (Fin 2) (ZMod (d*m)) =>
          (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod (d*m))) z)⁻¹*B) hE.symm
      _ = _ := by group
  obtain ⟨k',hk',hres⟩ := exists_awayIntegral_diagonalConjugate p hp d m hd hm hprod h u hdiag
  refine ⟨E,G,k',?_,hres,hpoint⟩
  change k.val*D = (Matrix.GeneralLinearGroup.map (Int.castRingHom (RationalAwayFromPAdeleRing p hp)) z)*D*k'.val
  rw [hk',← awayIntegralIntegerMatrix_val p hp z]
  change k.val*D=Z.val*D*(D⁻¹*(Z.val⁻¹*k.val)*D)
  group

end StandardModularPeriodUniformization
end VasiuICM
#print axioms VasiuICM.awayIntegralIntegerMatrix_residue
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_awayPeriodPositiveSourceNormalization
