import RequestProject.Vasiu.PeriodNativeFiniteMarkedSourceComparison
import RequestProject.Vasiu.AwayPeriodPositiveSourceNormalization

/-! Unconditional original positive native higher comparison for arbitrary
integral away-adelic source marking. The SAME produced E/G/k' normalize the
source, the actual higher quotient, BOTH target labels and kD=ZDk'. No final
marking, kernel, or quotient comparison premise is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodWeierstrass StandardModularFullLevelReduction StandardModularRationalHodgeStabilizer
open WeierstrassCubic GeneralLinearTwoAwayFromPCompactness IntegralMatrixReduction
local instance awayPositiveNativeHigherElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

theorem exists_awayPeriodPositiveNativeHigherComparison
    (p : ℕ) (hp : p.Prime) (J : HodgeDomain)
    (d N : ℕ) [NeZero d] [NeZero N] (hd : 0<d) (hN : 0<N) (hd2 : 2≤d)
    (hu : IsUnit ((d*(3*N):ℕ):ℂ)) (hprod : Nat.Coprime (d*(3*N)) p)
    (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp)) :
    let C := awayIntegralMatrixResidue p hp (d*(3*N))
      (Nat.ne_of_gt (Nat.mul_pos hd (Nat.mul_pos (by decide) hN))) hprod k
    let D := Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
      (positiveRationalDiagonalUnit d hd)
    ∃ E : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      let z := Matrix.SpecialLinearGroup.toGL E
      let K := rationalConjugateHodgePoint (integralMatrixPoint z⁻¹) J
      ∃ G : Grp.mk (projectiveCommGroupScheme (model J)).overObj ≅
        Grp.mk (projectiveCommGroupScheme (model K)).overObj,
      ∃ k' : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp),
      ∃ T : Grp.mk (periodMatrixHigherGroup J d N hd hN hd2 hu C).overObj ≅
        Grp.mk (projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge K d hd))).overObj,
        k.val*D = (Matrix.GeneralLinearGroup.map (Int.castRingHom (RationalAwayFromPAdeleRing p hp)) z)*D*k'.val ∧
        (periodMatrixHigherHom J d N hd hN hd2 hu C).left ≫ T.hom.hom.hom.left =
          G.hom.hom.hom.left ≫ (positiveDiagonalNativePeriodMorphism K d hd).hom ∧
        (periodMatrixHigherOutputFirst J d N hd hN hd2 hu C).val ≫ T.hom.hom.hom.left =
          (affinePointToSection (model (positiveDiagonalPeriodHodge K d hd))
            (periodLevelMatrixPoint (positiveDiagonalPeriodHodge K d hd) (3*N) (Nat.mul_pos (by decide) hN)
              (awayIntegralMatrixResidue p hp (3*N) (Nat.ne_of_gt (Nat.mul_pos (by decide) hN))
                (Nat.coprime_mul_iff_left.mp hprod).2 k') (1,0))).val ∧
        (periodMatrixHigherOutputSecond J d N hd hN hd2 hu C).val ≫ T.hom.hom.hom.left =
          (affinePointToSection (model (positiveDiagonalPeriodHodge K d hd))
            (periodLevelMatrixPoint (positiveDiagonalPeriodHodge K d hd) (3*N) (Nat.mul_pos (by decide) hN)
              (awayIntegralMatrixResidue p hp (3*N) (Nat.ne_of_gt (Nat.mul_pos (by decide) hN))
                (Nat.coprime_mul_iff_left.mp hprod).2 k') (0,1))).val := by
  let C := awayIntegralMatrixResidue p hp (d*(3*N))
    (Nat.ne_of_gt (Nat.mul_pos hd (Nat.mul_pos (by decide) hN))) hprod k
  let u := Matrix.GeneralLinearGroup.det C
  obtain ⟨E,G,k',hk',hres,hpoint⟩ := exists_awayPeriodPositiveSourceNormalization
    p hp J d (3*N) hd (Nat.mul_pos (by decide) hN) hprod k
  let z := Matrix.SpecialLinearGroup.toGL E
  let K := rationalConjugateHodgePoint (integralMatrixPoint z⁻¹) J
  obtain ⟨T,hT,hF,hS⟩ := exists_periodNativeFiniteMarkedSourceComparison
    J K d N hd hN hd2 hu C u G hpoint
  refine ⟨E,G,k',T,hk',hT,?_,?_⟩
  · rw [hres]
    exact hF
  · rw [hres]
    exact hS
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_awayPeriodPositiveNativeHigherComparison
