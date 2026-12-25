import RequestProject.Vasiu.PeriodStageRingHolomorphic

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-!
# Stage values depend only on the period, and are holomorphic after rational conjugation
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass
open StandardModularHodgePeriod WeierstrassCurve GeneralLinearTwoAwayFromPCompactness
open WeierstrassCubic OriginalMarkedFamily PeriodSeries

/-- Two ring maps out of the level-three ring agreeing on `b` and `c` are equal. -/
theorem levelThree_ringHom_ext {φ ψ : StandardModularFineLevelThreeScheme.CoordinateRing →+* ℂ}
    (hb : φ StandardModularFineLevelThreeScheme.b = ψ StandardModularFineLevelThreeScheme.b)
    (hc : φ StandardModularFineLevelThreeScheme.c = ψ StandardModularFineLevelThreeScheme.c) :
    φ = ψ := by
  have h := coordinateRing_subring_eq_top (φ.eqLocus ψ) (fun q => by
      have := RingHom.ext_rat (φ.comp (algebraMap ℚ _)) (ψ.comp (algebraMap ℚ _))
      exact RingHom.congr_fun this q) hb hc ?_
  · ext a; have : a ∈ φ.eqLocus ψ := h ▸ Subring.mem_top a; exact this
  · let D := algebraMap StandardModularFineLevelThreeScheme.AffineRing
      StandardModularFineLevelThreeScheme.CoordinateRing
      StandardModularFineLevelThreeScheme.denominatorBase
    have hD : φ D = ψ D := affineRing_mem (φ.eqLocus ψ) (fun q => by
      have := RingHom.ext_rat (φ.comp (algebraMap ℚ _)) (ψ.comp (algebraMap ℚ _))
      exact RingHom.congr_fun this q) hb hc _
    have hDI : D * IsLocalization.Away.invSelf
        (S := StandardModularFineLevelThreeScheme.CoordinateRing)
        StandardModularFineLevelThreeScheme.denominatorBase = 1 :=
      IsLocalization.Away.mul_invSelf _
    have h1 := congrArg φ hDI
    have h2 := congrArg ψ hDI
    rw [map_mul, map_one] at h1 h2
    change φ _ = ψ _
    rw [eq_inv_of_mul_eq_one_right h1, eq_inv_of_mul_eq_one_right h2, hD]

/-- **The values at a period point depend only on the period.** -/
theorem stageValue_eq_of_period_eq (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)
    (i : AwayRationalDrinfeldIndex p)
    (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))
    {J J' : HodgeDomain} (h : period J = period J') :
    stageValue p hp h3p i J k = stageValue p hp h3p i J' k := by
  have E := stageValue_explicit p hp h3p i J k
  have E' := stageValue_explicit p hp h3p i J' k
  rw [← h] at E'
  have hphi : (residualPeriodClassifyingMap J
        (awayIntegralMatrixResidue p hp 3 (by decide) h3p k) :
          StandardModularFineLevelThreeScheme.CoordinateRing →+* ℂ) =
      residualPeriodClassifyingMap J' (awayIntegralMatrixResidue p hp 3 (by decide) h3p k) := by
    apply levelThree_ringHom_ext
    · have a := E.2.2.2.1; have b := E'.2.2.2.1
      have c := E.2.2.1; have d := E'.2.2.1
      rw [map_add] at a b
      change (residualPeriodClassifyingMap J _) _ = (residualPeriodClassifyingMap J' _) _
      have := a.trans b.symm
      rw [c, d] at this
      exact add_right_cancel this
    · exact E.2.2.1.trans E'.2.2.1.symm
  have hS := StandardModularUniversalProjectiveCurve.OriginalPrescribedDrinfeldAlgebra.subring_eq_top _
    ((stageValue p hp h3p i J k).eqLocus (stageValue p hp h3p i J' k))
    (fun a => by
      change stageValue p hp h3p i J k _ = stageValue p hp h3p i J' k _
      rw [E.2.2.2.2.1, E'.2.2.2.2.1]
      exact RingHom.congr_fun hphi a)
    (E.2.2.2.2.2.1.trans E'.2.2.2.2.2.1.symm)
    (E.2.2.2.2.2.2.1.trans E'.2.2.2.2.2.2.1.symm)
    (E.2.2.2.2.2.2.2.1.trans E'.2.2.2.2.2.2.2.1.symm)
    (E.2.2.2.2.2.2.2.2.trans E'.2.2.2.2.2.2.2.2.symm)
  ext f
  have : f ∈ (stageValue p hp h3p i J k).eqLocus (stageValue p hp h3p i J' k) :=
    hS ▸ Subring.mem_top f
  exact this

/-- The real Möbius map of a rational matrix on periods. -/
def periodMobius (q : RationalGL2) (z : ℂ) : ℂ :=
  (((rationalToRealGL2 q : HodgeMatrix) 0 0 : ℂ) * z - ((rationalToRealGL2 q : HodgeMatrix) 0 1 : ℂ)) /
    (((rationalToRealGL2 q : HodgeMatrix) 1 1 : ℂ) - ((rationalToRealGL2 q : HodgeMatrix) 1 0 : ℂ) * z)

theorem periodMobius_den_ne_zero (q : RationalGL2) {z : ℂ} (hz : z ∈ nonreal) :
    ((rationalToRealGL2 q : HodgeMatrix) 1 1 : ℂ) - ((rationalToRealGL2 q : HodgeMatrix) 1 0 : ℂ) * z
      ≠ 0 := by
  set M : HodgeMatrix := (rationalToRealGL2 q : HodgeMatrix)
  have hdet : M.det ≠ 0 := (Matrix.GeneralLinearGroup.det (rationalToRealGL2 q)).ne_zero
  rw [Matrix.det_fin_two] at hdet
  intro h0
  have him := congrArg Complex.im h0
  have hre := congrArg Complex.re h0
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_mul,
    add_zero, zero_sub, Complex.zero_im, Complex.sub_re, Complex.mul_re, sub_zero,
    Complex.zero_re] at him hre
  have hz' : z.im ≠ 0 := hz
  have hc : M 1 0 = 0 := by
    have : M 1 0 * z.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hz'
  rw [hc, zero_mul, sub_zero] at hre
  apply hdet; rw [hre, hc]; ring

theorem differentiableOn_periodMobius (q : RationalGL2) :
    DifferentiableOn ℂ (periodMobius q) nonreal :=
  ((differentiableOn_id.const_mul _).sub (differentiableOn_const _)).div
    ((differentiableOn_const _).sub (differentiableOn_id.const_mul _))
    (fun _ hz => periodMobius_den_ne_zero q hz)

theorem period_rationalConjugate_periodPoint (q : RationalGL2) {z : ℂ} (hz : z ∈ nonreal) :
    period (rationalConjugateHodgePoint q (periodPoint z)) = periodMobius q z := by
  rw [period_rational_conjugation, period_periodPoint hz]; rfl

/-- **Holomorphy after a rational conjugation.** -/
theorem stageValue_rationalConjugate_differentiableOn (p : ℕ) (hp : p.Prime)
    (h3p : Nat.Coprime 3 p) (i : AwayRationalDrinfeldIndex p) (q : RationalGL2)
    (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))
    (f : (awayIndependentRationalStage p i).carrier) :
    DifferentiableOn ℂ
      (fun z => stageValue p hp h3p i (rationalConjugateHodgePoint q (periodPoint z)) k f)
      nonreal := by
  have hmaps : Set.MapsTo (periodMobius q) nonreal nonreal := by
    intro z hz
    rw [← period_rationalConjugate_periodPoint q hz]
    exact period_im_ne_zero _
  refine ((stageValue_differentiableOn p hp h3p i k f).comp (differentiableOn_periodMobius q)
    hmaps).congr fun z hz => ?_
  simp only [Function.comp]
  rw [stageValue_eq_of_period_eq p hp h3p i k
    ((period_rationalConjugate_periodPoint q hz).trans (period_periodPoint (hmaps hz)).symm)]

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.stageValue_eq_of_period_eq
#print axioms VasiuICM.StandardModularPeriodUniformization.stageValue_rationalConjugate_differentiableOn
