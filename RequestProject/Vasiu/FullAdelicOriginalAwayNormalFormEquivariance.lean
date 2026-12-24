import RequestProject.Vasiu.FullAdelicOriginalAwayGeneratorEquivariance
import RequestProject.Vasiu.FullAdelicOriginalScalarInvariance
import RequestProject.Vasiu.AwayFullScalarCorrection
import RequestProject.Vasiu.AwayOriginalRationalNormalFormMatrix
import RequestProject.Vasiu.AwayIndependentRationalFullAction

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Actual full-point equivariance under the independently constructed native
full prime-to-p action. The rational scalar in the inverse normal form is
retained and removed only by genuine scalar descent plus excluded-prime
integral correction. No source action is defined by transport. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularFullLevelReduction
variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)

theorem fullAdelicOriginalLimitPoint_awayScalar
    (J : HodgeDomain) (g : FiniteAdeleMatrixGL2)
    (a b : ℕ) (ha : 0<a) (hb : 0<b) (hap : Nat.Coprime a p) (hbp : Nat.Coprime b p)
    (r : ℚˣ) (hr : (r:ℚ)=(a:ℚ)/(b:ℚ)) :
    fullAdelicOriginalLimitPoint p hp h3p J
      (g*awayMatrixFullLift p hp
        (Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
          (Matrix.GeneralLinearGroup.scalar (Fin 2) r))) =
      fullAdelicOriginalLimitPoint p hp h3p J g := by
  obtain ⟨u,hu,hs⟩ := exists_awayFullScalarCorrection p hp a b ha hb hap hbp r hr
  rw [hs,←mul_assoc,fullAdelicOriginalLimitPoint_restrictionKernel p hp h3p J _ u hu]
  exact fullAdelicOriginalLimitPoint_rationalScalar p hp h3p J g r

/-- Literal GL word attached to the native generator word L, D, U. -/
def originalPeriodNormalFormWord
    (h : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp))
    (t : AwayOriginalRationalNormalFormData p hp h) :
    GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp) :=
  (awayIntegralLevelMatrixHom p hp t.L⁻¹).val *
    Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
      (positiveRationalDiagonalUnit t.d t.d_pos) *
    (awayIntegralLevelMatrixHom p hp t.U⁻¹).val

def originalPeriodNormalFormScalar
    (h : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp))
    (t : AwayOriginalRationalNormalFormData p hp h) : ℚˣ :=
  Units.mk0 ((t.a:ℚ)/(t.b:ℚ))
    (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt t.a_pos))
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt t.b_pos)))

/-- Bundled group equality, not merely equality of an ignored scalar class. -/
theorem originalPeriodNormalFormWord_scalar
    (h : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp))
    (t : AwayOriginalRationalNormalFormData p hp h) :
    Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
      (Matrix.GeneralLinearGroup.scalar (Fin 2) (originalPeriodNormalFormScalar p hp h t)) *
        originalPeriodNormalFormWord p hp h t = h⁻¹ := by
  let r := originalPeriodNormalFormScalar p hp h t
  let S := Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
    (Matrix.GeneralLinearGroup.scalar (Fin 2) r)
  have hS : S.val = Matrix.diagonal (fun _ : Fin 2 =>
      algebraMap ℚ (RationalAwayFromPAdeleRing p hp) (r:ℚ)) := by
    apply Matrix.ext
    intro i j
    change algebraMap ℚ (RationalAwayFromPAdeleRing p hp)
      (if i=j then (r:ℚ) else 0) = if i=j then _ else 0
    split_ifs <;> simp
  have hD : (Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
      (positiveRationalDiagonalUnit t.d t.d_pos)).val = weightedDiagonalTwo t.d := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [positiveRationalDiagonalUnit,weightedDiagonalTwo,Matrix.GeneralLinearGroup.map]
  apply Units.ext
  change S.val * (originalPeriodNormalFormWord p hp h t).val = (h⁻¹).val
  rw [hS,←Matrix.smul_eq_diagonal_mul]
  simpa only [originalPeriodNormalFormWord,Units.val_mul,hD,r,originalPeriodNormalFormScalar,
    Units.val_mk0] using awayOriginalRationalNormalForm_inverseMatrix p hp h t

theorem fullAdelicOriginalLimitPoint_normalFormWord
    (J : HodgeDomain) (g : FiniteAdeleMatrixGL2)
    (h : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp))
    (t : AwayOriginalRationalNormalFormData p hp h) :
    fullAdelicOriginalLimitPoint p hp h3p J g ≫
      awayIndependentRationalNormalFormSchemeCandidate p hp h t =
    fullAdelicOriginalLimitPoint p hp h3p J
      (g*awayMatrixFullLift p hp (originalPeriodNormalFormWord p hp h t)) := by
  unfold awayIndependentRationalNormalFormSchemeCandidate
  rw [←Category.assoc,fullAdelicOriginalLimitPoint_awayIntegral,
    ←Category.assoc,fullAdelicOriginalLimitPoint_awayPositive,
    fullAdelicOriginalLimitPoint_awayIntegral]
  simp only [originalPeriodNormalFormWord,map_mul,mul_assoc]

/-- Arbitrary represented-matrix parameter and arbitrary full source point. -/
theorem fullAdelicOriginalLimitPoint_fullMatrix (hp5 : 5≤p)
    (J : HodgeDomain) (g : FiniteAdeleMatrixGL2)
    (h : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp)) :
    fullAdelicOriginalLimitPoint p hp h3p J g ≫
      (awayIndependentRationalFullMatrixAction p hp hp5 h).asIso.hom.left =
    fullAdelicOriginalLimitPoint p hp h3p J (g*awayMatrixFullLift p hp h⁻¹) := by
  let t := awayOriginalRationalNormalFormData_chosen p hp h
  let r := originalPeriodNormalFormScalar p hp h t
  let S := Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
    (Matrix.GeneralLinearGroup.scalar (Fin 2) r)
  let W := originalPeriodNormalFormWord p hp h t
  have hSW : S*W = h⁻¹ := originalPeriodNormalFormWord_scalar p hp h t
  have hcentral : S*W=W*S := by
    apply Units.ext
    have hS : S.val = Matrix.scalar (Fin 2)
        (algebraMap ℚ (RationalAwayFromPAdeleRing p hp) (r:ℚ)) := by
      apply Matrix.ext
      intro i j
      change algebraMap ℚ (RationalAwayFromPAdeleRing p hp)
        (if i=j then (r:ℚ) else 0) = if i=j then _ else 0
      split_ifs <;> simp
    change S.val*W.val=W.val*S.val
    rw [hS]
    exact (Matrix.scalar_commute _ (fun _ => Commute.all _ _) W.val).eq
  rw [awayIndependentRationalFullMatrixAction_hom,
    awayIndependentRationalFullMatrixMap_of_normalForm p hp hp5 h t,
    fullAdelicOriginalLimitPoint_normalFormWord]
  rw [←hSW,hcentral,map_mul,←mul_assoc]
  exact (fullAdelicOriginalLimitPoint_awayScalar p hp h3p J
    (g*awayMatrixFullLift p hp W) t.a t.b t.a_pos t.b_pos t.a_coprime t.b_coprime r rfl).symm

/-- The unchanged represented-group presentation, with inverse right action
convention explicit in the actual full finite-adelic source. -/
theorem fullAdelicOriginalLimitPoint_fullRepresented (hp5 : 5≤p)
    (J : HodgeDomain) (g : FiniteAdeleMatrixGL2)
    (h : GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :
    fullAdelicOriginalLimitPoint p hp h3p J g ≫
      (awayIndependentRationalFullRepresentedAction p hp hp5 h).asIso.hom.left =
    fullAdelicOriginalLimitPoint p hp h3p J
      (g*awayMatrixFullLift p hp
        ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ h)⁻¹)) :=
  fullAdelicOriginalLimitPoint_fullMatrix p hp h3p hp5 J g
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ h)
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.originalPeriodNormalFormWord_scalar
#print axioms VasiuICM.StandardModularPeriodUniformization.fullAdelicOriginalLimitPoint_fullMatrix
#print axioms VasiuICM.StandardModularPeriodUniformization.fullAdelicOriginalLimitPoint_fullRepresented
