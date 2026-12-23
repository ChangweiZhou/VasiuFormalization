import RequestProject.Vasiu.StandardModularFineLevelThreeComponentSplit
import RequestProject.Vasiu.StandardModularFineLevelThreeUniversalProperty
import Mathlib.RingTheory.Localization.Integral

-- Mathlib v4.34: with the project-wide `respectTransparency := false`, instance search
-- here runs away; this file uses the Lean default.
set_option backward.isDefEq.respectTransparency true

/-!
Explicit affine-line localization presentation of the first cyclotomic factor.
The inverse maps identify the actual quotient, rather than merely a point or
an auxiliary model. This proves integrality of this factor only; production
component comparison and geometric base-change statements remain separate.
-/

noncomputable section
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace VasiuICM.StandardModularLevelThreeComponentCurve
open StandardModularFineLevelThreeScheme StandardModularLevelThreeComponentSplit
open scoped TensorProduct

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring

abbrev F := R ⧸ firstIdeal
-- Mathlib v4.31: `algebraMap ℂ F` is written with its ring-hom type, so the quotient's
-- semiring instance is found before the `Algebra` search runs.
def q : CoordinateRing →ₐ[ℚ] F :=
  (Ideal.Quotient.mkₐ ℚ firstIdeal).comp Algebra.TensorProduct.includeRight
def lam : ℂ := root/(1-root)
theorem one_sub_root_ne_zero : 1-root ≠ 0 := by
  intro h
  have he : root=1 := by linear_combination -h
  have hr := root_relation
  rw [he] at hr
  norm_num at hr
theorem lam_relation : 3*lam^2+3*lam+1=0 := by
  unfold lam
  field_simp [one_sub_root_ne_zero]
  linear_combination root_relation
theorem lam_ne_zero : lam ≠ 0 := by
  intro h
  have hr := lam_relation
  rw [h] at hr
  norm_num at hr
theorem q_zeta : q zeta=(algebraMap ℂ F : ℂ →+* F) root := by
  have h : Ideal.Quotient.mk firstIdeal firstFactor=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  change Ideal.Quotient.mk firstIdeal (universalRoot-algebraMap ℂ R root)=0 at h
  rw [map_sub] at h
  exact sub_eq_zero.mp h
theorem q_b : q b=(algebraMap ℂ F : ℂ →+* F) lam*q c := by
  have h : zeta*(b+c)=b := by
    unfold zeta
    calc b*bcInv*(b+c) = b*((b+c)*bcInv) := by ring
         _ = b := by rw [bc_mul_bcInv,mul_one]
  have hq := congrArg q h
  rw [map_mul,map_add,q_zeta] at hq
  have he : (1-root)*lam=root := by
    unfold lam
    exact mul_div_cancel₀ root one_sub_root_ne_zero
  have heq := congrArg (algebraMap ℂ F : ℂ →+* F) he
  simp only [map_mul,map_sub,map_one] at heq
  have hu : IsUnit (1-(algebraMap ℂ F : ℂ →+* F) root) := by
    simpa only [map_sub,map_one] using!
      (isUnit_iff_ne_zero.mpr one_sub_root_ne_zero).map (algebraMap ℂ F : ℂ →+* F)
  apply hu.mul_left_cancel
  calc
    _ = (algebraMap ℂ F : ℂ →+* F) root*q c := by linear_combination -hq
    _ = (1-(algebraMap ℂ F : ℂ →+* F) root)*(algebraMap ℂ F lam*q c) :=
      (congrArg (fun t : F => t*q c) heq).symm.trans
        (mul_assoc (1-(algebraMap ℂ F : ℂ →+* F) root) (algebraMap ℂ F lam) (q c))

open Polynomial
def a3Poly : ℂ[X] := X * (-C lam-3*(1+C lam)*X)
def smoothPoly : ℂ[X] := (3*X-1)^3-27*a3Poly
def denom : ℂ[X] := X*a3Poly*smoothPoly
theorem denom_ne_zero : denom ≠ 0 := by
  have hlin : -C lam-3*(1+C lam)*X ≠ 0 := by
    intro h
    have hh := congrArg (Polynomial.eval 0) h
    simp only [eval_sub,eval_neg,eval_C,eval_mul,eval_add,eval_ofNat,eval_one,
      eval_X,mul_zero,sub_zero,eval_zero] at hh
    exact lam_ne_zero (neg_eq_zero.mp hh)
  have ha : a3Poly ≠ 0 := mul_ne_zero X_ne_zero hlin
  have hs : smoothPoly ≠ 0 := by
    intro h
    have hh := congrArg (Polynomial.eval 0) h
    norm_num [smoothPoly,a3Poly] at hh
  exact mul_ne_zero (mul_ne_zero X_ne_zero ha) hs
abbrev CurveRing := Localization.Away denom
def evalPoly : ℂ[X] →ₐ[ℂ] F := Polynomial.aeval (q c)
theorem evalPoly_denom : evalPoly denom = q (c*a3*smoothFactor) := by
  have hs : smoothFactor=a1^3-27*a3 := by
    unfold smoothFactor smoothFactorBase a1 a3
    rw [map_sub,map_pow,map_mul,map_ofNat]
  rw [denom,a3Poly,smoothPoly,a3Poly]
  simp only [map_mul,map_sub,map_neg,map_add,map_pow,map_ofNat,map_one,
    evalPoly,Polynomial.aeval_X,Polynomial.aeval_C]
  rw [hs,a1_formula,a3_formula]
  simp only [map_mul,map_sub,map_neg,map_pow,map_ofNat,map_one,q_b]
  ring
theorem evalPoly_denom_unit : IsUnit (evalPoly denom) := by
  rw [evalPoly_denom]
  exact ((c_isUnit.mul a3_isUnit).mul smoothFactor_isUnit).map q
def fromCurve : CurveRing →+* F := IsLocalization.Away.lift denom evalPoly_denom_unit

def fromCurveAlg : CurveRing →ₐ[ℂ] F where
  toRingHom := fromCurve
  commutes' z := by
    rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] CurveRing]
    change fromCurve (algebraMap ℂ[X] CurveRing (C z)) = _
    rw [fromCurve,IsLocalization.Away.lift_eq]
    exact Polynomial.aeval_C (q c) z
def t : CurveRing := algebraMap ℂ[X] CurveRing X
def beta : CurveRing := algebraMap ℂ CurveRing lam*t
theorem parameter_relation : beta^3=(beta+t)^3 := by
  have h := congrArg (algebraMap ℂ CurveRing) lam_relation
  simp only [map_add,map_mul,map_pow,map_ofNat,map_one,map_zero] at h
  unfold beta
  linear_combination -(t^3)*h
theorem parameter_denom :
    affineParameterEval beta t parameter_relation denominatorBase =
      algebraMap ℂ[X] CurveRing denom := by
  simp only [denominatorBase,smoothFactorBase,a1Base,a3Base,map_mul,map_sub,
    map_pow,map_neg,map_ofNat,map_one]
  have hb : affineParameterEval beta t parameter_relation bBase = beta := by
    simp [affineParameterEval,bBase,parameterEval,bPolynomial]
  have hc : affineParameterEval beta t parameter_relation cBase = t := by
    simp [affineParameterEval,cBase,parameterEval,cPolynomial]
  rw [hb,hc]
  simp only [denom,smoothPoly,a3Poly,map_mul,map_sub,map_pow,map_neg,map_add,map_ofNat,map_one]
  change t*(-3*t^2-beta-3*beta*t)*((3*t-1)^3-27*(-3*t^2-beta-3*beta*t)) =
    t*(t*(-algebraMap ℂ CurveRing lam-3*(1+algebraMap ℂ CurveRing lam)*t))*
      ((3*t-1)^3-27*(t*(-algebraMap ℂ CurveRing lam-3*(1+algebraMap ℂ CurveRing lam)*t)))
  unfold beta
  ring
theorem parameter_denom_unit : IsUnit (affineParameterEval beta t parameter_relation denominatorBase) := by
  rw [parameter_denom]
  exact IsLocalization.Away.algebraMap_isUnit denom
def chart : CoordinateRing →+* CurveRing := coordinateRingMap beta t parameter_relation parameter_denom_unit
theorem chart_b : chart b=beta := coordinateRingMap_b _ _ _ _
theorem chart_c : chart c=t := coordinateRingMap_c _ _ _ _
theorem chart_zeta : chart zeta=algebraMap ℂ CurveRing root := by
  have h : zeta*(b+c)=b := by
    unfold zeta
    calc b*bcInv*(b+c) = b*((b+c)*bcInv) := by ring
         _ = b := by rw [bc_mul_bcInv,mul_one]
  have hr : root*(lam+1)=lam := by
    unfold lam
    field_simp [one_sub_root_ne_zero]
    ring
  have hr' := congrArg (algebraMap ℂ CurveRing) hr
  simp only [map_mul,map_add,map_one] at hr'
  apply (b_add_c_isUnit.map chart).mul_right_cancel
  have hh := congrArg chart h
  simp only [map_mul,map_add] at hh
  rw [map_add,hh,chart_b,chart_c]
  unfold beta
  calc
    _ = (algebraMap ℂ CurveRing root*(algebraMap ℂ CurveRing lam+1))*t := by rw [hr']
    _ = _ := by ring
def tensorChart : R →ₐ[ℂ] CurveRing :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ CurveRing) chart.toRatAlgHom
    (fun _ _ => Commute.all _ _)
theorem tensorChart_factor : tensorChart firstFactor=0 := by
  rw [firstFactor,map_sub,tensorChart.commutes]
  change algebraMap ℂ CurveRing 1*chart zeta-algebraMap ℂ CurveRing root=0
  rw [map_one,one_mul,chart_zeta,sub_self]
def toCurve : F →ₐ[ℂ] CurveRing :=
  Ideal.Quotient.liftₐ firstIdeal tensorChart (by
    intro x hx
    obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp hx
    simp only [map_mul,tensorChart_factor,zero_mul])
theorem toCurve_q (x : CoordinateRing) : toCurve (q x)=chart x := by
  change algebraMap ℂ CurveRing 1*chart x=chart x
  rw [map_one,one_mul]
theorem fromCurve_t : fromCurveAlg t=q c := by
  change fromCurve (algebraMap ℂ[X] CurveRing X)=q c
  rw [fromCurve,IsLocalization.Away.lift_eq]
  exact Polynomial.aeval_X _

theorem fromCurve_chart (x : CoordinateRing) : fromCurveAlg (chart x)=q x := by
  have he := coordinateRing_ringHom_ext (fromCurveAlg.toRingHom.comp chart) q.toRingHom
    (by
      change fromCurveAlg (chart b)=q b
      rw [chart_b,beta,map_mul,fromCurveAlg.commutes,fromCurve_t,q_b])
    (by
      change fromCurveAlg (chart c)=q c
      rw [chart_c,fromCurve_t])
  exact DFunLike.congr_fun he x
theorem from_to : fromCurveAlg.comp toCurve=AlgHom.id ℂ F := by
  apply Ideal.Quotient.algHom_ext
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro z
    change fromCurveAlg (toCurve ((algebraMap ℂ F : ℂ →+* F) z))=(algebraMap ℂ F : ℂ →+* F) z
    rw [toCurve.commutes,fromCurveAlg.commutes]
  · apply AlgHom.ext
    intro x
    change fromCurveAlg (toCurve (q x))=q x
    rw [toCurve_q,fromCurve_chart]
theorem to_from : toCurve.comp fromCurveAlg=AlgHom.id ℂ CurveRing := by
  apply IsLocalization.algHom_ext (Submonoid.powers denom)
  apply Polynomial.algHom_ext
  change toCurve (fromCurveAlg t)=t
  rw [fromCurve_t,toCurve_q,chart_c]
def firstFactorEquiv : F ≃ₐ[ℂ] CurveRing :=
  AlgEquiv.ofAlgHom toCurve fromCurveAlg to_from from_to
instance curveRing_isDomain : IsDomain CurveRing :=
  IsLocalization.isDomain_of_le_nonZeroDivisors CurveRing
    (powers_le_nonZeroDivisors_of_noZeroDivisors denom_ne_zero)
theorem firstFactor_isDomain : IsDomain F :=
  Function.Injective.isDomain firstFactorEquiv.toRingHom firstFactorEquiv.injective
end VasiuICM.StandardModularLevelThreeComponentCurve

