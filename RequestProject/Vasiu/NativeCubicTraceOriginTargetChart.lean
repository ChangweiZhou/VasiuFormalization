import RequestProject.Vasiu.NativeCubicTraceOriginLocalFormula
import RequestProject.Vasiu.NativeCubicFunctionFieldCoordinateExtension
import RequestProject.Vasiu.NativeCubicAffineYChartComparison
import Mathlib.Tactic.FinCases

/-! Reusable exact target-chart glue: an injective actual generic evaluation
and the two proved transition identities transport the produced target equation
back into the original localized origin ring. No target chart equation is added
as an independent premise. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
variable {K R F : Type u} [Field K] [CommRing R] [Field F]
  (V : WeierstrassCurve K) (b : K →+* R) (f : R →+* F) (hf : Function.Injective f)
  (u v : R) (X Y : F)
  (hE : (V.map (f.comp b)).toAffine.Equation X Y)
  (hX : X*f v = f u) (hY : Y*f v = 1)

include hf hE hX hY in
theorem traceOrigin_targetYEquation :
    (V.map b).toProjective.Equation ![u,1,v] := by
  apply (WeierstrassCurve.Projective.map_equation (W' := (V.map b).toProjective)
    hf ![u,1,v]).mp
  change ((V.map b).map f).toProjective.Equation (f ∘ ![u,1,v])
  rw [WeierstrassCurve.map_map]
  have hv : IsUnit (f v) := isUnit_iff_ne_zero.mpr (by
    intro hz
    rw [hz,mul_zero] at hY
    exact zero_ne_one hY)
  have hp : (V.map (f.comp b)).toProjective.Equation ![X,Y,1] :=
    (WeierstrassCurve.Projective.equation_some X Y).mpr hE
  have he : f ∘ ![u,1,v] = (f v) • ![X,Y,1] := by
    funext i
    fin_cases i
    · simpa [smul_eq_mul, mul_comm] using! hX.symm
    · simpa [smul_eq_mul, mul_comm] using! hY.symm
    · simp [smul_eq_mul]
  rw [he]
  exact (WeierstrassCurve.Projective.equation_smul ![X,Y,1] hv).mpr hp

def traceOriginTargetYRingHom : YAffineRing V →+* R :=
  negationYLift V b u v (traceOrigin_targetYEquation V b f hf u v X Y hE hX hY)

@[simp] theorem traceOriginTargetYRingHom_U :
    traceOriginTargetYRingHom V b f hf u v X Y hE hX hY (affineU V) = u :=
  negationYLift_U _ _ _ _ _
@[simp] theorem traceOriginTargetYRingHom_V :
    traceOriginTargetYRingHom V b f hf u v X Y hE hX hY (affineV V) = v :=
  negationYLift_V _ _ _ _ _
@[simp] theorem traceOriginTargetYRingHom_base (a : K) :
    traceOriginTargetYRingHom V b f hf u v X Y hE hX hY
      ((algebraMap K (YAffineRing V) : K →+* YAffineRing V) a) = b a :=
  negationYLift_base _ _ _ _ _ a

/-- Exact affine/Y-chart generic comparison, ready for proper-extension
uniqueness. -/
theorem traceOriginTargetY_genericComparison :
    Spec.map (CommRingCat.ofHom (negationAffineLift V (f.comp b) X Y hE)) ≫
      affineChartInclusion V =
    Spec.map (CommRingCat.ofHom (f.comp
      (traceOriginTargetYRingHom V b f hf u v X Y hE hX hY))) ≫
      inputYChartInclusion V := by
  apply affineYChart_compare V
  · intro a
    simp only [negationAffineLift_base, RingHom.comp_apply, traceOriginTargetYRingHom_base]
  · simpa only [negationAffineLift_X, RingHom.comp_apply, traceOriginTargetYRingHom_U,
      traceOriginTargetYRingHom_V] using hX
  · simpa only [negationAffineLift_Y, RingHom.comp_apply, traceOriginTargetYRingHom_V] using! hY

/-- Once the actual origin augmentation kills U,V and preserves the original
scalars, its target point is exactly the original origin. -/
theorem traceOriginTargetY_originEvaluation (ε : R →+* K)
    (hεb : ε.comp b = RingHom.id K) (hεu : ε u = 0) (hεv : ε v = 0) :
    ε.comp (traceOriginTargetYRingHom V b f hf u v X Y hE hX hY) = yOriginRingHom V := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change ε (traceOriginTargetYRingHom V b f hf u v X Y hE hX hY
        ((algebraMap K (YAffineRing V) : K →+* YAffineRing V) a)) = yOriginRingHom V ((algebraMap K (YAffineRing V) : K →+* YAffineRing V) a)
      rw [traceOriginTargetYRingHom_base,yOriginRingHom_base]
      exact RingHom.congr_fun hεb a
    · change ε (traceOriginTargetYRingHom V b f hf u v X Y hE hX hY (affineU V)) = yOriginRingHom V (affineU V)
      rw [traceOriginTargetYRingHom_U,yOriginRingHom_U,hεu]
  · change ε (traceOriginTargetYRingHom V b f hf u v X Y hE hX hY (affineV V)) = yOriginRingHom V (affineV V)
    rw [traceOriginTargetYRingHom_V,yOriginRingHom_V,hεv]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.traceOrigin_targetYEquation
#print axioms VasiuICM.WeierstrassCubic.traceOriginTargetY_genericComparison
#print axioms VasiuICM.WeierstrassCubic.traceOriginTargetY_originEvaluation
