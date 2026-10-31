import RequestProject.Vasiu.NativeCubicFiniteTranslationTrace
import RequestProject.Vasiu.StandardModularPeriodUniformization
import RequestProject.Vasiu.StandardModularLatticeDiscriminant

/-! Specialization to the SAME represented period curve.
No analytic target equation or algebraic isogeny is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
open scoped BigOperators
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice
open StandardModularPeriodWeierstrass WeierstrassCubic

local instance periodTraceModelElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)
local instance periodTraceModelIntegral (J : HodgeDomain) :
    IsIntegral (projectiveScheme (model J)) := projectiveScheme_isIntegral (model J)

/-- Literal period point → literal projective section → native translation. -/
def periodNativeTranslationIso (J : HodgeDomain) (t : ℂ) :
    projectiveScheme (model J) ≅ projectiveScheme (model J) :=
  affinePointTranslationIso (model J) (uniformizationAddHom J t)

theorem periodNativeTranslationIso_on_point (J : HodgeDomain) (z t : ℂ) :
    (affinePointToSection (model J) (uniformizationAddHom J z)).val ≫
      (periodNativeTranslationIso J t).hom =
    (affinePointToSection (model J) (uniformizationAddHom J (z+t))).val := by
  rw [periodNativeTranslationIso, affinePointTranslationIso_on_point, map_add]

variable {ι : Type} [Fintype ι]
def periodNativeTraceX (J : HodgeDomain) (t : ι → ℂ) :
    (projectiveScheme (model J)).functionField :=
  finiteNormalizedTranslationTraceX (model J) (fun i => uniformizationAddHom J (t i))
def periodNativeTraceY (J : HodgeDomain) (t : ι → ℂ) :
    (projectiveScheme (model J)).functionField :=
  finiteTranslationTraceY (model J) (fun i => uniformizationAddHom J (t i))

/-- Scale to the fixed target period dτ, not the unscaled quotient lattice.
The scalar map is the original projective structure's map into its function field. -/
def periodNativeScaledTraceX (J : HodgeDomain) (d : ℕ) (t : ι → ℂ) :
    (projectiveScheme (model J)).functionField :=
  nativeFunctionFieldConstant (model J) ((d : ℂ)⁻¹ ^ 2) * periodNativeTraceX J t

def periodNativeScaledTraceY (J : HodgeDomain) (d : ℕ) (t : ι → ℂ) :
    (projectiveScheme (model J)).functionField :=
  nativeFunctionFieldConstant (model J) ((d : ℂ)⁻¹ ^ 3) * periodNativeTraceY J t

/-! For the finite lattice-quotient transversal t(k)=k/d, d>0, the SCALED
coordinates are candidates for the fixed target with period dτ. The unscaled
trace has lattice (1/d)Z+Zτ instead. Missing, NOT assumed here:
1. regular-locus specialization of each translated rational coordinate gives
   wp(z+t_i), wp'(z+t_i)/2 and constants wp(t_i) off the lattice;
2. equality of rational functions follows from equality on those original
   complex points (density/injectivity argument), so analytic trace equation
   becomes the target equation IN THIS function field;
3. the resulting generic morphism's structural scalar square, followed by
   ProperTargetCurveExtension; then original point readback and group laws.
The finite family is data, not a supplied algebraic comparison. No subgroup
invariance, target Weierstrass equation or isogeny has been claimed. -/
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.periodNativeTranslationIso_on_point
