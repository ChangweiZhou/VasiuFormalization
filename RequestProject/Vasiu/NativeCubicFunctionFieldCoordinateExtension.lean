import RequestProject.Vasiu.NativeCubicFiniteTranslationTrace
import RequestProject.Vasiu.WeierstrassCubicProjectiveRelativeDimension
import RequestProject.Vasiu.WeierstrassCubicProper
import RequestProject.Vasiu.GenericExtensionOpenReadback

/-! Reusable extension interface for coordinates in the SAME original cubic
function field. The target equation is an explicit parameter ONLY in this
helper; the actual period-trace producer must discharge it. No algebraicity,
pointedness, degree, kernel, or group-hom conclusion is assumed or asserted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic
variable {K : Type u} [Field K] (W V : WeierstrassCurve K) [W.IsElliptic]
local instance functionFieldCoordinateSourceIntegral : IsIntegral (projectiveScheme W) :=
  projectiveScheme_isIntegral W
variable (x y : (projectiveScheme W).functionField)
  (h : (V.map (nativeFunctionFieldConstant W)).toAffine.Equation x y)

def nativeFunctionFieldCoordinateMap :
    AffineCoordinateRing V →+* (projectiveScheme W).functionField :=
  negationAffineLift V (nativeFunctionFieldConstant W) x y h

@[simp] theorem nativeFunctionFieldCoordinateMap_X :
    nativeFunctionFieldCoordinateMap W V x y h (affineX V) = x :=
  negationAffineLift_X V (nativeFunctionFieldConstant W) x y h
@[simp] theorem nativeFunctionFieldCoordinateMap_Y :
    nativeFunctionFieldCoordinateMap W V x y h (affineY V) = y :=
  negationAffineLift_Y V (nativeFunctionFieldConstant W) x y h

theorem nativeFunctionFieldCoordinateMap_base :
    (nativeFunctionFieldCoordinateMap W V x y h).comp
      (algebraMap K (AffineCoordinateRing V)) = nativeFunctionFieldConstant W := by
  ext a
  exact negationAffineLift_base V (nativeFunctionFieldConstant W) x y h a

/-- Actual generic morphism to the original target's affine chart. -/
def nativeFunctionFieldCoordinateGenericMap :
    Spec (projectiveScheme W).functionField ⟶ projectiveScheme V :=
  Spec.map (CommRingCat.ofHom (nativeFunctionFieldCoordinateMap W V x y h)) ≫
    affineChartInclusion V

theorem nativeFunctionFieldCoordinateGenericMap_over :
    nativeFunctionFieldCoordinateGenericMap W V x y h ≫ structureMorphism V =
      nativeTraceGenericPointMap W ≫ structureMorphism W := by
  rw [nativeFunctionFieldCoordinateGenericMap, Category.assoc,
    affineChartInclusion_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    nativeFunctionFieldCoordinateMap_base]
  change Spec.map (Spec.preimage (nativeTraceGenericPointMap W ≫ structureMorphism W)) = _
  exact Spec.map_preimage _

/-- Proper extension preserves the exact generic map and original structural
base; no substitute curve or unspecified generic map is introduced. -/
theorem exists_nativeFunctionFieldCoordinateExtension [V.IsElliptic] :
    ∃ g : projectiveScheme W ⟶ projectiveScheme V,
      g ≫ structureMorphism V = structureMorphism W ∧
      nativeTraceGenericPointMap W ≫ g = nativeFunctionFieldCoordinateGenericMap W V x y h := by
  letI : SmoothOfRelativeDimension 1 (structureMorphism W) :=
    projectiveScheme_structure_smoothOfRelativeDimension W
  letI : IsProper (structureMorphism V) := structureMorphism_isProper V
  exact RationalExtension.exists_global_over_base_of_smoothCurve_to_proper K
    (structureMorphism W) (structureMorphism V)
    (nativeFunctionFieldCoordinateGenericMap W V x y h)
    (nativeFunctionFieldCoordinateGenericMap_over W V x y h)

/-- A constructed local regular formula gives actual point readback for the
proper extension. Local compatibility is an algebraic equation to prove from
the produced coordinate maps, not an extra final period-comparison premise. -/
theorem nativeFunctionFieldCoordinateExtension_open_readback [V.IsElliptic]
    {U : Scheme.{u}} (j : U ⟶ projectiveScheme W) [IsOpenImmersion j] [Nonempty U]
    (g : projectiveScheme W ⟶ projectiveScheme V) (l : U ⟶ projectiveScheme V)
    (hg : nativeTraceGenericPointMap W ≫ g = nativeFunctionFieldCoordinateGenericMap W V x y h)
    (hl : RationalExtension.genericPointLiftToNonemptyOpen j ≫ l =
      nativeFunctionFieldCoordinateGenericMap W V x y h) : j ≫ g = l := by
  letI : Scheme.IsSeparated (projectiveScheme V) := by
    change Scheme.IsSeparated (Proj (degree V))
    infer_instance
  exact RationalExtension.global_extension_open_readback j g l (hg.trans hl.symm)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeFunctionFieldCoordinateGenericMap_over
#print axioms VasiuICM.WeierstrassCubic.exists_nativeFunctionFieldCoordinateExtension
#print axioms VasiuICM.WeierstrassCubic.nativeFunctionFieldCoordinateExtension_open_readback
