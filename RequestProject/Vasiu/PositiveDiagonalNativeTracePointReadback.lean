import RequestProject.Vasiu.PositiveDiagonalNativeTraceRegularReadback
import RequestProject.Vasiu.NativeCubicGroupMorphismOpenReadback

/-! Global original-point comparison for the exact native trace extension
once its independently proved native group compatibility is supplied. There
is no analytic continuity, dense-locus agreement, or period comparison premise. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice
open StandardModularPeriodWeierstrass WeierstrassCubic
local instance tracePointReadbackModelElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)
local instance tracePointReadbackSourceIntegral (J : HodgeDomain) :
    IsIntegral (projectiveScheme (model J)) := projectiveScheme_isIntegral (model J)
variable (J : HodgeDomain) (d : ℕ) (hd : 0 < d)
variable (g : projectiveScheme (model J) ⟶ projectiveScheme (model (positiveDiagonalPeriodHodge J d hd)))
variable (hover : g ≫ structureMorphism (model (positiveDiagonalPeriodHodge J d hd)) = structureMorphism (model J))
variable (hg : nativeTraceGenericPointMap (model J) ≫ g = positiveDiagonalNativeTraceGenericMap J d hd)
variable [hgroup : IsMonHom (Over.homMk g hover : (projectiveCommGroupScheme (model J)).overObj ⟶
  (projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge J d hd))).overObj)]

include hover hg hgroup in
 theorem positiveDiagonalNativeTrace_point_readback (Q : (model J).toAffine.Point) :
    (affinePointToSection (model J) Q).val ≫ g =
      (affinePointToSection (model (positiveDiagonalPeriodHodge J d hd))
        (positiveDiagonalPeriodCurvePointHom J d hd Q)).val := by
  obtain ⟨A,j,hj,hn,hopen⟩ := exists_positiveDiagonalNativeTrace_regular_readback J d hd g hg
  letI : IsOpenImmersion j := hj
  letI : Nonempty (Spec A) := hn
  exact nativeGroupMorphism_readback_of_regular_open (model J)
    (model (positiveDiagonalPeriodHodge J d hd)) g hover
    (positiveDiagonalPeriodCurvePointHom J d hd) j hopen Q

include hover hg hgroup in
 theorem positiveDiagonalNativeTrace_uniformization_readback (z : ℂ) :
    (affinePointToSection (model J) (uniformizationAddHom J z)).val ≫ g =
      (affinePointToSection (model (positiveDiagonalPeriodHodge J d hd))
        (uniformizationAddHom (positiveDiagonalPeriodHodge J d hd) ((d:ℂ)*z))).val := by
  simpa only [positiveDiagonalPeriodCurvePointHom_uniformization] using!
    positiveDiagonalNativeTrace_point_readback J d hd g hover hg (uniformizationAddHom J z)

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalNativeTrace_point_readback
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalNativeTrace_uniformization_readback
