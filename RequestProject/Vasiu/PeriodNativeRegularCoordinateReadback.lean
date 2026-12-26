import RequestProject.Vasiu.PeriodNativeSectionUniformization
import RequestProject.Vasiu.NativeCubicTraceRegularOpen

/-! Individual translated coordinate evaluations on a
genuine common affine open, derived from actual section translation. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice
open StandardModularPeriodWeierstrass WeierstrassCubic
local instance periodNativeRegularCoordinateModelElliptic (J : HodgeDomain) :
    (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

 theorem periodNativeRegularCoordinateReadback
    (J : HodgeDomain) {A : Type} [CommRing A] [_root_.IsReduced A]
    (j : Spec (CommRingCat.of A) ⟶ projectiveScheme (model J)) [IsOpenImmersion j]
    [Nonempty (Spec (CommRingCat.of A))] (t : ℂ)
    (hr : Set.range (j ≫ (periodNativeTranslationIso J t).hom) ⊆
      Set.range (affineChartInclusion (model J)))
    (a : A →+* ℂ) (z : ℂ)
    (hs : Spec.map (CommRingCat.ofHom a) ≫ j =
      (affinePointToSection (model J) (uniformizationAddHom J z)).val) :
    z+t ∉ (periodPair J).lattice ∧
    a (traceRegularOpenCoordinateMap (model J) j (uniformizationAddHom J t) hr
        (affineX (model J))) = (periodPair J).weierstrassP (z+t) ∧
    a (traceRegularOpenCoordinateMap (model J) j (uniformizationAddHom J t) hr
        (affineY (model J))) = (periodPair J).derivWeierstrassP (z+t)/2 := by
  have hp : Spec.map (CommRingCat.ofHom a) ≫ j ≫ (periodNativeTranslationIso J t).hom =
      (affinePointToSection (model J) (uniformizationAddHom J (z+t))).val := by
    rw [← Category.assoc,hs,periodNativeTranslationIso_on_point]
  have hne := traceRegularOpen_translatedPoint_ne_zero (model J) j
    (uniformizationAddHom J t) hr a (uniformizationAddHom J z) hs
  have hz : z+t ∉ (periodPair J).lattice := by
    intro h
    apply hne
    rw [← map_add]
    exact (uniformizationAddHom_eq_zero_iff J (z+t)).mpr h
  have hns := (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    (periodPair_discriminantNeZero J).weierstrassCurveFLT_Δ_ne_zero).mp
    ((periodPair J).equation_weierstrassP_FLT hz)
  have he : uniformizationAddHom J (z+t) = .some _ _ hns :=
    (periodPair J).toPoint_of_notMem (periodPair_discriminantNeZero J) hz
  refine ⟨hz,?_⟩
  exact traceRegularOpenCoordinateMap_at_point (model J) j
    (uniformizationAddHom J t) hr a hns (by simpa only [he] using! hp)

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.periodNativeRegularCoordinateReadback
