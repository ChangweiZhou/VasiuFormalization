import RequestProject.Vasiu.FilteredCubicNativeOriginEvaluation
import RequestProject.Vasiu.FilteredCubicNativeGluing
import RequestProject.Vasiu.FilteredCubicInfinityCoefficientNaturality

/-! The actual glued filtered-to-native map carries infinity to the existing
native zeroSection. The canonical group-origin identification is separate. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open WeierstrassCubic WeierstrassCubicYChart
attribute [local instance] MvPolynomial.gradedAlgebra

theorem nativeZeroSection_away (R : Type u) [CommRing R] (W : WeierstrassCurve R) :
    zeroSection W =
      Spec.map (CommRingCat.ofHom ((yAugmentation W).comp (yChartRingEquiv W).toRingHom)) ≫
        Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) := by
  simp only [zeroSection,yChartIso,Iso.trans_inv,Iso.symm_inv,Category.assoc]
  change Spec.map (CommRingCat.ofHom (yAugmentation W)) ≫
      Spec.map (CommRingCat.ofHom (yChartRingEquiv W).toRingHom) ≫
        Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) = _
  rw [← Category.assoc,← Spec.map_comp]
  rfl

theorem filteredCubicNativeOrigin_away_readback
    {R : Type u} [CommRing R] (a1 a2 a3 a4 a6 : R) :
    (filteredCubicInfinityEvaluation a1 a2 a3 a4 a6).comp
      (filteredCubicChartTwoEquivNativeYChart a1 a2 a3 a4 a6).symm.toRingHom =
    (yAugmentation (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6)).comp
      (yChartRingEquiv (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6)).toRingHom := by
  apply RingHom.ext
  intro x
  have h := DFunLike.congr_fun (filteredCubicNativeYAugmentation_readback a1 a2 a3 a4 a6)
    ((filteredCubicChartTwoEquivNativeYChart a1 a2 a3 a4 a6).symm x)
  change yAugmentation _ (filteredCubicChartTwoEquivNativeYAffine a1 a2 a3 a4 a6
    ((filteredCubicChartTwoEquivNativeYChart a1 a2 a3 a4 a6).symm x)) = _ at h
  simpa only [filteredCubicChartTwoEquivNativeYChart,RingEquiv.symm_trans_apply,
    RingEquiv.symm_symm,RingEquiv.apply_symm_apply] using! h.symm

@[reassoc] theorem filteredCubicToNativeProjective_chartTwo
    {R : Type u} [CommRing R] (a1 a2 a3 a4 a6 : R) :
    homogeneousCubicChartToScheme (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 ≫
      filteredCubicToNativeProjective a1 a2 a3 a4 a6 =
    filteredCubicNativeChartTwoMap a1 a2 a3 a4 a6 :=
  filteredCubicToNativeProjective_chart a1 a2 a3 a4 a6 (1 : Fin 2)

theorem filteredCubicToNativeProjective_zeroSection (U : Scheme.{u})
    (a1 a2 a3 a4 a6 : Γ(U,⊤)) :
    filteredCubicInfinity U a1 a2 a3 a4 a6 ≫
      filteredCubicToNativeProjective a1 a2 a3 a4 a6 =
    U.toSpecΓ ≫ zeroSection (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) := by
  rw [filteredCubicInfinity,Category.assoc,filteredCubicToNativeProjective_chartTwo,
    filteredCubicNativeChartTwoMap]
  rw [filteredCubicInfinityChart_eq_evaluation,nativeZeroSection_away]
  have h := congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (filteredCubicNativeOrigin_away_readback a1 a2 a3 a4 a6)
  simp only [CommRingCat.ofHom_comp,Spec.map_comp] at h
  simpa only [CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc] using! congrArg
    (fun f => U.toSpecΓ ≫ f ≫ Proj.awayι
      (degree (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6))
      (y _) (y_mem_degree _) (by decide)) h
end VasiuICM
#print axioms VasiuICM.nativeZeroSection_away
#print axioms VasiuICM.filteredCubicNativeOrigin_away_readback
#print axioms VasiuICM.filteredCubicToNativeProjective_zeroSection
