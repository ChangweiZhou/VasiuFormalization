import RequestProject.Vasiu.WeierstrassCubicTriplingZeroFibreSchemeIso

/-! # The affine zero-fibre component has its actual coordinate embedding -/

noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling
open AlgebraicGeometry CategoryTheory Limits

universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)
variable (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3)))

@[reassoc] theorem zeroAffineFibreMap_fst :
    zeroAffineFibreMap a1 a3 hΔ ≫
      pullback.fst (projectiveTripling a1 a3 hΔ) (zeroSection (curve a1 a3)) =
      Spec.map (CommRingCat.ofHom (affineDivisionMap a1 a3)) ≫
        affineChartInclusion (curve a1 a3) := by
  rw [zeroAffineFibreMap, Category.assoc, zeroFibrePullbackMap_fst]
  simp only [zeroAffineFibreIso, Iso.trans_hom, Category.assoc,
    pullback.congrHom_hom, pullback.map, pullback.lift_fst_assoc, Category.id_comp,
    targetZeroProjectivePullbackIso, IsPullback.isoPullback_hom_fst_assoc]
  change Spec.map (CommRingCat.ofHom
      ((Ideal.quotEquivOfEq (targetZeroIdeal_map_affine a1 a3)).trans
        (zeroAffineQuotientEquiv a1 a3 hΔ)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom
      (targetZeroPullbackQuotient a1 a3 (zeroTargetYPullback a1 a3))) ≫
      zeroSourceι a1 a3 = _
  rw [zeroSourceι_eq_affine]
  simp only [affineChartInclusion, ← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  exact zeroAffineQuotientEquiv_base a1 a3 hΔ (chartToAffine (curve a1 a3) b)

end VasiuICM.WeierstrassCubic.Tripling
