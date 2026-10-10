import RequestProject.Vasiu.WeierstrassCubicScalingProjective

/-! # The homogeneous Z-chart scaling representative formula -/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) (u : Aˣ)

theorem zChartScalingMap_mk (n : ℕ) (a : CoordinateRing W)
    (ha : a ∈ degree W (n • 1)) :
    zChartScalingMap W u (Away.mk (degree W) (z_mem_degree W) n a ha) =
      Away.mk (degree (scalingCurve W u)) (z_mem_degree (scalingCurve W u)) n
        (scalingCoordinateEquiv W u a) (scalingCoordinateEquiv_mem_degree W u ha) :=
  scalingAwayMap_mk W (scalingCurve W u) (scalingCoordinateEquiv W u).toRingEquiv.toRingHom
    (fun _ _ ha => scalingCoordinateEquiv_mem_degree W u ha)
    (z W) (z (scalingCurve W u)) (scalingCoordinateEquiv_z W u) (n • 1) ⟨a, ha⟩ n
    (SetLike.pow_mem_graded n (z_mem_degree W))


end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.zChartScalingMap_mk
