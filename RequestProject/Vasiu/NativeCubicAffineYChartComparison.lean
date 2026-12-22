import RequestProject.Vasiu.WeierstrassCubicInputYZTransition

/-! Actual comparison of the native affine and Y-chart maps from their
coordinate equations. The coefficient ring need not be reduced or a field. -/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory WeierstrassCubicYChart
universe u
variable {A F : Type u} [CommRing A] [CommRing F] (W : WeierstrassCurve A)

/-- The usual relations `x v = u`, `y v = 1` identify actual native chart maps. -/
theorem affineYChart_compare
    (fz : AffineCoordinateRing W →+* F) (fy : YAffineRing W →+* F)
    (hb : ∀ a, fz (algebraMap A (AffineCoordinateRing W) a) =
      fy ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a))
    (hx : fz (affineX W) * fy (affineV W) = fy (affineU W))
    (hy : fz (affineY W) * fy (affineV W) = 1) :
    Spec.map (CommRingCat.ofHom fz) ≫ affineChartInclusion W =
      Spec.map (CommRingCat.ofHom fy) ≫ inputYChartInclusion W := by
  let φ : CoordinateRing W →+* F := fy.comp (dehomYCubic W)
  have hc (i : Fin 3) : φ (coord W i) =
      ![fy (affineU W), 1, fy (affineV W)] i := by
    fin_cases i <;>
      simp [φ, coord, dehomYCubic_quotientMap, yDehomogenize, affineU, affineV]
  have hbase (a : A) : φ (quotientMap W (MvPolynomial.C a)) =
      fy ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) := by
    change fy (dehomYCubic W (quotientMap W (MvPolynomial.C a))) = _
    rw [dehomYCubic_quotientMap]
    simp only [yDehomogenize, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    rfl
  symm
  change Spec.map (CommRingCat.ofHom fy) ≫
    (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι = _
  refine inputYz_compare W φ 1 (fz (affineY W)) ?_ ?_ fy fz ?_ ?_ ?_ ?_ ?_ ?_
  · change φ (coord W 1) * 1 = 1
    rw [hc]
    exact one_mul 1
  · change φ (coord W 2) * fz (affineY W) = 1
    rw [hc]
    change fy (affineV W) * fz (affineY W) = 1
    rw [mul_comm, hy]
  · intro a
    exact (hbase a).symm
  · rw [hc]
    exact (mul_one _).symm
  · rw [hc]
    exact (mul_one _).symm
  · intro a
    rw [hbase]
    exact hb a
  · rw [hc]
    change fz (affineX W) = fy (affineU W) * fz (affineY W)
    calc
      fz (affineX W) = fz (affineX W) *
          (fz (affineY W) * fy (affineV W)) := by rw [hy, mul_one]
      _ = (fz (affineX W) * fy (affineV W)) * fz (affineY W) := by ring
      _ = fy (affineU W) * fz (affineY W) := by rw [hx]
  · rw [hc]
    exact (one_mul _).symm

#print axioms affineYChart_compare
end VasiuICM.WeierstrassCubic
