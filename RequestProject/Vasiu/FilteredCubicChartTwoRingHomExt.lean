import RequestProject.Vasiu.FilteredCubicChartTwoMonicPresentation

noncomputable section
universe u v
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Constants and the two LITERAL ratio classes determine every ring map
out of actual cubic chart two. The monic presentation is produced, not an
extra generation hypothesis. -/
theorem filteredCubicChartTwo_ringHom_ext
    {R : Type u} {B : Type v} [CommRing R] [CommRing B]
    (a1 a2 a3 a4 a6 : R)
    (f g : HomogeneousCubicChartRing
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 →+* B)
    (hc : ∀ r, f (homogeneousCubicChartConstants (R := R) _ _ 2 r) =
      g (homogeneousCubicChartConstants (R := R) _ _ 2 r))
    (hv : f (homogeneousCubicChartCoordinate _ _ 2 0) =
      g (homogeneousCubicChartCoordinate _ _ 2 0))
    (hu : f (homogeneousCubicChartCoordinate _ _ 2 1) =
      g (homogeneousCubicChartCoordinate _ _ 2 1)) : f = g := by
  let e := filteredCubicChartTwoEquivMonicQuotient a1 a2 a3 a4 a6
  let P := filteredCubicChartTwoMonicPolynomial a1 a2 a3 a4 a6
  have hc' (r : R) : e.symm (AdjoinRoot.mk P (Polynomial.C (Polynomial.C r))) =
      homogeneousCubicChartConstants (R := R) _ _ 2 r := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (filteredCubicChartTwoEquivMonicQuotient_constant a1 a2 a3 a4 a6 r).symm
  have hv' : e.symm (AdjoinRoot.mk P (Polynomial.C Polynomial.X)) =
      homogeneousCubicChartCoordinate _ _ 2 0 := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (filteredCubicChartTwoEquivMonicQuotient_v a1 a2 a3 a4 a6).symm
  have hu' : e.symm (AdjoinRoot.mk P Polynomial.X) =
      homogeneousCubicChartCoordinate _ _ 2 1 := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (filteredCubicChartTwoEquivMonicQuotient_u a1 a2 a3 a4 a6).symm
  have hh : f.comp e.symm.toRingHom = g.comp e.symm.toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · ext r
      · change f (e.symm (AdjoinRoot.mk P (Polynomial.C (Polynomial.C r)))) =
          g (e.symm (AdjoinRoot.mk P (Polynomial.C (Polynomial.C r))))
        rw [hc']
        exact hc r
      · change f (e.symm (AdjoinRoot.mk P (Polynomial.C Polynomial.X))) =
          g (e.symm (AdjoinRoot.mk P (Polynomial.C Polynomial.X)))
        rw [hv']
        exact hv
    · change f (e.symm (AdjoinRoot.mk P Polynomial.X)) =
        g (e.symm (AdjoinRoot.mk P Polynomial.X))
      rw [hu']
      exact hu
  ext z
  have hz := DFunLike.congr_fun hh (e z)
  change f (e.symm (e z)) = g (e.symm (e z)) at hz
  simpa only [RingEquiv.symm_apply_apply] using! hz

end VasiuICM
#print axioms VasiuICM.filteredCubicChartTwo_ringHom_ext
