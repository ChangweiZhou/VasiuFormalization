import RequestProject.Vasiu.StandardModularUniversalYChartInverse

/-! Generator extensionality for the actual native Z and Y homogeneous chart
rings. The surjectivity is derived from their actual quotient equivalences. -/
noncomputable section
universe u v
namespace VasiuICM
variable {R : Type u} [CommRing R] {C : Type v} [CommRing C]

theorem nativeZChart_ringHom_ext (W : WeierstrassCurve R)
    (f g : WeierstrassCubic.ZChartRing W →+* C)
    (hc : ∀ r, f (WeierstrassCubic.zChartBaseMap W r) = g (WeierstrassCubic.zChartBaseMap W r))
    (hx : f (WeierstrassCubic.ratio W 0) = g (WeierstrassCubic.ratio W 0))
    (hy : f (WeierstrassCubic.ratio W 1) = g (WeierstrassCubic.ratio W 1)) : f = g := by
  have h : f.comp (WeierstrassCubic.affinePolynomialToChart W) = g.comp (WeierstrassCubic.affinePolynomialToChart W) := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro r
        simpa only [RingHom.comp_apply,WeierstrassCubic.affinePolynomialToChart,Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C] using hc r
      · simpa only [RingHom.comp_apply,WeierstrassCubic.affinePolynomialToChart,Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C,Polynomial.eval₂_X] using hx
    · simpa only [RingHom.comp_apply,WeierstrassCubic.affinePolynomialToChart,Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X] using hy
  apply RingHom.ext
  intro x
  obtain ⟨q,hq⟩ := (WeierstrassCubic.zChartRingEquiv W).symm.surjective x
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective q
  have hp' : WeierstrassCubic.affinePolynomialToChart W p = x := by
    change WeierstrassCubic.affineToChart W (Ideal.Quotient.mk _ p) = x
    rw [hp]
    exact hq
  rw [← hp']
  exact DFunLike.congr_fun h p

theorem nativeYChart_ringHom_ext (W : WeierstrassCurve R)
    (f g : WeierstrassCubicYChart.YChartRing W →+* C)
    (hc : ∀ r, f (WeierstrassCubicYChart.yChartBaseMap W r) = g (WeierstrassCubicYChart.yChartBaseMap W r))
    (hx : f (WeierstrassCubicYChart.yRatio W 0) = g (WeierstrassCubicYChart.yRatio W 0))
    (hy : f (WeierstrassCubicYChart.yRatio W 2) = g (WeierstrassCubicYChart.yRatio W 2)) : f = g := by
  have h : f.comp (WeierstrassCubicYChart.yPolynomialToChart W) = g.comp (WeierstrassCubicYChart.yPolynomialToChart W) := by
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext
      · intro r
        simpa only [RingHom.comp_apply,WeierstrassCubicYChart.yPolynomialToChart,Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C] using hc r
      · simpa only [RingHom.comp_apply,WeierstrassCubicYChart.yPolynomialToChart,Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C,Polynomial.eval₂_X] using hx
    · simpa only [RingHom.comp_apply,WeierstrassCubicYChart.yPolynomialToChart,Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X] using hy
  apply RingHom.ext
  intro x
  obtain ⟨q,hq⟩ := (WeierstrassCubicYChart.yChartRingEquiv W).symm.surjective x
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective q
  have hp' : WeierstrassCubicYChart.yPolynomialToChart W p = x := by
    change WeierstrassCubicYChart.yAffineToChart W (Ideal.Quotient.mk _ p) = x
    rw [hp]
    exact hq
  rw [← hp']
  exact DFunLike.congr_fun h p
end VasiuICM
#print axioms VasiuICM.nativeZChart_ringHom_ext
#print axioms VasiuICM.nativeYChart_ringHom_ext
