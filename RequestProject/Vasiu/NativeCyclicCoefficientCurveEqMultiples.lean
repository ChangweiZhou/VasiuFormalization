import RequestProject.Vasiu.NativeCyclicCoefficientSectionMultiples

/-! A produced arbitrary coefficient-section equality propagates to multiples. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R S : Type} [CommRing R] [CommRing S]
variable (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S)
variable (V : WeierstrassCurve S) [V.IsElliptic] (h : W.map f=V)

theorem cyclicCoefficientCurveEq_multiple (n : ℕ)
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (P' : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) (projectiveCommGroupScheme V).hom)
    (hP : nativeCurveIdentitySectionEquiv (W.map f) V h (cyclicCoefficientSection W f P)=P') :
    nativeCurveIdentitySectionEquiv (W.map f) V h
      (cyclicCoefficientSection W f
        ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n P)) =
      (projectiveCommGroupScheme V).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n P' := by
  rw [cyclicCoefficientSection_nsmul,nativeCurveIdentitySectionEquiv_nsmul,hP]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicCoefficientCurveEq_multiple
