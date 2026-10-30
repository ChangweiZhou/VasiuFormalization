import RequestProject.Vasiu.NativeCubicCurveIdentityBasisTransport

/-! Opaque symbolic composition of literal native curve transports. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type u} [CommRing R]
theorem nativeCurveIdentitySectionEquiv_chain
    (W U V : WeierstrassCurve R) [W.IsElliptic] [U.IsElliptic] [V.IsElliptic]
    (h₀ : W=U) (h₁ : U=V) (h₂ : W=V)
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
    (Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme U).hom)
    (T : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme V).hom)
    (hP : nativeCurveIdentitySectionEquiv W U h₀ P=Q)
    (hQ : nativeCurveIdentitySectionEquiv U V h₁ Q=T) :
    nativeCurveIdentitySectionEquiv W V h₂ P=T := by
  cases h₀
  cases h₁
  exact hP.trans hQ
end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCurveIdentitySectionEquiv_chain
