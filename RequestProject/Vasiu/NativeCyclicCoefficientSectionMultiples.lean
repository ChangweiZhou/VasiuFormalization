import RequestProject.Vasiu.NativeCubicCyclicCoefficientBasis
import RequestProject.Vasiu.NativeCubicCurveIdentityBasisTransport

/-! Actual coefficient lifting commutes with all native section multiples;
curve-equality transport preserves the same operation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
variable {R S : Type} [CommRing R] [CommRing S]
variable (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S)

theorem cyclicCoefficientSection_nsmul (n : ℕ)
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom) :
    cyclicCoefficientSection W f
      ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n P) =
      (projectiveCommGroupScheme (W.map f)).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n
        (cyclicCoefficientSection W f P) := by
  apply (coefficientSectionEquiv W f (𝟙 _)).injective
  change coefficientSectionOver W f (𝟙 _) _ = coefficientSectionOver W f (𝟙 _) _
  rw [coefficientSectionOver_nsmul]
  simp only [cyclicCoefficientSection,coefficientSectionOver_sectionLift]
  exact (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul_natural
    (𝟙 _) ((𝟙 _) ≫ Spec.map (CommRingCat.ofHom f))
    (Spec.map (CommRingCat.ofHom f)) (by simp only [Category.comp_id,Category.id_comp]) n P

theorem nativeCurveIdentitySectionEquiv_nsmul
    (V : WeierstrassCurve S) [V.IsElliptic] (h : W.map f = V) (n : ℕ)
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) (projectiveCommGroupScheme (W.map f)).hom) :
    nativeCurveIdentitySectionEquiv (W.map f) V h
      ((projectiveCommGroupScheme (W.map f)).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n P) =
      (projectiveCommGroupScheme V).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) n
        (nativeCurveIdentitySectionEquiv (W.map f) V h P) := by
  subst V
  rfl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicCoefficientSection_nsmul
#print axioms VasiuICM.WeierstrassCubic.nativeCurveIdentitySectionEquiv_nsmul
