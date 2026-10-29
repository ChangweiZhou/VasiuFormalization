import RequestProject.Vasiu.WeierstrassCubicVariableChangeDrinfeldPoints

/-! Native section and full intrinsic-basis transport across an actual equality
of Weierstrass equations. No variable change or new group law is introduced. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
variable {K : Type u} [CommRing K]
variable (W V : WeierstrassCurve K) [W.IsElliptic] [V.IsElliptic] (h : W = V)

def nativeCurveIdentitySectionEquiv :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (projectiveCommGroupScheme W).hom ≃
      SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (projectiveCommGroupScheme V).hom := by
  cases h
  exact Equiv.refl _

theorem nativeCurveIdentitySectionEquiv_val
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (projectiveCommGroupScheme W).hom) :
    (nativeCurveIdentitySectionEquiv W V h P).val =
      P.val ≫ eqToHom (congrArg projectiveScheme h) := by
  cases h
  simp only [nativeCurveIdentitySectionEquiv, Equiv.refl_apply, eqToHom_refl, Category.comp_id]

theorem nativeCurveIdentitySectionEquiv_basis (n : ℕ)
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) (projectiveCommGroupScheme W).hom)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q) :
    (projectiveCommGroupScheme V).IsDrinfeldBasisOver n (𝟙 _)
      (nativeCurveIdentitySectionEquiv W V h P)
      (nativeCurveIdentitySectionEquiv W V h Q) := by
  cases h
  exact hb

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCurveIdentitySectionEquiv_val
#print axioms VasiuICM.WeierstrassCubic.nativeCurveIdentitySectionEquiv_basis
