import RequestProject.Vasiu.NativeCubicCyclicQuotientCoefficientSections
import RequestProject.Vasiu.NativeCubicCurveIdentityBasisTransport
import RequestProject.Vasiu.NativeGroupObjectIsoBasisTransport

/-! Equality transport for the SAME constructed native cyclic quotient.
The curve and ordered defining sections are identified literally; the
resulting group isomorphism retains the quotient projection and every image
section. No geometric comparison or quotient uniqueness is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R]
variable (W V : WeierstrassCurve R) [W.IsElliptic] [V.IsElliptic] (h : W = V)
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
  (projectiveCommGroupScheme W).hom)
variable (P' Q' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
  (projectiveCommGroupScheme V).hom)
variable (hP : nativeCurveIdentitySectionEquiv W V h P = P')
variable (hQ : nativeCurveIdentitySectionEquiv W V h Q = Q')
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)
variable (hb' : (projectiveCommGroupScheme V).IsDrinfeldBasisOver n (𝟙 _) P' Q')

local notation "G" => nativeCyclicQuotientCommGroup W n hu P Q hn hb
local notation "H" => nativeCyclicQuotientCommGroup V n hu P' Q' hn hb'

def nativeCyclicQuotientCurveIdentityGroupIso :
    Grp.mk (G).overObj ≅ Grp.mk (H).overObj := by
  cases h
  change P = P' at hP
  change Q = Q' at hQ
  cases hP
  cases hQ
  exact Iso.refl _

@[reassoc] theorem nativeCyclicQuotientCurveIdentityGroupIso_projection :
    nativeCyclicGluedQuotientProjection W n hu P Q hn hb ≫
      (nativeCyclicQuotientCurveIdentityGroupIso W V h n hu P Q P' Q' hP hQ hn hb hb').hom.hom.hom.left =
    eqToHom (congrArg projectiveScheme h) ≫
      nativeCyclicGluedQuotientProjection V n hu P' Q' hn hb' := by
  cases h
  change P = P' at hP
  change Q = Q' at hQ
  cases hP
  cases hQ
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
  simp only [Category.comp_id, Category.id_comp]

theorem nativeCyclicQuotientCurveIdentityGroupIso_sectionImage
    (A : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
      (projectiveCommGroupScheme W).hom) :
    (G).groupObjectIsoSection (H)
      (nativeCyclicQuotientCurveIdentityGroupIso W V h n hu P Q P' Q' hP hQ hn hb hb')
      (𝟙 _) (nativeCyclicQuotientSectionImage W n hu P Q hn hb A) =
    nativeCyclicQuotientSectionImage V n hu P' Q' hn hb'
      (nativeCurveIdentitySectionEquiv W V h A) := by
  cases h
  change P = P' at hP
  change Q = Q' at hQ
  cases hP
  cases hQ
  apply Subtype.ext
  change _ ≫ 𝟙 _ = _
  exact Category.comp_id _

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotientCurveIdentityGroupIso
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotientCurveIdentityGroupIso_projection
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotientCurveIdentityGroupIso_sectionImage
