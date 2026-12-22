import RequestProject.Vasiu.OriginalPointedEllipticCubicModel
import RequestProject.Vasiu.FilteredCubicNativeIso
import RequestProject.Vasiu.FilteredCubicNativeStructure
import RequestProject.Vasiu.FilteredCubicNativeCanonicalOrigin

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Pointed comparison with the actual native Weierstrass projective scheme.
The coefficient ring is literally Γ(T,⊤); the origin is the native group
origin. Compatibility with multiplication remains a separate assertion. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
attribute [local instance] MvPolynomial.gradedAlgebra

def HasPointedNativeWeierstrassModel {T : Scheme.{u}} [IsAffine T]
    (B : AbelianSchemeCore T) : Prop :=
  ∃ W : WeierstrassCurve Γ(T,⊤), W.IsElliptic ∧
    ∃ e : B.carrier ≅ WeierstrassCubic.projectiveScheme W,
      e.hom ≫ (WeierstrassCubic.structureMorphism W ≫ T.isoSpec.inv) = B.hom ∧
      B.one ≫ e.hom = T.toSpecΓ ≫ WeierstrassCubic.yOriginSection W

theorem pointedNativeWeierstrassModel_of_pointedEllipticCubicModel
    {T : Scheme.{u}} [IsAffine T] (B : AbelianSchemeCore T)
    (hmodel : HasPointedEllipticCubicModel B) : HasPointedNativeWeierstrassModel B := by
  obtain ⟨a1,a2,a3,a4,a6,g,hiso,hover,hpoint,hell⟩ := hmodel
  letI : IsIso g := hiso
  let W := filteredAffineWeierstrassCurve a1 a2 a3 a4 a6
  let e : B.carrier ≅ WeierstrassCubic.projectiveScheme W :=
    asIso g ≪≫ filteredCubicNativeProjectiveIso a1 a2 a3 a4 a6
  refine ⟨W,hell,e,?_,?_⟩
  · change (g ≫ filteredCubicToNativeProjective a1 a2 a3 a4 a6) ≫
        (WeierstrassCubic.structureMorphism W ≫ T.isoSpec.inv) = B.hom
    calc
      _ = g ≫ ((filteredCubicToNativeProjective a1 a2 a3 a4 a6 ≫
        WeierstrassCubic.structureMorphism W) ≫ T.isoSpec.inv) := by
          simp only [Category.assoc]
      _ = g ≫ (homogeneousCubicSchemeToSpec
          (filteredWeierstrassCubic a1 a2 a3 a4 a6)
          (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) ≫ T.isoSpec.inv) := by
        rw [filteredCubicToNativeProjective_over]
      _ = B.hom := by
        simpa only [homogeneousCubicSchemeToSpec,threeProjectiveSpaceOverAffine,
          Category.assoc] using hover
  · change B.one ≫ (g ≫ filteredCubicToNativeProjective a1 a2 a3 a4 a6) = _
    rw [← Category.assoc,hpoint]
    exact filteredCubicToNativeProjective_canonicalOrigin T a1 a2 a3 a4 a6

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.pointedNativeWeierstrassModel_of_pointedEllipticCubicModel
