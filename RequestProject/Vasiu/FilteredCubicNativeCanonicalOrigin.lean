import RequestProject.Vasiu.FilteredCubicNativeZeroSection
import RequestProject.Vasiu.WeierstrassCubicOriginSectionComparison

/-! The actual native group origin, not an unspecified chosen zero section. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

theorem filteredCubicToNativeProjective_canonicalOrigin (U : Scheme.{u})
    (a1 a2 a3 a4 a6 : Γ(U,⊤)) :
    filteredCubicInfinity U a1 a2 a3 a4 a6 ≫
      filteredCubicToNativeProjective a1 a2 a3 a4 a6 =
    U.toSpecΓ ≫ WeierstrassCubic.yOriginSection
      (filteredAffineWeierstrassCurve a1 a2 a3 a4 a6) := by
  rw [WeierstrassCubic.yOriginSection_eq_zeroSection]
  exact filteredCubicToNativeProjective_zeroSection U a1 a2 a3 a4 a6

end VasiuICM
#print axioms VasiuICM.filteredCubicToNativeProjective_canonicalOrigin
