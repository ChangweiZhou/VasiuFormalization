import Mathlib.AlgebraicGeometry.AffineScheme
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
/-- Uniqueness after the canonical affinization map, for affine targets only. -/
theorem nativeAffinization_hom_ext {D Y : Scheme.{u}} [IsAffine Y]
    {F G : Spec Γ(D,⊤) ⟶ Y}
    (h : D.toSpecΓ ≫ F = D.toSpecΓ ≫ G) : F = G := by
  apply ext_of_isAffine
  have ha := congrArg (fun f => f.appTop) h
  change F.appTop ≫ D.toSpecΓ.appTop = G.appTop ≫ D.toSpecΓ.appTop at ha
  rw [Scheme.toSpecΓ_appTop] at ha
  exact (cancel_mono (Scheme.ΓSpecIso Γ(D,⊤)).hom).mp ha
end VasiuICM
#print axioms VasiuICM.nativeAffinization_hom_ext
