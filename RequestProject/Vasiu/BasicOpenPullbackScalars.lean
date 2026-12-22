import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Restrict

/-! Actual open base-change image and scalar maps.
No quasicoherence, finiteness, or cohomology conclusion is assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

/-- The actual pullback projection has exactly the desired open image. -/
theorem openPullback_image_top {X S : Scheme.{u}} (p : X ⟶ S) (V : S.Opens) :
    (pullback.fst p V.ι) ''ᵁ (⊤ : (pullback p V.ι).Opens) = p ⁻¹ᵁ V := by
  simpa only [Scheme.Hom.preimage_top, Scheme.Opens.ι_image_top] using!
    (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
      (IsPullback.of_hasPullback p V.ι).flip (⊤ : V.toScheme.Opens))

/-- Inverse open-immersion app maps commute with the actual structure map.
Image opens are retained literally so this statement has no hidden transports. -/
theorem openPullback_appIso_inv_square {X S : Scheme.{u}} (p : X ⟶ S)
    (V : S.Opens) :
    let f := pullback.fst p V.ι
    let q := pullback.snd p V.ι
    let h : f ''ᵁ ⊤ ≤ p ⁻¹ᵁ (V.ι ''ᵁ ⊤) := by
      rw [V.ι_image_top, openPullback_image_top]
    (V.ι.appIso ⊤).inv ≫ p.appLE (V.ι ''ᵁ ⊤) (f ''ᵁ ⊤) h =
      q.appTop ≫ (f.appIso ⊤).inv := by
  dsimp only
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  simp only [Scheme.Hom.app_eq_appLE, Scheme.Hom.appIso_hom',
    Scheme.Hom.appLE_comp_appLE, pullback.condition]
  rfl

/-- Element form, including the actual coefficient-ring transport. -/
theorem openPullback_appIso_inv_scalar {X S : Scheme.{u}} (p : X ⟶ S)
    (V : S.Opens) (d : Γ(V,⊤)) :
    let f := pullback.fst p V.ι
    let q := pullback.snd p V.ι
    let h : f ''ᵁ ⊤ ≤ p ⁻¹ᵁ (V.ι ''ᵁ ⊤) := by
      rw [V.ι_image_top, openPullback_image_top]
    (f.appIso ⊤).inv (q.appTop d) =
      p.appLE (V.ι ''ᵁ ⊤) (f ''ᵁ ⊤) h ((V.ι.appIso ⊤).inv d) := by
  exact (congrArg (fun k => k d) (openPullback_appIso_inv_square p V)).symm

/-- The exact appLE algebra used by the tensor-section theorem is already
native localization at r; no scalar-equivalence transport is needed here. -/
theorem basicOpen_appLE_isLocalization {S : Scheme.{u}} [IsAffine S]
    (r : Γ(S,⊤)) :
    letI : Algebra Γ(S,⊤) Γ(S.basicOpen r,⊤) :=
      ((S.basicOpen r).ι.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    IsLocalization.Away r Γ(S.basicOpen r,⊤) := by
  have he : (S.basicOpen r).ι.appLE ⊤ ⊤ (by simp) =
      (S.basicOpen r).ι.appTop := (S.basicOpen r).ι.appLE_eq_app
  rw [he]
  exact Γ_restrict_isLocalization S r

end VasiuICM
#print axioms VasiuICM.openPullback_image_top
#print axioms VasiuICM.openPullback_appIso_inv_square
#print axioms VasiuICM.openPullback_appIso_inv_scalar
#print axioms VasiuICM.basicOpen_appLE_isLocalization
