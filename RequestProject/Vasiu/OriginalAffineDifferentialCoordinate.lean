import RequestProject.Vasiu.OriginalAffineDifferentialEquiv
import RequestProject.Vasiu.ModuleLocalHomFrame
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Source-only: the SAME original global differential supplies the actual
algebraic affine coordinate; original structural actions are derived. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite

namespace VasiuICM

variable {K : Type u} [CommRing K] {X : Scheme.{u}}

/-- Exact original structural map for the sections algebra. -/
theorem originalAffine_structural_eq (f : X ⟶ Spec (.of K))
    (W : X.Opens) (hW : IsAffineOpen W) :
    letI := f.sectionsAlgebra W
    Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, W))) = hW.fromSpec ≫ f := by
  letI := f.sectionsAlgebra W
  change Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appLE ⊤ W le_top) = _
  rw [Spec.map_comp]
  have hs := IsAffineOpen.SpecMap_appLE_fromSpec f
    (isAffineOpen_top (Spec (.of K))) hW (show W ≤ f ⁻¹ᵁ ⊤ by simp)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at hs
  exact hs

/-- Smoothness of the actual Spec of the original affine section ring, not
a supplied algebraic replacement or structural-map compatibility. -/
theorem originalAffine_structural_smooth (f : X ⟶ Spec (.of K))
    [SmoothOfRelativeDimension 1 f] (W : X.Opens) (hW : IsAffineOpen W) :
    letI := f.sectionsAlgebra W
    SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, W)))) := by
  letI := f.sectionsAlgebra W
  rw [originalAffine_structural_eq f W hW]
  have h : SmoothOfRelativeDimension (0 + 1) (hW.fromSpec ≫ f) := inferInstance
  simpa only [Nat.zero_add] using! h

/-- Coordinate in the SAME supplied global frame ω, on the actual affine
section ring with the original structural K-action. -/
def originalAffineDifferentialCoordinate (f : X ⟶ Spec (.of K))
    (ω : Γ(f.kaehler, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (W : X.Opens) (hW : IsAffineOpen W) :
    letI := f.sectionsAlgebra W
    Ω[Γ(X, W)⁄K] ≃ₗ[Γ(X, W)] Γ(X, W) := by
  letI := f.sectionsAlgebra W
  exact (affineKaehlerSectionsEquiv f W hW).trans
    (Scheme.Modules.frameSectionsEquiv ω hω
      (Over.mk (homOfLE (show W ≤ ⊤ from le_top)))).symm

theorem originalAffineDifferentialCoordinate_symm_one
    (f : X ⟶ Spec (.of K))
    (ω : Γ(f.kaehler, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (W : X.Opens) (hW : IsAffineOpen W) :
    (originalAffineDifferentialCoordinate f ω hω W hW).symm 1 =
      (affineKaehlerSectionsEquiv f W hW).symm
        (f.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω) := by
  letI := f.sectionsAlgebra W
  change (affineKaehlerSectionsEquiv f W hW).symm
    (Scheme.Modules.frameSectionsEquiv ω hω
      (Over.mk (homOfLE (show W ≤ ⊤ from le_top))) 1) = _
  exact congrArg (affineKaehlerSectionsEquiv f W hW).symm
    ((Scheme.Modules.frameSectionsEquiv_apply ω hω
      (Over.mk (homOfLE (show W ≤ ⊤ from le_top))) (1 : Γ(X, W))).trans
        (one_smul Γ(X, W)
          (f.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω)))

/-- The coefficient reconstructs the actual sheaf differential using the
literal restriction of ω, not an independently selected unit multiple. -/
theorem originalAffineDifferentialCoordinate_D_reconstruct
    (f : X ⟶ Spec (.of K))
    (ω : Γ(f.kaehler, ⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (W : X.Opens) (hW : IsAffineOpen W) (b : Γ(X, W)) :
    letI := f.sectionsAlgebra W
    originalAffineDifferentialCoordinate f ω hω W hW (KaehlerDifferential.D K Γ(X, W) b) •
      f.kaehler.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op ω =
      affineKaehlerSectionsEquiv f W hW (KaehlerDifferential.D K Γ(X, W) b) := by
  letI := f.sectionsAlgebra W
  let E := Scheme.Modules.frameSectionsEquiv ω hω
    (Over.mk (homOfLE (show W ≤ ⊤ from le_top)))
  let d := affineKaehlerSectionsEquiv f W hW (KaehlerDifferential.D K Γ(X, W) b)
  exact (Scheme.Modules.frameSectionsEquiv_apply ω hω
    (Over.mk (homOfLE (show W ≤ ⊤ from le_top))) (E.symm d)).symm.trans
      (E.apply_symm_apply d)

end VasiuICM

#print axioms VasiuICM.originalAffine_structural_smooth
#print axioms VasiuICM.originalAffineDifferentialCoordinate_symm_one
#print axioms VasiuICM.originalAffineDifferentialCoordinate_D_reconstruct
