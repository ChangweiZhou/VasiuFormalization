import RequestProject.Reuse.NativeAffineGlobalRestrictionImage
import RequestProject.Reuse.NativePairQuasiAffine
import RequestProject.Reuse.AtPrimeNativeGlobalRestrictionLocalization
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)
variable {D : Scheme} (g : D ⟶ (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme)
variable [IsFinite g]

theorem atPrimeNativeGlobalSpec_range :
    let A := CommRingCat.of (Localization.AtPrime q)
    letI := finitePairSource_quasiAffine A x y g
    D.toSpecΓ.opensRange =
      (nativeGlobalSpecMap A (g ≫ (pairOpen A x y).ι)) ⁻¹ᵁ (pairOpen A x y) := by
  let A := CommRingCat.of (Localization.AtPrime q)
  letI := finitePairSource_quasiAffine A x y g
  have hx := nativeAffineGlobalRestriction_image
    ⟨g ⁻¹ᵁ pairLeftAffine A x y, (pairLeftAffine A x y).2.preimage g⟩
    (nativeSpecSectionMap A (g ≫ (pairOpen A x y).ι) ⊤ x)
    (atPrimeNativeLeftGlobalRestriction_isLocalization R q x y g)
  have hy := nativeAffineGlobalRestriction_image
    ⟨g ⁻¹ᵁ pairRightAffine A x y, (pairRightAffine A x y).2.preimage g⟩
    (nativeSpecSectionMap A (g ≫ (pairOpen A x y).ι) ⊤ y)
    (atPrimeNativeRightGlobalRestriction_isLocalization R q x y g)
  have hcover := pairPreimageCover_sup A x y g
  change D.toSpecΓ.opensRange = (nativeGlobalSpecMap A (g ≫ (pairOpen A x y).ι)) ⁻¹ᵁ (pairOpen A x y)
  rw [← Scheme.Hom.image_top_eq_opensRange]
  have himagecover := congrArg (fun V : D.Opens => D.toSpecΓ ''ᵁ V) hcover
  apply himagecover.symm.trans
  have himage : D.toSpecΓ ''ᵁ (g ⁻¹ᵁ pairLeftAffine A x y ⊔ g ⁻¹ᵁ pairRightAffine A x y) =
      D.toSpecΓ ''ᵁ (g ⁻¹ᵁ pairLeftAffine A x y) ⊔ D.toSpecΓ ''ᵁ (g ⁻¹ᵁ pairRightAffine A x y) := by
    apply TopologicalSpace.Opens.ext
    exact Set.image_union _ _ _
  exact himage.trans ((congrArg₂ (· ⊔ ·) hx hy).trans rfl)
end VasiuICM
#print axioms VasiuICM.atPrimeNativeGlobalSpec_range
