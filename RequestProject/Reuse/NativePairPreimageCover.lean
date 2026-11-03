import RequestProject.Reuse.NativeChartIntersection
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

theorem pairNativeChart_sup (A : CommRingCat.{u}) (x y : A) :
    (pairLeftAffine A x y : (pairOpen A x y).toScheme.Opens) ⊔
      (pairRightAffine A x y : (pairOpen A x y).toScheme.Opens) = ⊤ := by
  change (pairOpen A x y).ι ⁻¹ᵁ (pairOpen A x y) = ⊤
  exact (pairOpen A x y).ι_preimage_self

theorem pairPreimageCover_sup (A : CommRingCat.{u}) (x y : A)
    {D : Scheme.{u}} (g : D ⟶ (pairOpen A x y).toScheme) :
    g ⁻¹ᵁ (pairLeftAffine A x y) ⊔ g ⁻¹ᵁ (pairRightAffine A x y) = ⊤ := by
  change g ⁻¹ᵁ ((pairLeftAffine A x y : (pairOpen A x y).toScheme.Opens) ⊔
      (pairRightAffine A x y : (pairOpen A x y).toScheme.Opens)) = ⊤
  rw [pairNativeChart_sup]
  rfl

theorem pairPreimageOverlap_eq (A : CommRingCat.{u}) (x y : A)
    {D : Scheme.{u}} (g : D ⟶ (pairOpen A x y).toScheme) :
    g ⁻¹ᵁ (pairOverlapAffine A x y) =
      g ⁻¹ᵁ (pairLeftAffine A x y) ⊓ g ⁻¹ᵁ (pairRightAffine A x y) := by
  rw [pairOverlap_eq_intersection]
  rfl
end VasiuICM
#print axioms VasiuICM.pairNativeChart_sup
#print axioms VasiuICM.pairPreimageCover_sup
#print axioms VasiuICM.pairPreimageOverlap_eq
