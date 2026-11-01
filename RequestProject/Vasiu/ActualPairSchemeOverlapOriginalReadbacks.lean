import RequestProject.Vasiu.ActualPairSchemeOverlap

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve TwoPatchGroupReflection
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {s₀ s₁ : actualStageRing R i} {U : Scheme} {A : AbelianSchemeCore U}
  {u₀ : Spec (.of (actualLocalizedFullRing R i s₀)) ⟶ U}
  {u₁ : Spec (.of (actualLocalizedFullRing R i s₁)) ⟶ U}
  {u : Spec (.of (actualLocalizedFullRing R i (s₀*s₁))) ⟶ U}
  (h₀ : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s₀ s₁)) ≫ u₀ = u)
  (h₁ : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s₀ s₁)) ≫ u₁ = u)
  (M₀ : ActualLocalizedAbelianModel R i s₀ (A.baseChange u₀))
  (M₁ : ActualLocalizedAbelianModel R i s₁ (A.baseChange u₁))
  (D : ActualLocalizedAbelianCommonStage
    (R := R) (i := i) (s₀ := s₀) (s₁ := s₁)
    (A₀ := A.baseChange u₀) (A₁ := A.baseChange u₁) M₀ M₁)

namespace ActualPairSchemeOverlap
variable {h₀ h₁ M₀ M₁ D}
  (W : ActualPairSchemeOverlap
    (R := R) (i := i) (s₀ := s₀) (s₁ := s₁) (U := U)
    (A := A) (u₀ := u₀) (u₁ := u₁) (u := u) h₀ h₁ M₀ M₁ D)

/-- The original A restriction followed by the actual later-stage object map. -/
def leftOriginalMap :=
  actualPairOverLeftOriginalMap h₀ M₀ M₁ D ≫
    actualLocalizedRefinedObjectMap R i (s₀*s₁) D.stage
      (actualLocalizedIdentityIndex R i D.stage) W.later
      (actualPairSchemeLeftHom M₀ M₁ D)

def rightOriginalMap :=
  actualPairOverRightOriginalMap h₁ M₀ M₁ D ≫
    actualLocalizedRefinedObjectMap R i (s₀*s₁) D.stage
      (actualLocalizedIdentityIndex R i D.stage) W.later
      (actualPairSchemeRightHom M₀ M₁ D)

theorem hom_original_readback : W.leftOriginalMap ≫ W.iso.hom = W.rightOriginalMap := by
  dsimp only [leftOriginalMap, rightOriginalMap]
  rw [Category.assoc, W.full_readback, ← Category.assoc,
    actualPairOriginalSchemeIso_hom_readback h₀ h₁ M₀ M₁ D]

theorem inv_original_readback : W.rightOriginalMap ≫ W.iso.inv = W.leftOriginalMap := by
  rw [← W.hom_original_readback, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end ActualPairSchemeOverlap
end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ActualPairSchemeOverlap.hom_original_readback
#print axioms VasiuICM.ActualStageAtlas.ActualPairSchemeOverlap.inv_original_readback
