import RequestProject.Vasiu.ActualPairOriginalOverComparison
import RequestProject.Vasiu.ActualLocalizedOverlapIsoDescent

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

/-- Only the ground morphism is named, not a refined group carrier. -/
def actualPairSchemeLeftHom :=
  pullback.snd D.firstProductModel.hom (canonicalLocalizedNormalizationMap R i (s₀*s₁) D.stage)

def actualPairSchemeRightHom :=
  pullback.snd D.secondProductModel.hom (canonicalLocalizedNormalizationMap R i (s₀*s₁) D.stage)

set_option genInjectivity false in
/-- Skinny scheme data: actual later index, literal pullback iso, exact full
readback and ground. No refined AbelianSchemeCore or group certificate. -/
structure ActualPairSchemeOverlap where
  later : Under D.stage.right
  iso :
    pullback (actualPairSchemeLeftHom M₀ M₁ D)
      (actualLocalizedRefinedProjection R i (s₀*s₁) D.stage
        (actualLocalizedIdentityIndex R i D.stage) later) ≅
    pullback (actualPairSchemeRightHom M₀ M₁ D)
      (actualLocalizedRefinedProjection R i (s₀*s₁) D.stage
        (actualLocalizedIdentityIndex R i D.stage) later)
  full_readback :
    actualLocalizedRefinedObjectMap R i (s₀*s₁) D.stage
      (actualLocalizedIdentityIndex R i D.stage) later (actualPairSchemeLeftHom M₀ M₁ D) ≫ iso.hom =
    (actualPairOriginalSchemeIso h₀ h₁ M₀ M₁ D).hom ≫
      actualLocalizedRefinedObjectMap R i (s₀*s₁) D.stage
        (actualLocalizedIdentityIndex R i D.stage) later (actualPairSchemeRightHom M₀ M₁ D)
  ground : iso.hom ≫ pullback.snd _ _ = pullback.snd _ _

theorem nonempty_actualPairSchemeOverlap :
    Nonempty (ActualPairSchemeOverlap h₀ h₁ M₀ M₁ D) := by
  letI : IsProper (actualPairSchemeLeftHom M₀ M₁ D) := by
    dsimp only [actualPairSchemeLeftHom]
    infer_instance
  letI : Smooth (actualPairSchemeLeftHom M₀ M₁ D) := by
    dsimp only [actualPairSchemeLeftHom]
    infer_instance
  letI : IsProper (actualPairSchemeRightHom M₀ M₁ D) := by
    dsimp only [actualPairSchemeRightHom]
    infer_instance
  letI : Smooth (actualPairSchemeRightHom M₀ M₁ D) := by
    dsimp only [actualPairSchemeRightHom]
    infer_instance
  obtain ⟨l,e,hr,hg⟩ := exists_actualLocalized_overlap_iso R i (s₀*s₁) D.stage
    (actualLocalizedIdentityIndex R i D.stage)
    (actualPairSchemeLeftHom M₀ M₁ D) (actualPairSchemeRightHom M₀ M₁ D)
    (actualPairOriginalSchemeIso h₀ h₁ M₀ M₁ D) (actualPairOriginalSchemeIso_ground h₀ h₁ M₀ M₁ D)
  exact ⟨⟨l,e,hr,hg⟩⟩

/-- D is chosen independently before the lower scheme-only descent. -/
theorem exists_actualPairSchemeOverlap :
    ∃ D : ActualLocalizedAbelianCommonStage
      (R := R) (i := i) (s₀ := s₀) (s₁ := s₁)
      (A₀ := A.baseChange u₀) (A₁ := A.baseChange u₁) M₀ M₁,
      Nonempty (ActualPairSchemeOverlap h₀ h₁ M₀ M₁ D) := by
  have hD : Nonempty (ActualLocalizedAbelianCommonStage
      (R := R) (i := i) (s₀ := s₀) (s₁ := s₁)
      (A₀ := A.baseChange u₀) (A₁ := A.baseChange u₁) M₀ M₁) :=
    nonempty_actualLocalizedAbelianCommonStage
      (R := R) (i := i) (s₀ := s₀) (s₁ := s₁)
      (A₀ := A.baseChange u₀) (A₁ := A.baseChange u₁) M₀ M₁
  let D := Classical.choice hD
  exact ⟨D, nonempty_actualPairSchemeOverlap h₀ h₁ M₀ M₁ D⟩

end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.nonempty_actualPairSchemeOverlap
#print axioms VasiuICM.ActualStageAtlas.exists_actualPairSchemeOverlap
