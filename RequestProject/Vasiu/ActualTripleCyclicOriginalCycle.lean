import RequestProject.Vasiu.ActualTripleCyclicOriginalMap
import RequestProject.Vasiu.ActualLocalizedCycleSpecThree

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualTripleSource
open StandardModularUniversalProjectiveCurve TwoPatchGroupReflection
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (P : Type) (s : P → actualStageRing R i) {U : Scheme} (A : AbelianSchemeCore U)
  (uP : ∀ a, Spec (.of (actualLocalizedFullRing R i (s a))) ⟶ U)
  (uPair : ∀ a b, Spec (.of (actualLocalizedFullRing R i (s a*s b))) ⟶ U)
  (hleft : ∀ a b, Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (s a) (s b))) ≫
    uP a = uPair a b)
  (hright : ∀ a b, Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i (s a) (s b))) ≫
    uP b = uPair a b)

private theorem cyclicOriginal_three_projections
    {X₁ X₂ X₃ S₁ S₂ S₃ : Scheme}
    (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (f₃ : X₃ ⟶ X₁)
    (q₁ : X₁ ⟶ S₁) (q₂ : X₂ ⟶ S₂) (q₃ : X₃ ⟶ S₃)
    (r₁ : S₁ ⟶ S₂) (r₂ : S₂ ⟶ S₃) (r₃ : S₃ ⟶ S₁)
    (h₁ : f₁ ≫ q₂ = q₁ ≫ r₁) (h₂ : f₂ ≫ q₃ = q₂ ≫ r₂)
    (h₃ : f₃ ≫ q₁ = q₃ ≫ r₃) :
    (f₁ ≫ f₂ ≫ f₃) ≫ q₁ = q₁ ≫ (r₁ ≫ r₂ ≫ r₃) := by
  calc
    _ = f₁ ≫ f₂ ≫ (q₃ ≫ r₃) := by rw [Category.assoc,Category.assoc,h₃]
    _ = f₁ ≫ (f₂ ≫ q₃) ≫ r₃ := by simp only [Category.assoc]
    _ = f₁ ≫ (q₂ ≫ r₂) ≫ r₃ := by rw [h₂]
    _ = (f₁ ≫ q₂) ≫ r₂ ≫ r₃ := by simp only [Category.assoc]
    _ = (q₁ ≫ r₁) ≫ r₂ ≫ r₃ := by rw [h₁]
    _ = _ := by simp only [Category.assoc]

theorem cycleOriginalMap_three (a b c : P) :
    cycleOriginalMap R i P s A uP uPair hleft hright a b c ≫
      cycleOriginalMap R i P s A uP uPair hleft hright b c a ≫
      cycleOriginalMap R i P s A uP uPair hleft hright c a b = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [Category.assoc,cycleOriginalMap_fst,Category.id_comp]
  · rw [Category.id_comp]
    have h := cyclicOriginal_three_projections
      (cycleOriginalMap R i P s A uP uPair hleft hright a b c)
      (cycleOriginalMap R i P s A uP uPair hleft hright b c a)
      (cycleOriginalMap R i P s A uP uPair hleft hright c a b)
      (pullback.snd A.hom (uTriple R i P s uPair a b c))
      (pullback.snd A.hom (uTriple R i P s uPair b c a))
      (pullback.snd A.hom (uTriple R i P s uPair c a b))
      (actualLocalizedFullCycleSpecIso R i (s a) (s b) (s c)).hom
      (actualLocalizedFullCycleSpecIso R i (s b) (s c) (s a)).hom
      (actualLocalizedFullCycleSpecIso R i (s c) (s a) (s b)).hom
      (cycleOriginalMap_snd R i P s A uP uPair hleft hright a b c)
      (cycleOriginalMap_snd R i P s A uP uPair hleft hright b c a)
      (cycleOriginalMap_snd R i P s A uP uPair hleft hright c a b)
    exact h.trans ((congrArg
      (fun f => pullback.snd A.hom (uTriple R i P s uPair a b c) ≫ f)
      (actualLocalizedFullCycleSpec_three R i (s a) (s b) (s c))).trans (Category.comp_id _))

end VasiuICM.ActualTripleSource
