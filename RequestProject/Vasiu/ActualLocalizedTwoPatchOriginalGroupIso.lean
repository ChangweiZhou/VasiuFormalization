import RequestProject.Vasiu.ActualLocalizedSameOriginalProductReadbacks
import RequestProject.Vasiu.ActualLocalizedCanonicalGroupOverlap

/-! Two independent actual one-patch outputs of the SAME original abelian
scheme acquire a genuine operation-compatible overlap isomorphism after one
common actual refinement. No input overlap isomorphism, gluing, finite-cover
extension, or purity assertion is present. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve TwoPatchGroupReflection
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (s₀ s₁ : actualStageRing R i)
  {U : Scheme} (A : AbelianSchemeCore U)
  (u₀ : Spec (.of (actualLocalizedFullRing R i s₀)) ⟶ U)
  (u₁ : Spec (.of (actualLocalizedFullRing R i s₁)) ⟶ U)
  (u : Spec (.of (actualLocalizedFullRing R i (s₀*s₁))) ⟶ U)
  (h₀ : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i s₀ s₁)) ≫ u₀ = u)
  (h₁ : Spec.map (CommRingCat.ofHom (actualLocalizedFullProductRight R i s₀ s₁)) ≫ u₁ = u)

/-- Literal common-original-group overlap of independently produced patches. -/
theorem exists_actualLocalized_twoPatch_original_group_iso
    (M₀ : ActualLocalizedAbelianModel R i s₀ (A.baseChange u₀))
    (M₁ : ActualLocalizedAbelianModel R i s₁ (A.baseChange u₁)) :
    ∃ D : ActualLocalizedAbelianCommonStage M₀ M₁,
      let k := actualLocalizedIdentityIndex R i D.stage
      let G0 := canonicalLocalizedNormalizedModel R i (s₀*s₁) D.stage D.firstProductModel
      let H0 := canonicalLocalizedNormalizedModel R i (s₀*s₁) D.stage D.secondProductModel
      let rG0 := canonicalLocalizedNormalizedReadback R i (s₀*s₁) D.stage
        D.firstProductModel (A.baseChange u) (D.firstOriginalProductMap h₀)
        (D.firstOriginalProductReadback h₀)
      let rH0 := canonicalLocalizedNormalizedReadback R i (s₀*s₁) D.stage
        D.secondProductModel (A.baseChange u) (D.secondOriginalProductMap h₁)
        (D.secondOriginalProductReadback h₁)
      ∃ l : Under D.stage.right,
        let b := actualLocalizedRefinedProjection R i (s₀*s₁) D.stage k l
        let v := actualLocalizedFullToRefined R i (s₀*s₁) D.stage k l
        let hw := (actualLocalizedFullToRefined_projection R i (s₀*s₁) D.stage k l).symm
        let G' := G0.baseChange b
        let H' := H0.baseChange b
        let qG' := Readback.targetLiftOfEqMap rG0 v b hw
        let qH' := Readback.targetLiftOfEqMap rH0 v b hw
        ∃ e : G'.carrier ≅ H'.carrier,
          qG' ≫ e.hom = qH' ∧ qH' ≫ e.inv = qG' ∧
          ∃ ho : e.hom ≫ H'.hom = G'.hom,
            G'.one ≫ e.hom = H'.one ∧
            G'.inv ≫ e.hom = e.hom ≫ H'.inv ∧
            G'.mul ≫ e.hom = pullback.map G'.hom G'.hom H'.hom H'.hom
              e.hom e.hom (𝟙 _) (by simpa using! ho.symm) (by simpa using! ho.symm) ≫ H'.mul := by
  have hD : Nonempty (ActualLocalizedAbelianCommonStage
      (R := R) (i := i) (s₀ := s₀) (s₁ := s₁)
      (A₀ := A.baseChange u₀) (A₁ := A.baseChange u₁) M₀ M₁) :=
    nonempty_actualLocalizedAbelianCommonStage
      (R := R) (i := i) (s₀ := s₀) (s₁ := s₁)
      (A₀ := A.baseChange u₀) (A₁ := A.baseChange u₁) M₀ M₁
  let D : ActualLocalizedAbelianCommonStage
      (R := R) (i := i) (s₀ := s₀) (s₁ := s₁)
      (A₀ := A.baseChange u₀) (A₁ := A.baseChange u₁) M₀ M₁ := Classical.choice hD
  refine ⟨D,?_⟩
  have result := exists_actualLocalized_canonical_group_overlap_iso R i (s₀*s₁) D.stage
    D.firstProductModel D.secondProductModel (A.baseChange u)
    (D.firstOriginalProductMap h₀) (D.secondOriginalProductMap h₁)
    (D.firstOriginalProductReadback h₀) (D.secondOriginalProductReadback h₁)
    (D.firstOriginalProduct_isPullback h₀) (D.secondOriginalProduct_isPullback h₁)
  exact result

end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.exists_actualLocalized_twoPatch_original_group_iso
