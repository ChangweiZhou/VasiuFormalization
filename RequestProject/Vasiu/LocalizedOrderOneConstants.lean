import RequestProject.Vasiu.OriginalOrderOneRelativeConstants
import RequestProject.Vasiu.OriginalOrderOneConstantsBaseChange
import RequestProject.Vasiu.LocalizedPositiveProjectiveComparison

/-! Produced normalization by the actual constant section 1, preserved by
all actual affine base changes into the same source neighborhood. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

theorem exists_localized_orderOne_constants_universal
    (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      let B := A.baseChange V.1.ι
      Function.Bijective (B.identityDivisorBaseConstants 1 ⊤) ∧
      ∀ (T : Scheme.{u}) [IsAffine T] (g : T ⟶ V.1.toScheme),
        Function.Bijective ((B.baseChange g).identityDivisorBaseConstants 1 ⊤) := by
  obtain ⟨V,hs,hdata⟩ := A.exists_localized_positive_projective_and_comparison s
  let B := A.baseChange V.1.ι
  letI : IsAffine V.1.toScheme := V.2
  letI : IsLocallyNoetherian V.1.toScheme :=
    isLocallyNoetherian_of_isOpenImmersion V.1.ι
  letI : IsNoetherianRing Γ(V.1,⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤,isAffineOpen_top V.1.toScheme⟩
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom V.1.ι)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom V.1.ι inferInstance
  letI := (hdata 0).1
  letI := (hdata 0).2.2.1
  have hB := B.identityDivisor_orderOne_relative_constants_bijective
    (fun K _ g => (hdata 0).2.2.2 (Spec (.of K)) g)
  refine ⟨V,hs,hB,?_⟩
  intro T _ g
  exact B.identityDivisor_orderOne_constants_bijective_of_baseChange g hB
    ((hdata 0).2.2.2 T g)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_orderOne_constants_universal
