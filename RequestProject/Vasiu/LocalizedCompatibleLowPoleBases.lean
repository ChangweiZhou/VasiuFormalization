import RequestProject.Vasiu.LocalizedLowOrderQuotientBasesConstants
import RequestProject.Vasiu.CompatibleLowPoleBasisData

/-! Actual compatible 1,x,y bases on one produced original-family open
restriction, with no section basis, quotient basis or normalization premise. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Module
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

theorem exists_localized_compatible_lowPole_bases (s : Spec (.of R)) :
    ∃ (V : (Spec (.of R)).affineOpens) (hs : s ∈ V.1),
      ∃ r : Γ(V.1,⊤), (⟨s,hs⟩ : V.1.toScheme) ∈ V.1.toScheme.basicOpen r ∧
        HasCompatibleLowPoleBases
          ((A.baseChange V.1.ι).baseChange (V.1.toScheme.basicOpen r).ι) := by
  obtain ⟨V,hs,r,hr,hconst,q12,q23⟩ :=
    A.exists_localized_lowOrder_quotient_bases_and_constants s
  let B := A.baseChange V.1.ι
  let C := B.baseChange (V.1.toScheme.basicOpen r).ι
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom V.1.ι)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom V.1.ι inferInstance
  letI : SmoothOfRelativeDimension 1 C.hom := by
    change SmoothOfRelativeDimension 1
      (CategoryTheory.Limits.pullback.snd B.hom (V.1.toScheme.basicOpen r).ι)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      B.hom (V.1.toScheme.basicOpen r).ι inferInstance
  exact ⟨V,hs,r,hr,C.has_compatible_lowPole_bases_of_quotients hconst q12 q23⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_compatible_lowPole_bases
