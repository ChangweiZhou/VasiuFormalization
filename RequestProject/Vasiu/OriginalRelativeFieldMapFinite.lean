import RequestProject.Vasiu.OverMorphismBaseChange
import RequestProject.Vasiu.OriginalIdentityComplementBaseChange
import RequestProject.Vasiu.OriginalFieldFiniteFromIdentityComplement

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {S Y : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Every field base change of the SAME original map is finite, using the
exact inverse image of the original identity complement. No independently
constructed field coefficients or field projective map enter this theorem. -/
theorem overMorphismBaseChange_isFinite_of_identityComplement_preimage
    (q : Y ⟶ S) [IsSeparated q] (g : A.carrier ⟶ Y)
    (hover : g ≫ q = A.hom) (W : Y.Opens)
    (hW : g ⁻¹ᵁ W = A.identityComplement)
    {K : Type u} [Field K] (f : Spec (.of K) ⟶ S) :
    IsFinite (overMorphismBaseChange A.hom q g hover f) := by
  let B := A.baseChange f
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd A.hom f)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom f inferInstance
  letI : IsSeparated (pullback.snd q f) :=
    MorphismProperty.pullback_snd q f inferInstance
  apply B.isFinite_of_identityComplement_preimage_of_field (pullback.snd q f)
    (overMorphismBaseChange A.hom q g hover f)
    (overMorphismBaseChange_snd A.hom q g hover f)
    ((pullback.fst q f) ⁻¹ᵁ W)
  rw [← Scheme.Hom.comp_preimage,overMorphismBaseChange_fst,
    Scheme.Hom.comp_preimage,hW,A.identityComplement_baseChange]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.overMorphismBaseChange_isFinite_of_identityComplement_preimage
