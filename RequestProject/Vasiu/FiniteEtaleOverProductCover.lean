import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.CategoryTheory.MorphismProperty.Limits

/-! The literal product over the SAME base of two finite étale surjective
covers is again such a cover. No pointwise pullback criterion, quotient or
descended group structure is supplied. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {S X₁ X₂ Y₁ Y₂ : Scheme.{u}}
variable (f₁ : X₁ ⟶ S) (f₂ : X₂ ⟶ S) (g₁ : Y₁ ⟶ S) (g₂ : Y₂ ⟶ S)
variable (q₁ : X₁ ⟶ Y₁) (q₂ : X₂ ⟶ Y₂)
variable (h₁ : q₁ ≫ g₁ = f₁) (h₂ : q₂ ≫ g₂ = f₂)

def finiteEtaleOverProductMap : pullback f₁ f₂ ⟶ pullback g₁ g₂ :=
  pullback.map f₁ f₂ g₁ g₂ q₁ q₂ (𝟙 S)
    ((Category.comp_id _).trans h₁.symm) ((Category.comp_id _).trans h₂.symm)

@[reassoc] theorem finiteEtaleOverProductMap_fst :
    finiteEtaleOverProductMap f₁ f₂ g₁ g₂ q₁ q₂ h₁ h₂ ≫ pullback.fst g₁ g₂ =
      pullback.fst f₁ f₂ ≫ q₁ := by
  unfold finiteEtaleOverProductMap pullback.map
  exact pullback.lift_fst _ _ _

@[reassoc] theorem finiteEtaleOverProductMap_snd :
    finiteEtaleOverProductMap f₁ f₂ g₁ g₂ q₁ q₂ h₁ h₂ ≫ pullback.snd g₁ g₂ =
      pullback.snd f₁ f₂ ≫ q₂ := by
  unfold finiteEtaleOverProductMap pullback.map
  exact pullback.lift_snd _ _ _

instance finiteEtaleOverProductMap_isFinite [IsFinite q₁] [IsFinite q₂] :
    IsFinite (finiteEtaleOverProductMap f₁ f₂ g₁ g₂ q₁ q₂ h₁ h₂) :=
  MorphismProperty.pullback_map (P := @IsFinite) inferInstance inferInstance h₁.symm h₂.symm

instance finiteEtaleOverProductMap_etale [Etale q₁] [Etale q₂] :
    Etale (finiteEtaleOverProductMap f₁ f₂ g₁ g₂ q₁ q₂ h₁ h₂) :=
  MorphismProperty.pullback_map (P := @Etale) inferInstance inferInstance h₁.symm h₂.symm

instance finiteEtaleOverProductMap_surjective [Surjective q₁] [Surjective q₂] :
    Surjective (finiteEtaleOverProductMap f₁ f₂ g₁ g₂ q₁ q₂ h₁ h₂) :=
  MorphismProperty.pullback_map (P := @Surjective) inferInstance inferInstance h₁.symm h₂.symm

instance finiteEtaleOverProductMap_epi [Etale q₁] [Etale q₂]
    [Surjective q₁] [Surjective q₂] :
    Epi (finiteEtaleOverProductMap f₁ f₂ g₁ g₂ q₁ q₂ h₁ h₂) :=
  Flat.epi_of_flat_of_surjective _

end VasiuICM
#print axioms VasiuICM.finiteEtaleOverProductMap_isFinite
#print axioms VasiuICM.finiteEtaleOverProductMap_etale
#print axioms VasiuICM.finiteEtaleOverProductMap_surjective
#print axioms VasiuICM.finiteEtaleOverProductMap_epi
