import RequestProject.Vasiu.TargetMSourceFaithful
import RequestProject.Conditional.GenericLevelComparison

/-!
# The corrected target input from an independent full generic tower

The full generic comparison is constructed by the inverse-limit universal
property. The independent generic object and its compatible finite-level
projections remain explicit inputs. Its prescribed Hecke action must still
be proved compatible with the constructed comparison. This theorem does not
construct the canonical Shimura generic tower or healthy-regular extension.
-/

noncomputable section
namespace VasiuICM
open AlgebraicGeometry CategoryTheory
open ICMGeometry FiniteLevel

namespace TargetMSourceFaithfulInput
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {O : Type} [CommRing O] {T : HealthyRegularTestClass O}
  (X : FullHeckeICM.FullPrimeToPICM Γ O T)
  {V : Scheme.{0}} (v : V ⟶ genericBase O)
  (p : ∀ H : CompactOpenSubgroup Γ, V ⟶ genericFibre (X.levels H).structMor)
  (hp : ∀ H, p H ≫ genericFibreStruct (X.levels H).structMor = v)
  (hptrans : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄
    (h : H₁.toSubgroup ≤ H₂.toSubgroup), p H₁ ≫ X.levels.genericTransition h = p H₂)
  (hV : IsLimitOfGenericLevels X.levels v p)

/-- The supplied generic tower, rather than a supplied full generic
isomorphism, constructs the comparison used by the corrected endpoint. -/
def ofGenericLimit (σ : Γ →* AutOver v)
    (hσ : ∀ γ : Γ,
      genericFibreMap (X.action γ).toHom (AutOver.toHom_over (X.action γ)) ≫
          (genericLevelIso X.baseLevel X.isLimitOfLevels hp hptrans hV).hom =
        (genericLevelIso X.baseLevel X.isLimitOfLevels hp hptrans hV).hom ≫
          (σ γ).toHom) :
    TargetMSourceFaithfulInput Γ O T V v where
  fullTower := X
  genericIso := genericLevelIso X.baseLevel X.isLimitOfLevels hp hptrans hV
  genericIso_over := genericLevelIso_over X.baseLevel X.isLimitOfLevels hp hptrans hV
  genericAction := σ
  genericIso_equivariant := hσ

/-- The constructed full generic identification has exactly the prescribed
finite projections; it is not an identification with a single finite level. -/
theorem ofGenericLimit_genericIso_proj (σ : Γ →* AutOver v)
    (hσ : ∀ γ : Γ,
      genericFibreMap (X.action γ).toHom (AutOver.toHom_over (X.action γ)) ≫
          (genericLevelIso X.baseLevel X.isLimitOfLevels hp hptrans hV).hom =
        (genericLevelIso X.baseLevel X.isLimitOfLevels hp hptrans hV).hom ≫
          (σ γ).toHom)
    (H : CompactOpenSubgroup Γ) :
    (ofGenericLimit X v p hp hptrans hV σ hσ).genericIso.hom ≫ p H =
      X.levels.genericProj H :=
  genericLevelIso_proj X.baseLevel X.isLimitOfLevels hp hptrans hV H

/-- The source-faithful endpoint applies to the constructed full generic
comparison, with all remaining application obligations still explicit. -/
theorem ofGenericLimit_conclusion (σ : Γ →* AutOver v)
    (hσ : ∀ γ : Γ,
      genericFibreMap (X.action γ).toHom (AutOver.toHom_over (X.action γ)) ≫
          (genericLevelIso X.baseLevel X.isLimitOfLevels hp hptrans hV).hom =
        (genericLevelIso X.baseLevel X.isLimitOfLevels hp hptrans hV).hom ≫
          (σ γ).toHom) :
    TargetMConclusionSourceFaithful (ofGenericLimit X v p hp hptrans hV σ hσ) :=
  targetMSpine_sourceFaithful _

end TargetMSourceFaithfulInput
end VasiuICM
