import RequestProject.Conditional.FullPrimeToPSourceConclusion
import RequestProject.Conditional.LevelProjectionProEtale

/-!
# Construct the corrected source conclusion from the actual quotient tower

The finite-transition presentations required by the conclusion already follow
from the actual inverse-limit universal property and the smooth finite-level
tower. This module uses that geometric producer to remove presentation data
from the caller's input. No Mathlib smoothness of the full model or finite
extension property is needed.
-/

noncomputable section
namespace VasiuICM.FullHeckeICM.FullPrimeToPICM
open AlgebraicGeometry CategoryTheory
open VasiuICM.ICMGeometry VasiuICM.FiniteLevel

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {O : Type} [CommRing O] {T : HealthyRegularTestClass O}
  (X : FullPrimeToPICM Γ O T)

/-- The actual inverse-limit projection retains the actual finite étale tower
below the chosen compact-open level. The presentation is constructed. -/
def quotientPresentation {H : CompactOpenSubgroup Γ}
    (hH : H.toSubgroup ≤ X.baseLevel.toSubgroup) :
    ProEtale.FiniteTransitionProEtaleCoverData (X.levels H).proj :=
  finiteTransitionPresentation_proj_of_le X.levels X.isSmoothTower
    X.isLimitOfLevels hH

/-- No quotient-presentation hypothesis remains: the existing actual limit
construction supplies it at every sufficiently small finite level. The exact
full generic comparison and its equivariance remain genuine source inputs. -/
def sourceConclusion (V : Scheme.{0}) (v : V ⟶ genericBase O)
    (e : genericFibre X.modelStructure ≅ V)
    (he : e.hom ≫ v = genericFibreStruct X.modelStructure)
    (genericAction : Γ →* AutOver v)
    (equivariant : ∀ γ : Γ,
      genericFibreMap (X.action γ).toHom (AutOver.toHom_over (X.action γ)) ≫ e.hom =
        e.hom ≫ (genericAction γ).toHom) :
    FullPrimeToPSourceConclusion Γ T :=
  FullPrimeToPSourceConclusion.ofFullPrimeToPICM X V v e he genericAction
    equivariant (fun hH => X.quotientPresentation hH)

@[simp] theorem sourceConclusion_model (V : Scheme.{0}) (v : V ⟶ genericBase O)
    (e : genericFibre X.modelStructure ≅ V)
    (he : e.hom ≫ v = genericFibreStruct X.modelStructure)
    (genericAction : Γ →* AutOver v)
    (equivariant : ∀ γ : Γ,
      genericFibreMap (X.action γ).toHom (AutOver.toHom_over (X.action γ)) ≫ e.hom =
        e.hom ≫ (genericAction γ).toHom) :
    (X.sourceConclusion V v e he genericAction equivariant).model = X.model := rfl

end VasiuICM.FullHeckeICM.FullPrimeToPICM
