import RequestProject.Conditional.Va3InducedFullModel
import RequestProject.Conditional.FullPrimeToPSourceConstruction
import RequestProject.Conditional.HeckeEquivariantICM
import RequestProject.Vasiu.ModularLevelwiseExtensionSmooth
import RequestProject.Vasiu.SmoothSourceExtensionData

/-!
# Non-vacuity check for the GL2 tower (Va3 6.2.3, direction 1)

The construction `inducedFullModel'` of direction 1 of Va3 6.2.3 takes, besides the open input
`IsGood` (Va3 3.2.14 + 3.2.15 at finite level), several hypotheses on the ambient full model and
the map `ϕ`. For the actual modular `GL₂(𝔸_f^p)` tower over `ℤ_(p)` (`p ≥ 5`, smooth test class),
with `ϕ = id` and `U = ⊤`, all of them hold without assumption, so the construction applies.

The ambient conclusion is built from the tower with its own generic fibre (`selfConclusion`), so
no canonical-model input (in particular no `CMMainTheorem`) enters.
-/

noncomputable section

namespace VasiuICM

open AlgebraicGeometry CategoryTheory ICMGeometry FiniteLevel FiniteLevel.InducedQuotient
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree

namespace FullHeckeICM.FullPrimeToPICM

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {O : Type} [CommRing O] {T : HealthyRegularTestClass O}

/-- A full model with its own generic fibre and the induced generic action. -/
def selfConclusion (X : FullPrimeToPICM Γ O T) : FullPrimeToPSourceConclusion Γ T :=
  X.sourceConclusion (genericFibre X.modelStructure) (genericFibreStruct X.modelStructure)
    (Iso.refl _) (Category.id_comp _) ((HeckeICM.genericAut X.modelStructure).comp X.action)
    (fun γ => by
      rw [Iso.refl_hom, Category.comp_id, Category.id_comp, MonoidHom.comp_apply,
        HeckeICM.genericAut_toHom])

end FullHeckeICM.FullPrimeToPICM

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)

local instance modularCheckTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
local instance modularCheckTopologicalGroup : IsTopologicalGroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  awayRepresentedPoint_isTopologicalGroup p hp

/-- The modular full model with its own generic fibre. -/
abbrev modularSelfConclusion :=
  (modularFullPrimeToPICM p hp hp5
    (HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing))
    (modularLevelwiseExtension_smooth p hp hp5)).selfConclusion

/-- **Non-vacuity of direction 1 of Va3 6.2.3 for GL2**: `inducedFullModel'` applies to the
modular tower with `ϕ = id` and `U = ⊤`, every hypothesis proved. -/
def modularInducedFullModel :
    FullPrimeToPSourceConclusion
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))
      (HealthyRegularTestClass.smoothTestClass ((basePrime p hp).localRing)) :=
  let C := modularSelfConclusion p hp hp5
  C.inducedFullModel' (MonoidHom.id _) ⊤ isClosed_univ (fun _ _ _ _ => trivial) C.baseLevel
    (by intro x hx; simpa using hx)
    (fun K₁ => ⟨K₁, isGood_id C.action ⊤ (fun _ _ _ _ => trivial) K₁.toSubgroup⟩)
    continuous_id (fun K₂ => K₂.isCompact)
    (fun K₂ hK₂ => by simpa using hK₂)
    (fun fY hfY => denseRange_genericFibreProj_of_smooth fY hfY)
    (by
      have : Surjective C.structureMorphism := modularFullStructure_surjective p hp hp5
      have : Surjective (⊤ : C.model.Opens).ι :=
        ⟨fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
      infer_instance)

end VasiuICM
