import RequestProject.Vasiu.AffineChartPushforwardDifferentialCounit
import RequestProject.Vasiu.AffineOpenHomOfSectionsApply

/-! Geometric attachment of a given original affine section map to a local Hom.
The source counit is produced from actual affine pushforward geometry. This
is the local-map construction receiver; the trace section map and canonical
generic formula are separately PRODUCED by ActualChartTraceSectionsExistence.
No local Hom, source counit, target QC, or field comparison is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

/-- Output property: an actual section map is realized by a local module Hom. -/
def HasAffineOpenSectionLift {Y : Scheme.{u}} (M N : Y.Modules) (U : Y.Opens)
    (L : Γ(M,U) →ₗ[Γ(Y,U)] Γ(N,U)) : Prop :=
  ∃ φ : M.restrict U.ι ⟶ N.restrict U.ι,
    ∀ s : Γ(M,U), openModuleHomApp M N U U φ le_rfl s = L s

theorem hasAffineOpenSectionLift_of_counit {Y : Scheme.{u}} (M N : Y.Modules)
    (U : Y.Opens) (hU : IsAffineOpen U)
    [IsIso ((M.restrict hU.fromSpec).fromTildeΓ)]
    (L : Γ(M,U) →ₗ[Γ(Y,U)] Γ(N,U)) : HasAffineOpenSectionLift M N U L := by
  exact ⟨affineOpenHomOfSections M N U hU L,
    affineOpenHomOfSections_apply M N U hU L⟩

/-- Literal pushforward sections, with the actual structural section action. -/
def pushforwardSectionsLinearEquiv {X Y : Scheme.{u}} (g : X ⟶ Y)
    (M : X.Modules) (U : Y.Opens) :
    letI : Module Γ(Y,U) Γ(M,g ⁻¹ᵁ U) := Module.compHom _ (g.app U).hom
    Γ((Scheme.Modules.pushforward g).obj M,U) ≃ₗ[Γ(Y,U)] Γ(M,g ⁻¹ᵁ U) := by
  letI : Module Γ(Y,U) Γ(M,g ⁻¹ᵁ U) := Module.compHom _ (g.app U).hom
  exact LinearEquiv.refl Γ(Y,U) Γ((Scheme.Modules.pushforward g).obj M,U)

/-- Re-typing only: the value remains L(s), with both scalar actions explicit. -/
def pushforwardSectionMap {X Y : Scheme.{u}} (g : X ⟶ Y)
    (M : X.Modules) (N : Y.Modules) (U : Y.Opens) :
    letI : Module Γ(Y,U) Γ(M,g ⁻¹ᵁ U) := Module.compHom _ (g.app U).hom
    (Γ(M,g ⁻¹ᵁ U) →ₗ[Γ(Y,U)] Γ(N,U)) →
      (Γ((Scheme.Modules.pushforward g).obj M,U) →ₗ[Γ(Y,U)] Γ(N,U)) := by
  letI : Module Γ(Y,U) Γ(M,g ⁻¹ᵁ U) := Module.compHom _ (g.app U).hom
  intro L
  exact L.comp (pushforwardSectionsLinearEquiv g M U).toLinearMap

theorem pushforwardSectionMap_apply {X Y : Scheme.{u}} (g : X ⟶ Y)
    (M : X.Modules) (N : Y.Modules) (U : Y.Opens) :
    letI : Module Γ(Y,U) Γ(M,g ⁻¹ᵁ U) := Module.compHom _ (g.app U).hom
    ∀ (L : Γ(M,g ⁻¹ᵁ U) →ₗ[Γ(Y,U)] Γ(N,U))
      (s : Γ((Scheme.Modules.pushforward g).obj M,U)),
      pushforwardSectionMap g M N U L s = L s := by
  intros
  rfl

/-- Attach ANY actual original whole-chart section map to the original
pushforward differential sheaf. The source counit is derived from geometry.
The trace-specific L and its generic formula are produced separately by
exists_actualChartTraceSections, avoiding a duplicate huge field statement. -/
theorem pushforwardDifferential_hasAffineOpenSectionLift
    {K : Type u} [CommRing K] {X Y : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ Y) [IsAffineHom g]
    (U : Y.Opens) (hU : IsAffineOpen U) (N : Y.Modules) :
    letI : Module Γ(Y,U) Γ(sX.kaehler,g ⁻¹ᵁ U) := Module.compHom _ (g.app U).hom
    ∀ L : Γ(sX.kaehler,g ⁻¹ᵁ U) →ₗ[Γ(Y,U)] Γ(N,U),
      HasAffineOpenSectionLift ((Scheme.Modules.pushforward g).obj sX.kaehler)
        N U (pushforwardSectionMap g sX.kaehler N U L) := by
  letI : Module Γ(Y,U) Γ(sX.kaehler,g ⁻¹ᵁ U) := Module.compHom _ (g.app U).hom
  intro L
  let M := (Scheme.Modules.pushforward g).obj sX.kaehler
  letI : IsIso ((M.restrict hU.fromSpec).fromTildeΓ) :=
    affineChart_pushforward_originalDifferential_isIso_fromTildeΓ sX g U hU
  exact hasAffineOpenSectionLift_of_counit M N U hU
    (pushforwardSectionMap g sX.kaehler N U L)

end VasiuICM
#print axioms VasiuICM.pushforwardDifferential_hasAffineOpenSectionLift
