import RequestProject.Conditional.FullPrimeToPHeckeICM
import RequestProject.Conditional.FullPrimeToPTowerGeometry

/-!
# Construct the full carrier from its finite quotient geometry

This constructor derives the full flatness, surjectivity and pro-etale
projection fields before packaging a FullPrimeToPICM. It needs a comparison
with a surjective finite model, the actual inverse-limit tower, and the
explicit levelwise extension theorem for the chosen test class. No full
smoothness or unrestricted finite-level extension property is assumed.
-/

noncomputable section
namespace VasiuICM.FullHeckeICM.FullPrimeToPICM
open AlgebraicGeometry CategoryTheory
open ICMGeometry FiniteLevel

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {O : Type} [CommRing O] {T : HealthyRegularTestClass O}
  {M : Scheme.{0}} (f : M ⟶ baseScheme O) (ρ : HeckeAction Γ f)
  (D : FiniteLevelSystem ρ) (H₀ : CompactOpenSubgroup Γ)
  (hD : IsSmoothLevelTower D H₀) (hlim : IsLimitOfLevels D)

/-- The finite comparison can be at any sufficiently small level, including
the actual level-three quotient in the modular application. Its surjectivity
proves surjectivity of the full carrier. Healthy-regular extension remains
an explicit input, for precisely the chosen class T. -/
def ofFiniteQuotientComparison {H : CompactOpenSubgroup Γ}
    (hH : H.toSubgroup ≤ H₀.toSubgroup)
    {Q : Scheme.{0}} (q : Q ⟶ baseScheme O) (e : (D H).Q ≅ Q)
    (he : e.hom ≫ q = (D H).structMor) (hq : Surjective q)
    (hext : ∀ ⦃Y : Scheme.{0}⦄ (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY →
      ∀ u : genericFibre fY ⟶ genericFibre f,
        u ≫ genericFibreStruct f = genericFibreStruct fY →
        ∀ H' : CompactOpenSubgroup Γ,
          ∃! v : {v : Y ⟶ (D H').Q // v ≫ (D H').structMor = fY},
            genericFibreMap v.1 v.2 =
              u ≫ genericFibreMap (D H').proj (D H').proj_structMor) :
    FullPrimeToPICM Γ O T where
  model := M
  modelStructure := f
  model_surjective := fullModel_surjective_of_quotient_iso D hD hlim hH q e he hq
  model_flat := fullModel_flat_of_levelTower D hD hlim
  action := ρ
  levels := D
  baseLevel := H₀
  isSmoothTower := hD
  isProEtaleAtBaseLevel := isVasiuProEtaleCover_proj D hD hlim
  isLimitOfLevels := hlim
  levelwiseExtension := hext

end VasiuICM.FullHeckeICM.FullPrimeToPICM
