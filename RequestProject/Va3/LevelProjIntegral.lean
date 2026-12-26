import RequestProject.Va3.LevelTowerLimit
import RequestProject.Va3.LimitIntegral

/-!
# The projections of a full model to its levels are integral

If `M` is the limit of its levels (`IsLimitOfAllLevels`) and the transition maps between levels are
integral (finite, in a smooth tower), every projection `M → M/H` is integral, hence affine and
universally closed. This is (G2) of the route to `IsGood`, with no input.
-/

noncomputable section

namespace VasiuICM.FiniteLevel

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {S M : Scheme.{0}} {f : M ⟶ S} {ρ : HeckeAction Γ f} {D : FiniteLevelSystem ρ}

/-- **The level projections are integral.** -/
theorem isIntegralHom_proj (hlim : IsLimitOfAllLevels D)
    (hI : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsIntegralHom (D.transition h))
    (H : CompactOpenSubgroup Γ) : IsIntegralHom (D H).proj := by
  have : ∀ {i j : LevelsBelow H} (h : i ⟶ j), IsIntegralHom ((belowLevelDiagram D H).map h) :=
    fun h => hI (leOfHom h)
  exact LimitIntegral.isIntegralHom_π_app (belowLevelDiagram D H) (belowLevelCone D H)
    (belowLevelCone_isLimit hlim) ⟨H, le_rfl⟩

/-- Finite transitions suffice. -/
theorem isIntegralHom_proj_of_finite (hlim : IsLimitOfAllLevels D)
    (hF : ∀ ⦃H H' : CompactOpenSubgroup Γ⦄ (h : H.toSubgroup ≤ H'.toSubgroup),
      IsFinite (D.transition h))
    (H : CompactOpenSubgroup Γ) : IsIntegralHom (D H).proj :=
  isIntegralHom_proj hlim (fun _ _ h => have := hF h; inferInstance) H

/-- **The level projection to `M/H` is integral when the transitions below `H` are.** -/
theorem isIntegralHom_proj_below (hlim : IsLimitOfAllLevels D) (H : CompactOpenSubgroup Γ)
    (hI : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
      H₂.toSubgroup ≤ H.toSubgroup → IsIntegralHom (D.transition h)) :
    IsIntegralHom (D H).proj := by
  have : ∀ {i j : LevelsBelow H} (h : i ⟶ j), IsIntegralHom ((belowLevelDiagram D H).map h) :=
    fun {i j} h => hI (leOfHom h) j.2
  exact LimitIntegral.isIntegralHom_π_app (belowLevelDiagram D H) (belowLevelCone D H)
    (belowLevelCone_isLimit hlim) ⟨H, le_rfl⟩

/-- Finite transitions below `H` suffice. -/
theorem isIntegralHom_proj_of_finite_below (hlim : IsLimitOfAllLevels D) (H : CompactOpenSubgroup Γ)
    (hF : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
      H₂.toSubgroup ≤ H.toSubgroup → IsFinite (D.transition h)) :
    IsIntegralHom (D H).proj :=
  isIntegralHom_proj_below hlim H (fun _ _ h h' => have := hF h h'; inferInstance)

end VasiuICM.FiniteLevel
