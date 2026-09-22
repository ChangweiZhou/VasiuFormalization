import RequestProject.Conditional.FiniteLevelIntegralModels
import RequestProject.Conditional.FiniteEtaleSurjectivity

/-!
# The surjectivity clause of the level tower is not independent data

Informal source reference: `Va3_src/Va3_2003.tex`, 3.2.3 2), and `GST_src/ST.tex`, §8.2.3
("the natural epimorphism `𝓝₁/H₁'^(p) → 𝓝₁/H₁^(p)` is an étale cover").

`VasiuICM.IsSmoothLevelTower` currently carries three separate clauses for the transition
morphisms: `etale`, `finite` and `surjective`.  On connected levels the third is a theorem
of the first two (`FiniteEtaleSurjectivity.surjective_of_etale_of_isFinite`), so a producer
of the tower — for instance a ported finite-level moduli producer, whose level-forgetting
theorems conclude `IsFinite π ∧ Etale π` and say nothing about surjectivity — does not have
to supply it.

## Contents

* `IsSmoothLevelTower.of_connected` — build the whole `IsSmoothLevelTower` bundle without
  ever proving a surjectivity statement, from connectedness and nonemptiness of the levels.
* `IsSmoothLevelTower.surjective_of_connected` — the isolated clause.
-/

noncomputable section

namespace VasiuICM
namespace FiniteLevel

open AlgebraicGeometry CategoryTheory

universe u v

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ] {S M : Scheme.{u}} {f : M ⟶ S}
variable {ρ : HeckeAction Γ f} (D : FiniteLevelSystem ρ) (H₀ : CompactOpenSubgroup Γ)

/-- **The surjectivity clause of [Va3, 3.2.3 2)] follows from the finite étale clause**
as soon as the coarser level is connected and the finer level is nonempty. -/
theorem surjective_transition_of_connected
    (hconn : ∀ ⦃H : CompactOpenSubgroup Γ⦄, H.toSubgroup ≤ H₀.toSubgroup →
      PreconnectedSpace (D H).Q)
    (hne : ∀ ⦃H : CompactOpenSubgroup Γ⦄, H.toSubgroup ≤ H₀.toSubgroup → Nonempty (D H).Q)
    (hetale : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
      H₂.toSubgroup ≤ H₀.toSubgroup → Etale (D.transition h))
    (hfinite : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
      H₂.toSubgroup ≤ H₀.toSubgroup → IsFinite (D.transition h))
    ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup)
    (h₂ : H₂.toSubgroup ≤ H₀.toSubgroup) : Surjective (D.transition h) := by
  haveI := hetale h h₂
  haveI := hfinite h h₂
  haveI := hconn h₂
  haveI := hne (h.trans h₂)
  exact FiniteEtaleSurjectivity.surjective_of_etale_of_isFinite (D.transition h)

/-- **The smooth level tower of [Va3, 3.2.3 2)] without a surjectivity hypothesis.**

Every clause a level-forgetting producer must deliver is here; `surjective` is discharged
internally. -/
theorem isSmoothLevelTower_of_connected
    (hconn : ∀ ⦃H : CompactOpenSubgroup Γ⦄, H.toSubgroup ≤ H₀.toSubgroup →
      PreconnectedSpace (D H).Q)
    (hne : ∀ ⦃H : CompactOpenSubgroup Γ⦄, H.toSubgroup ≤ H₀.toSubgroup → Nonempty (D H).Q)
    (hsmooth : ∀ ⦃H : CompactOpenSubgroup Γ⦄, H.toSubgroup ≤ H₀.toSubgroup →
      Smooth (D H).structMor)
    (hlft : ∀ ⦃H : CompactOpenSubgroup Γ⦄, H.toSubgroup ≤ H₀.toSubgroup →
      LocallyOfFiniteType (D H).structMor)
    (hqc : ∀ ⦃H : CompactOpenSubgroup Γ⦄, H.toSubgroup ≤ H₀.toSubgroup →
      QuasiCompact (D H).structMor)
    (hetale : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
      H₂.toSubgroup ≤ H₀.toSubgroup → Etale (D.transition h))
    (hfinite : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
      H₂.toSubgroup ≤ H₀.toSubgroup → IsFinite (D.transition h)) :
    IsSmoothLevelTower D H₀ where
  smooth := hsmooth
  locallyOfFiniteType := hlft
  quasiCompact := hqc
  etale := hetale
  finite := hfinite
  surjective := by
    intro H₁ H₂ h h₂
    exact surjective_transition_of_connected D H₀ hconn hne hetale hfinite h h₂

/-- **The smooth level tower of [Va3, 3.2.3 2)] from the base level alone.**

The geometry of the levels below `H₀` is not independent data either: smoothness, local
finite type and quasi-compactness propagate down the tower from the base level `H₀` along
the étale and finite transitions, because `D.transition h ≫ (D H₀).structMor =
(D H).structMor`.

The inputs are exactly what a level-forgetting producer supplies: the geometry of one base
level, and `Etale ∧ IsFinite` for the transitions.  Neither surjectivity nor the geometry
of the finer levels has to be proved by the producer. -/
theorem isSmoothLevelTower_of_baseLevel
    (hconn : ∀ ⦃H : CompactOpenSubgroup Γ⦄, H.toSubgroup ≤ H₀.toSubgroup →
      PreconnectedSpace (D H).Q)
    (hne : ∀ ⦃H : CompactOpenSubgroup Γ⦄, H.toSubgroup ≤ H₀.toSubgroup → Nonempty (D H).Q)
    (hsmooth₀ : Smooth (D H₀).structMor)
    (hlft₀ : LocallyOfFiniteType (D H₀).structMor)
    (hqc₀ : QuasiCompact (D H₀).structMor)
    (hetale : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
      H₂.toSubgroup ≤ H₀.toSubgroup → Etale (D.transition h))
    (hfinite : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
      H₂.toSubgroup ≤ H₀.toSubgroup → IsFinite (D.transition h)) :
    IsSmoothLevelTower D H₀ := by
  refine isSmoothLevelTower_of_connected D H₀ hconn hne ?_ ?_ ?_ hetale hfinite
  · intro H hH
    haveI := hetale hH (le_refl _)
    rw [← D.transition_structMor hH]
    exact MorphismProperty.comp_mem _ _ _ inferInstance hsmooth₀
  · intro H hH
    haveI := hfinite hH (le_refl _)
    rw [← D.transition_structMor hH]
    exact MorphismProperty.comp_mem _ _ _ inferInstance hlft₀
  · intro H hH
    haveI := hfinite hH (le_refl _)
    rw [← D.transition_structMor hH]
    exact MorphismProperty.comp_mem _ _ _ inferInstance hqc₀

end FiniteLevel
end VasiuICM
