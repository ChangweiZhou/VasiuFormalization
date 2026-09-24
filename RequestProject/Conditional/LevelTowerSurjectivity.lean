import RequestProject.Conditional.FiniteLevelIntegralModels
import RequestProject.Conditional.VasiuProEtaleCover

/-!
# The surjectivity clause of the level tower is not independent data

Informal source reference: `Va3_src/Va3_2003.tex`, 3.2.3 2), and `GST_src/ST.tex`, §8.2.3
("the natural epimorphism `𝓝₁/H₁'^(p) → 𝓝₁/H₁^(p)` is an étale cover").

`VasiuICM.IsSmoothLevelTower` carries three separate clauses for the transition
morphisms: `etale`, `finite` and `surjective`.  The third is a theorem of the quotient
projections: `(D H₁).proj ≫ D.transition h = (D H₂).proj`, so the transition
`𝓜/H₁ → 𝓜/H₂` is surjective as soon as the projection `𝓜 → 𝓜/H₂` is.  In the source
that projection is a pro-étale cover ([Va3, 3.2.3 2)]), and pro-étale covers are
surjective (`ProEtale.IsVasiuProEtaleCover.surjective`).

Surjectivity is *not* derived from connectedness here.  Finite-level Shimura varieties
are not geometrically connected in general, so connectedness is not a source fact
(audit item 10 of `docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md`).  The
connected-base lemma `FiniteEtaleSurjectivity.surjective_of_etale_of_isFinite` remains
true and available, but it is not used on the Shimura production path.

## Contents

* `surjective_transition_of_surjective_proj` — the isolated clause, from the projection.
* `isSmoothLevelTower_of_surjective_proj` — the whole `IsSmoothLevelTower` bundle from
  the geometry of each level, the étale/finite transition clauses and surjective
  projections.
* `isSmoothLevelTower_of_baseLevel` — the same, with the level geometry propagated down
  the tower from the base level `H₀`.
* `isSmoothLevelTower_of_proEtale` — the base-level form with the projections given as
  pro-étale covers, the shape of [Va3, 3.2.3 2)].
-/

noncomputable section

namespace VasiuICM
namespace FiniteLevel

open AlgebraicGeometry CategoryTheory

universe u v

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ] {S M : Scheme.{u}} {f : M ⟶ S}
variable {ρ : HeckeAction Γ f} (D : FiniteLevelSystem ρ) (H₀ : CompactOpenSubgroup Γ)

/-- **The surjectivity clause of [Va3, 3.2.3 2)] follows from the quotient projection.**
The transition `𝓜/H₁ → 𝓜/H₂` factors the projection `𝓜 → 𝓜/H₂`, so it is surjective
whenever that projection is. -/
theorem surjective_transition_of_surjective_proj
    ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup)
    (hproj : Surjective (D H₂).proj) : Surjective (D.transition h) := by
  haveI : Surjective ((D H₁).proj ≫ D.transition h) := by
    rw [D.proj_transition h]
    exact hproj
  exact Surjective.of_comp (D H₁).proj (D.transition h)

/-- **The smooth level tower of [Va3, 3.2.3 2)], with surjectivity from the quotient
projections.**  No input is a surjectivity statement about a transition. -/
theorem isSmoothLevelTower_of_surjective_proj
    (hproj : ∀ ⦃H : CompactOpenSubgroup Γ⦄, H.toSubgroup ≤ H₀.toSubgroup →
      Surjective (D H).proj)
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
  surjective := fun _ _ h h₂ => surjective_transition_of_surjective_proj D h (hproj h₂)

/-- **The smooth level tower of [Va3, 3.2.3 2)] from the base level alone.**

The geometry of the levels below `H₀` is not independent data: smoothness, local finite
type and quasi-compactness propagate down the tower from the base level `H₀` along the
étale and finite transitions, because `D.transition h ≫ (D H₀).structMor =
(D H).structMor`.  Surjectivity of the transitions comes from the quotient projections.

The inputs are the geometry of one base level, `Etale ∧ IsFinite` for the transitions,
and surjectivity of the projections `𝓜 → 𝓜/H`.  Neither the geometry of the finer
levels, nor surjectivity of a transition, nor connectedness is an input. -/
theorem isSmoothLevelTower_of_baseLevel
    (hproj : ∀ ⦃H : CompactOpenSubgroup Γ⦄, H.toSubgroup ≤ H₀.toSubgroup →
      Surjective (D H).proj)
    (hsmooth₀ : Smooth (D H₀).structMor)
    (hlft₀ : LocallyOfFiniteType (D H₀).structMor)
    (hqc₀ : QuasiCompact (D H₀).structMor)
    (hetale : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
      H₂.toSubgroup ≤ H₀.toSubgroup → Etale (D.transition h))
    (hfinite : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
      H₂.toSubgroup ≤ H₀.toSubgroup → IsFinite (D.transition h)) :
    IsSmoothLevelTower D H₀ := by
  refine isSmoothLevelTower_of_surjective_proj D H₀ hproj ?_ ?_ ?_ hetale hfinite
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

/-- **[Va3, 3.2.3 2)] in its source shape.**  If each projection `𝓜 → 𝓜/H` below the
base level is a pro-étale cover, the transitions are surjective, and the smooth level
tower follows from the base-level geometry and the finite étale transitions. -/
theorem isSmoothLevelTower_of_proEtale
    (hproEtale : ∀ ⦃H : CompactOpenSubgroup Γ⦄, H.toSubgroup ≤ H₀.toSubgroup →
      ProEtale.IsVasiuProEtaleCover (D H).proj)
    (hsmooth₀ : Smooth (D H₀).structMor)
    (hlft₀ : LocallyOfFiniteType (D H₀).structMor)
    (hqc₀ : QuasiCompact (D H₀).structMor)
    (hetale : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
      H₂.toSubgroup ≤ H₀.toSubgroup → Etale (D.transition h))
    (hfinite : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄ (h : H₁.toSubgroup ≤ H₂.toSubgroup),
      H₂.toSubgroup ≤ H₀.toSubgroup → IsFinite (D.transition h)) :
    IsSmoothLevelTower D H₀ :=
  isSmoothLevelTower_of_baseLevel D H₀ (fun _ hH => (hproEtale hH).surjective)
    hsmooth₀ hlft₀ hqc₀ hetale hfinite

end FiniteLevel
end VasiuICM
