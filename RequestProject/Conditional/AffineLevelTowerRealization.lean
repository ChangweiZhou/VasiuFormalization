import RequestProject.Conditional.HeckeEquivariantICM
import RequestProject.Conditional.VasiuProEtaleCover

/-!
# Reconstructing a limit from an existing affine quotient tower

[Va3, 3.2.3 2)] constructs the full prime-to-`p` object as the projective limit
of its finite-level quotients.  The repository already has both halves of that
construction separately:

* `HeckeICM.finiteEtaleTowerBelow` turns a `FiniteLevelSystem` together with a
  smooth tower below a base level into an actual `FiniteEtaleTower`;
* `ProEtale.affineRealization` **constructs** the limit of a `FiniteEtaleTower`
  all of whose levels are affine — it is `Spec` of the colimit of the coordinate
  rings, so nothing is assumed about existence.

This module joins them conditionally. `FiniteLevelSystem ρ` already presupposes
a full model `M`, its action `ρ`, and quotient projections from `M`. This is a
reconstruction result, not a producer of those data from independent modular
levels. Affineness of the required integral levels is an explicit hypothesis;
it does not follow merely from affineness of the generic modular curves.

What is supplied by the caller and what is constructed:

* **constructed** — the limit scheme, its cone, the fact that it *is* a limit,
  the projections to every level below the base level, and their compatibility
  with the transitions;
* **supplied** — the existing model, action, quotient system, smooth tower,
  affineness, and surjectivity and flatness of the limit structure morphism.
  The last two properties are not derived here from the affine limit cone.

The model-independent `FiniteEtaleTower` and `PrincipalLevelTower` types already
exist in `Concrete/FiniteEtaleTower.lean` and `Concrete/LevelModuliTower.lean`.
Constructing their actual modular instances is separate unfinished work.

This is *not* a full `ActualModularPrimeToPSource`: no generic identification,
no Hecke comparison, and the `isLimitOfLevels` clause proved here is over the
levels **below the base level**, not over all compact open levels.  Extending it
to all levels is exactly what `CofinalLevelLimit.isLimitOfLevels_of_cofinal`
does once the indexing subsystem is proved cofinal. Principal cofinality for
the actual modular group is proved in `StandardModularPrincipalCongruenceBasis`.

## Contents (no `sorry`, no new axioms)
-/

noncomputable section

namespace VasiuICM
namespace AffineLevelTowerRealization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open VasiuICM.ICMGeometry VasiuICM.FiniteLevel VasiuICM.ProEtale

universe u v

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
variable {S M : Scheme.{u}} {f : M ⟶ S}
variable {ρ : HeckeAction Γ f} {H₀ : CompactOpenSubgroup Γ}

/-- The index type of the tower below `H₀`. -/
abbrev BelowLevel (H₀ : CompactOpenSubgroup Γ) : Type _ :=
  {H : CompactOpenSubgroup Γ // H.toSubgroup ≤ H₀.toSubgroup}

/-- A limit realization of the affine quotient tower of an existing model.

Given a level system whose quotients below `H₀` are affine, the limit of the
tower is *constructed* — it is `Spec` of the colimit of the coordinate rings.
In addition to the quotient system, smooth tower and affineness, surjectivity
and flatness of the resulting structure morphism remain inputs. -/
def realizationBelow (D : FiniteLevelSystem ρ) (hD : IsSmoothLevelTower D H₀)
    (haff : ∀ i : BelowLevel H₀, IsAffine (D i.1).Q)
    (hsurj : ∀ c : Cone (HeckeICM.finiteEtaleTowerBelow D hD).overDiagram,
      IsLimit c → Surjective c.pt.hom)
    (hflat : ∀ c : Cone (HeckeICM.finiteEtaleTowerBelow D hD).overDiagram,
      IsLimit c → Flat c.pt.hom) :
    ProEtaleRealization (HeckeICM.finiteEtaleTowerBelow D hD) :=
  haveI : ∀ i, IsAffine ((HeckeICM.finiteEtaleTowerBelow D hD).obj i) := haff
  ProEtale.affineRealization _ hsurj hflat

/-- **The constructed ambient object is a pro-étale cover of `𝓜/H₀`.**

[Va3, 3.2.3 2)] in its pro-étale formulation, at the object this module
constructs rather than at one supplied as a carrier field. -/
theorem isVasiuProEtaleCover_structureMorphism
    (D : FiniteLevelSystem ρ) (hD : IsSmoothLevelTower D H₀)
    (R : ProEtaleRealization (HeckeICM.finiteEtaleTowerBelow D hD)) :
    ProEtale.IsVasiuProEtaleCover R.structureMorphism :=
  ⟨{ tower := HeckeICM.finiteEtaleTowerBelow D hD
     realization := R
     iso := Iso.refl _
     iso_hom_structureMorphism := by simp }⟩

/-! ## [Va3, 3.2.3 2)] at the constructed object

The source states clause 2) twice.  The second form is the operative one:

> "there is a compact open subgroup `H₀` of `G(𝔸_f^p)` such that `𝓜` is a
> pro-étale cover of the smooth scheme `𝓜/H₀` of finite type over `O_(v)`."

Every part of that is about `H₀` and the levels **below** it, so it is available
at the object constructed above, with no appeal to the projective-limit clause
over *all* compact open levels and hence no appeal to cofinality of the
principal tower. -/

/-- **[Va3, 3.2.3 2)] for an integral model realized as the limit of its affine
level tower.**

The four conjuncts are the source's: the transitions below `H₀` are finite étale
between the quotients; `𝓜/H₀` is smooth over the arithmetic base; it is of
finite type there; and `𝓜` is a pro-étale cover of it. -/
structure IsSmoothIntegralModelBelow (D : FiniteLevelSystem ρ) (H₀ : CompactOpenSubgroup Γ)
    {A : Scheme.{u}} (toBaseLevel : A ⟶ (D H₀).Q) : Prop where
  /-- `𝓜/H₀` is smooth over the arithmetic base. -/
  baseLevel_smooth : Smooth (D H₀).structMor
  /-- `𝓜/H₀` is locally of finite type over the arithmetic base. -/
  baseLevel_locallyOfFiniteType : LocallyOfFiniteType (D H₀).structMor
  /-- `𝓜/H₀` is quasi-compact over the arithmetic base; with the previous
  clause, of finite type. -/
  baseLevel_quasiCompact : QuasiCompact (D H₀).structMor
  /-- Each transition below `H₀` is finite étale surjective. -/
  transition_finiteEtale : ∀ ⦃H₁ H₂ : CompactOpenSubgroup Γ⦄
    (h : H₁.toSubgroup ≤ H₂.toSubgroup), H₂.toSubgroup ≤ H₀.toSubgroup →
    Etale (D.transition h) ∧ IsFinite (D.transition h) ∧ Surjective (D.transition h)
  /-- `𝓜` is a pro-étale cover of `𝓜/H₀`. -/
  proEtale : ProEtale.IsVasiuProEtaleCover toBaseLevel

/-- **The constructed ambient object satisfies [Va3, 3.2.3 2)].**

The supplied smooth-tower data gives the first four clauses. The last follows
from the supplied realization, including its flatness and surjectivity fields. -/
theorem isSmoothIntegralModelBelow_realization
    (D : FiniteLevelSystem ρ) (hD : IsSmoothLevelTower D H₀)
    (R : ProEtaleRealization (HeckeICM.finiteEtaleTowerBelow D hD)) :
    IsSmoothIntegralModelBelow D H₀ R.structureMorphism where
  baseLevel_smooth := hD.smooth (le_refl _)
  baseLevel_locallyOfFiniteType := hD.locallyOfFiniteType (le_refl _)
  baseLevel_quasiCompact := hD.quasiCompact (le_refl _)
  transition_finiteEtale := by
    intro H₁ H₂ h h₂
    exact ⟨hD.etale h h₂, hD.finite h h₂, hD.surjective h h₂⟩
  proEtale := isVasiuProEtaleCover_structureMorphism D hD R

/-- The same, for the object constructed from affine levels: here even the
realization is built rather than supplied. -/
theorem isSmoothIntegralModelBelow_affine
    (D : FiniteLevelSystem ρ) (hD : IsSmoothLevelTower D H₀)
    (haff : ∀ i : BelowLevel H₀, IsAffine (D i.1).Q)
    (hsurj : ∀ c : Cone (HeckeICM.finiteEtaleTowerBelow D hD).overDiagram,
      IsLimit c → Surjective c.pt.hom)
    (hflat : ∀ c : Cone (HeckeICM.finiteEtaleTowerBelow D hD).overDiagram,
      IsLimit c → Flat c.pt.hom) :
    IsSmoothIntegralModelBelow D H₀
      (realizationBelow D hD haff hsurj hflat).structureMorphism :=
  isSmoothIntegralModelBelow_realization D hD _

/-! ## [Va3, 3.2.3 1)]: faithful flatness at the constructed object

Clause 1) asks for `𝓜` to be **faithfully flat** over `O_(v)`, carrying a
continuous action and an equivariant generic identification. This section
proves only a faithful-flatness composition statement. It constructs neither
an action nor a proof of Deligne continuity or a generic identification.

The argument is the source's own factorization: `𝓜 ⟶ Spec O_(v)` factors as the
pro-étale cover `𝓜 ⟶ 𝓜/H₀`, whose flatness and surjectivity are fields of the
supplied realization, followed by `𝓜/H₀ ⟶ Spec O_(v)`, which is flat
because it is smooth.  Surjectivity of the second factor is the one clause the
smooth-tower data does not contain, so it appears as an explicit hypothesis of
the faithfully-flat statement and nowhere else. -/

section FaithfullyFlat

variable (D : FiniteLevelSystem ρ) (hD : IsSmoothLevelTower D H₀)
variable (R : ProEtaleRealization (HeckeICM.finiteEtaleTowerBelow D hD))

/-- The structure morphism of the constructed object over the arithmetic base:
the limit projection to `𝓜/H₀` followed by `𝓜/H₀ ⟶ Spec O_(v)`. -/
def modelToBase : R.carrier ⟶ S :=
  R.structureMorphism ≫ (D H₀).structMor

/-- **[Va3, 3.2.3 1)], flat half.**  `𝓜` is flat over the arithmetic base: the
pro-étale cover `𝓜 ⟶ 𝓜/H₀` is flat, and `𝓜/H₀ ⟶ Spec O_(v)` is flat because it
is smooth. -/
theorem modelToBase_flat : Flat (modelToBase D hD R) := by
  haveI : Flat R.structureMorphism := R.structureMorphism_flat
  haveI : Smooth (D H₀).structMor := hD.smooth (le_refl _)
  haveI : Flat (D H₀).structMor := inferInstance
  exact MorphismProperty.comp_mem _ _ _ ‹Flat R.structureMorphism› ‹Flat (D H₀).structMor›

/-- **[Va3, 3.2.3 1)], surjective half**, given surjectivity of `𝓜/H₀` over the
arithmetic base. Surjectivity of the limit projection is supplied by the
realization; it is not proved here from finite-level surjectivity. -/
theorem modelToBase_surjective (hbase : Surjective (D H₀).structMor) :
    Surjective (modelToBase D hD R) := by
  haveI : Surjective R.structureMorphism := R.structureMorphism_surjective
  haveI := hbase
  exact MorphismProperty.comp_mem _ _ _ ‹Surjective R.structureMorphism› hbase

/-- **[Va3, 3.2.3 1)]: the constructed object is faithfully flat over the
arithmetic base.** -/
theorem modelToBase_faithfullyFlat (hbase : Surjective (D H₀).structMor) :
    Flat (modelToBase D hD R) ∧ Surjective (modelToBase D hD R) :=
  ⟨modelToBase_flat D hD R, modelToBase_surjective D hD R hbase⟩

end FaithfullyFlat

/-! ## Discharging the pro-étale clause from finite-level moduli data

The production carriers of the modular chain carry
`IsVasiuProEtaleCover (levels H₀).proj` as a **field**: the caller asserts, as a
bare existence, that the model is a pro-étale cover of its base-level quotient.

Given the existing quotient system, smooth tower and affineness, one can replace
that assertion by the following still-unproved inputs:

* surjectivity and flatness of the limit structure morphism, which
  `ProEtale.affineRealization` requires in addition to its constructed cone, and
* an identification of the model with the constructed limit under which the
  projection is the limit structure morphism.

`isVasiuProEtaleCover_proj_of_affine` turns these inputs into the clause. It does
not remove them from the modular producer. -/

/-- **The pro-étale clause of [Va3, 3.2.3 2)], derived from finite-level moduli
data instead of assumed.**

If the quotients below `H₀` are affine and the model is identified with the
constructed limit of the tower below `H₀`, compatibly with the projection, then
the projection *is* a pro-étale cover — no caller assertion of that fact is
required. -/
theorem isVasiuProEtaleCover_proj_of_affine
    (D : FiniteLevelSystem ρ) (hD : IsSmoothLevelTower D H₀)
    (haff : ∀ i : BelowLevel H₀, IsAffine (D i.1).Q)
    (hsurj : ∀ c : Cone (HeckeICM.finiteEtaleTowerBelow D hD).overDiagram,
      IsLimit c → Surjective c.pt.hom)
    (hflat : ∀ c : Cone (HeckeICM.finiteEtaleTowerBelow D hD).overDiagram,
      IsLimit c → Flat c.pt.hom)
    (e : M ≅ (realizationBelow D hD haff hsurj hflat).carrier)
    (he : e.hom ≫ (realizationBelow D hD haff hsurj hflat).structureMorphism =
      (D H₀).proj) :
    ProEtale.IsVasiuProEtaleCover (D H₀).proj := by
  rw [← he]
  exact ProEtale.isVasiuProEtaleCover_of_iso e
    (isVasiuProEtaleCover_structureMorphism D hD (realizationBelow D hD haff hsurj hflat))

end AffineLevelTowerRealization
end VasiuICM

#print axioms VasiuICM.AffineLevelTowerRealization.realizationBelow
#print axioms VasiuICM.AffineLevelTowerRealization.isVasiuProEtaleCover_structureMorphism
#print axioms VasiuICM.AffineLevelTowerRealization.isSmoothIntegralModelBelow_affine
#print axioms VasiuICM.AffineLevelTowerRealization.modelToBase_faithfullyFlat
#print axioms VasiuICM.AffineLevelTowerRealization.isVasiuProEtaleCover_proj_of_affine
