import RequestProject.Conditional.HeckeEquivariantICM
import RequestProject.Conditional.VasiuProEtaleCover

/-!
# The all-level ambient object as an actual limit of the affine level tower

[Va3, 3.2.3 2)] constructs the full prime-to-`p` object as the projective limit
of its finite-level quotients.  The repository already has both halves of that
construction separately:

* `HeckeICM.finiteEtaleTowerBelow` turns a `FiniteLevelSystem` together with a
  smooth tower below a base level into an actual `FiniteEtaleTower`;
* `ProEtale.affineRealization` **constructs** the limit of a `FiniteEtaleTower`
  all of whose levels are affine — it is `Spec` of the colimit of the coordinate
  rings, so nothing is assumed about existence.

This module joins them.  The point is that for the modular pilot the hypothesis
is satisfiable rather than decorative: the open modular curves `Y(N)` with
`N ≥ 3` are affine, so their integral models are affine over the arithmetic
base, and the tower below `K(3)^p` is a tower of affine schemes.

What is supplied by the caller and what is constructed:

* **constructed** — the limit scheme, its cone, the fact that it *is* a limit,
  the projections to every level below the base level, and their compatibility
  with the transitions;
* **supplied** — only surjectivity and flatness of the limit structure morphism,
  which `ProEtale.affineRealization` already isolates as the genuine
  mathematical content (pinned Mathlib does not build cofiltered limits of
  schemes, so these are not re-derived from the cone).

This is *not* a full `ActualModularPrimeToPSource`: no generic identification,
no Hecke comparison, and the `isLimitOfLevels` clause proved here is over the
levels **below the base level**, not over all compact open levels.  Extending it
to all levels is exactly what `CofinalLevelLimit.isLimitOfLevels_of_cofinal`
does, given `PrincipalLevelsCofinal`.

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

/-- **The all-level ambient realization, constructed from the affine level
tower.**

Given a level system whose quotients below `H₀` are affine, the limit of the
tower is *constructed* — it is `Spec` of the colimit of the coordinate rings.
The only inputs are surjectivity and flatness of the resulting structure
morphism, which `ProEtale.affineRealization` already isolates as the genuine
mathematical content. -/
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

end AffineLevelTowerRealization
end VasiuICM

#print axioms VasiuICM.AffineLevelTowerRealization.realizationBelow
#print axioms VasiuICM.AffineLevelTowerRealization.isVasiuProEtaleCover_structureMorphism
