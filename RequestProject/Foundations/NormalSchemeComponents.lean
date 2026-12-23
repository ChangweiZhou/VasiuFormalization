import Mathlib
import RequestProject.External.FLT.OpenImmersion.Theorems.Thm_AlgebraicGeometry_isOpen_irreducibleComponent_of_isDomain_stalk

/-!
# Locally noetherian schemes with domain stalks are disjoint unions of integral schemes

This file supplies the piece of infrastructure that `CURRENT_FRONTIER.md` names as
the blocker for Va3 6.2.3's field `N` (the normal-flat generic-clopen extension
theorem of `RequestProject/Conditional/Va3ComponentNormalization.lean`):

> "normal locally noetherian scheme = disjoint union of integral schemes".

For a **normal** locally noetherian scheme all stalks are integrally closed
domains, so the hypothesis used throughout this file — every stalk is a domain —
is exactly the normality input in the form in which the decomposition argument
consumes it (normality beyond "domain" plays no role in the decomposition).

The starting point,
`AlgebraicGeometry.isOpen_irreducibleComponent_of_isDomain_stalk`, is already
available in this repository (`RequestProject/External/FLT/OpenImmersion/`): on a
locally noetherian scheme with domain stalks each irreducible component is open,
and it is the *unique* irreducible component through each of its points.  What is
added here is the resulting global decomposition statement and its scheme-theoretic
consequences.

## Contents (no `sorry`, no new axioms)

* `isClopen_irreducibleComponent` — irreducible components are clopen.
* `irreducibleComponents_pairwiseDisjoint` — distinct irreducible components are
  disjoint, so the components partition the space.
* `irreducibleComponent_eq_connectedComponent` — irreducible components and
  connected components coincide.
* `irreducibleComponentOpen`, `irreducibleComponentOpen_isIntegral` — each
  component, viewed as an open subscheme, is an **integral** scheme;
  `irreducibleComponentOpen_isOpenCover` and
  `irreducibleComponentOpen_disjoint_or_eq` say that these open subschemes form a
  pairwise disjoint open cover, i.e. the scheme is the disjoint union of integral
  schemes.
* `irreducibleSpace_of_connectedSpace`, `isIntegral_of_connectedSpace` — a
  connected such scheme is irreducible, hence integral.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Set

namespace VasiuICM.Foundations

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

section DomainStalk

/-- **Openness of irreducible components** (the topological half of
"normal locally noetherian ⇒ disjoint union of integral schemes"), extracted from
`AlgebraicGeometry.isOpen_irreducibleComponent_of_isDomain_stalk`. -/
theorem isOpen_irreducibleComponent (hX : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (x : X) : IsOpen (irreducibleComponent x) :=
  (AlgebraicGeometry.isOpen_irreducibleComponent_of_isDomain_stalk hX x).1

/-- **Uniqueness of the irreducible component through a point** on a locally
noetherian scheme with domain stalks. -/
theorem eq_irreducibleComponent_of_mem (hX : ∀ x : X, IsDomain (X.presheaf.stalk x))
    {Z : Set X} (hZ : Z ∈ irreducibleComponents X)
    {x : X} (hx : x ∈ Z) : Z = irreducibleComponent x :=
  (AlgebraicGeometry.isOpen_irreducibleComponent_of_isDomain_stalk hX x).2 Z hZ hx

/-- Irreducible components of a locally noetherian scheme with domain stalks are
clopen. -/
theorem isClopen_irreducibleComponent (hX : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (x : X) : IsClopen (irreducibleComponent x) :=
  ⟨isClosed_irreducibleComponent, isOpen_irreducibleComponent hX x⟩

/-- **The irreducible components partition the space**: two distinct irreducible
components of a locally noetherian scheme with domain stalks are disjoint. -/
theorem irreducibleComponents_pairwiseDisjoint
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) :
    (irreducibleComponents X).Pairwise Disjoint := by
  intro Z hZ Z' hZ' hne
  refine Set.disjoint_left.2 fun x hx hx' => hne ?_
  rw [eq_irreducibleComponent_of_mem hX hZ hx, eq_irreducibleComponent_of_mem hX hZ' hx']

/-- On a locally noetherian scheme with domain stalks the irreducible component
of a point is its connected component. -/
theorem irreducibleComponent_eq_connectedComponent (hX : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (x : X) :
    irreducibleComponent x = connectedComponent x := by
  refine subset_antisymm ?_ ?_
  · exact irreducibleComponent_subset_connectedComponent
  · exact (isClopen_irreducibleComponent hX x).connectedComponent_subset
      mem_irreducibleComponent

/-- A **connected** locally noetherian scheme with domain stalks is irreducible. -/
theorem irreducibleSpace_of_connectedSpace (hX : ∀ x : X, IsDomain (X.presheaf.stalk x))
    [ConnectedSpace X] : IrreducibleSpace X := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have h : irreducibleComponent x = Set.univ := by
    rw [irreducibleComponent_eq_connectedComponent hX x]
    exact PreconnectedSpace.connectedComponent_eq_univ x
  refine (irreducibleSpace_def X).2 ?_
  have := isIrreducible_irreducibleComponent (x := x)
  rwa [h] at this

omit [IsLocallyNoetherian X] in
/-- A scheme with domain stalks is reduced. -/
theorem isReduced_of_isDomain_stalk (hX : ∀ x : X, IsDomain (X.presheaf.stalk x))
    : IsReduced X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    have := hX x; infer_instance
  exact isReduced_of_isReduced_stalk X

/-- A **connected** locally noetherian scheme with domain stalks is integral —
the connected case of "normal locally noetherian ⇒ disjoint union of integral
schemes". -/
theorem isIntegral_of_connectedSpace (hX : ∀ x : X, IsDomain (X.presheaf.stalk x))
    [ConnectedSpace X] : IsIntegral X := by
  have := isReduced_of_isDomain_stalk hX
  have := irreducibleSpace_of_connectedSpace hX
  exact isIntegral_of_irreducibleSpace_of_isReduced X

/-- The irreducible component of `x`, packaged as an open subset of the scheme. -/
noncomputable def irreducibleComponentOpen (hX : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (x : X) : X.Opens :=
  ⟨irreducibleComponent x, isOpen_irreducibleComponent hX x⟩

@[simp] theorem coe_irreducibleComponentOpen (hX : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (x : X) :
    ((irreducibleComponentOpen hX x : X.Opens) : Set X) = irreducibleComponent x := rfl

theorem mem_irreducibleComponentOpen (hX : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (x : X) : x ∈ irreducibleComponentOpen hX x := mem_irreducibleComponent

/-- The component opens form an open cover of the scheme. -/
theorem irreducibleComponentOpen_isOpenCover (hX : ∀ x : X, IsDomain (X.presheaf.stalk x))
    :
    TopologicalSpace.IsOpenCover (fun x : X => irreducibleComponentOpen hX x) := by
  show iSup _ = ⊤
  refine le_antisymm le_top ?_
  intro x _
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨x, mem_irreducibleComponentOpen hX x⟩

/-- Two component opens are either equal or disjoint. -/
theorem irreducibleComponentOpen_disjoint_or_eq (hX : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (x y : X) :
    Disjoint (irreducibleComponentOpen hX x) (irreducibleComponentOpen hX y) ∨
      irreducibleComponentOpen hX x = irreducibleComponentOpen hX y := by
  by_cases h : (irreducibleComponent x ∩ irreducibleComponent y).Nonempty
  · obtain ⟨z, hz, hz'⟩ := h
    refine Or.inr ?_
    have h1 : irreducibleComponent x = irreducibleComponent z :=
      eq_irreducibleComponent_of_mem hX (irreducibleComponent_mem_irreducibleComponents x) hz
    have h2 : irreducibleComponent y = irreducibleComponent z :=
      eq_irreducibleComponent_of_mem hX (irreducibleComponent_mem_irreducibleComponents y) hz'
    apply TopologicalSpace.Opens.ext
    simp [irreducibleComponentOpen, h1, h2]
  · refine Or.inl ?_
    rw [← TopologicalSpace.Opens.coe_disjoint]
    exact Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 h)

/-- Each component open, viewed as an open subscheme, is **integral**. -/
theorem irreducibleComponentOpen_isIntegral (hX : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (x : X) : IsIntegral (irreducibleComponentOpen hX x).toScheme := by
  have hred : IsReduced X := isReduced_of_isDomain_stalk hX
  have : IsReduced (irreducibleComponentOpen hX x).toScheme :=
    AlgebraicGeometry.isReduced_of_isOpenImmersion (irreducibleComponentOpen hX x).ι
  have hirr : IrreducibleSpace ((irreducibleComponentOpen hX x : X.Opens) : Set X) :=
    Subtype.irreducibleSpace (isIrreducible_irreducibleComponent (x := x))
  have : IrreducibleSpace (irreducibleComponentOpen hX x).toScheme := hirr
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end DomainStalk

end VasiuICM.Foundations
