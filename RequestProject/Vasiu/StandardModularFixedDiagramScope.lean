import RequestProject.Vasiu.StandardModularActualGenericBoundary

/-!
# The scope of the modular generic boundary: a fixed finite diagram

`actualModularBoundary` attaches a generic Shimura scheme to every tuple
`(G, H, X, E, w)`, but it defines it as

```text
genericShimuraVariety := fun _ _ X E w => (familyAt P E w).obj X
```

so the represented group `G` and the finite adelic level `H` are **discarded**.
The three-way separation of `.cover`, `.adjoint` and `.target` that this package
provides is real and useful; what it is not is a group-and-level-indexed full
Shimura functor.

Rather than leave that as prose, this module

1. **proves** the independence, so that the limitation is a checked statement
   about the live definition rather than an observation about it
   (`genericShimuraVariety_indep_of_group_and_level`); and
2. supplies the **minimum interface** needed to speak separately about a genuine
   full prime-to-`p` generic object and its projections to the objects of the
   fixed diagram (`FullGenericPresentation`).

`FullGenericPresentation` is deliberately *not* inhabited here.  Constructing one
is the generic half of the ambient-tower objective; supplying it as a field of a
production carrier would be exactly the substitution this module exists to
prevent.  Note in particular that `full` is an independent scheme with its own
structure morphism: it is not defined as the generic fibre of a model, and it is
not one of the `obj X`.

## Contents (no `sorry`, no new axioms)
-/

noncomputable section

namespace VasiuICM
namespace StandardModularActualGenericBoundary

open CategoryTheory AlgebraicGeometry
open ModularCurveLiteralSemantics StandardModularExactGenericPackage

variable {p : ℕ} {hp : p.Prime}

section Scope

variable (P : ModularGenericPackage p hp)

/-- **The boundary's generic object does not depend on the group or on the
level.**

This is the precise scope statement for `actualModularBoundary`: it is a fixed
diagram indexed by the datum label `X` (and by the arithmetic base), not by
`(G, H)`.  Consequently `actualModularBoundary_cover`, `_adjoint` and `_target`,
which quantify over arbitrary `G` and `H`, are statements about that fixed
diagram and are **not** evidence for an all-level generic identification. -/
theorem genericShimuraVariety_indep_of_group_and_level
    (G₁ G₂ : AffineGroupHopf.{0, 0} ℚ)
    (H₁ : FiniteAdelicLevel G₁) (H₂ : FiniteAdelicLevel G₂)
    (X : Datum) (E : ReflexNumberField) (w : ReflexPrimeDatum E) :
    (actualModularBoundary P).genericShimuraVariety G₁ H₁ X E w =
      (actualModularBoundary P).genericShimuraVariety G₂ H₂ X E w :=
  rfl

/-- The same statement with the level varying at a fixed group: changing the
finite adelic level does not change the attached generic scheme. -/
theorem genericShimuraVariety_indep_of_level
    (G : AffineGroupHopf.{0, 0} ℚ) (H₁ H₂ : FiniteAdelicLevel G)
    (X : Datum) (E : ReflexNumberField) (w : ReflexPrimeDatum E) :
    (actualModularBoundary P).genericShimuraVariety G H₁ X E w =
      (actualModularBoundary P).genericShimuraVariety G H₂ X E w :=
  rfl

end Scope

/-! ## The minimum interface for a genuine full generic object -/

/-- **A full prime-to-`p` generic object presented over the fixed diagram.**

The three pieces asked for by the source contract, and nothing else:

1. `full` — the genuine full generic object, an independent scheme with its own
   `K`-structure morphism;
2. `proj` — its projections to the objects of the fixed finite diagram, over the
   arithmetic base;
3. the fixed diagram itself, which is the ambient `ModularGenericPackage`.

No clause here asserts that `full` is a limit, that the projections are
pro-étale, or that any of them is an isomorphism; those are theorems to be
proved about a constructed `full`, not fields to be supplied. -/
structure FullGenericPresentation (E : ReflexNumberField) (w : ReflexPrimeDatum E)
    (F : GSVMapFamily E w) where
  /-- The genuine full prime-to-`p` generic object. -/
  full : Scheme.{0}
  /-- Its structure morphism to the generic base. -/
  fullStruct : full ⟶ ICMGeometry.genericBase w.localRing
  /-- The projection to each object of the fixed finite diagram. -/
  proj : ∀ X : Datum, full ⟶ (F.obj X).carrier
  /-- Each projection is a morphism over the arithmetic base. -/
  proj_over : ∀ X : Datum,
    proj X ≫ (F.obj X).structureMorphism = fullStruct
  /-- The projections are compatible with the comparison morphisms of the fixed
  diagram: projecting to `X` and then comparing to `Y` is projecting to `Y`. -/
  proj_comp : ∀ (X Y : Datum) (h : DatumMapAllowed X Y),
    proj X ≫ F.map X Y h = proj Y

namespace FullGenericPresentation

variable {E : ReflexNumberField} {w : ReflexPrimeDatum E} {F : GSVMapFamily E w}

/-- The projection to the adjoint object of the fixed diagram. -/
abbrev toAdjoint (C : FullGenericPresentation E w F) : C.full ⟶ (F.obj (.adjoint)).carrier :=
  C.proj (.adjoint)

/-- The projection to the Hodge-cover object of the fixed diagram. -/
abbrev toCover (C : FullGenericPresentation E w F) : C.full ⟶ (F.obj (.cover)).carrier :=
  C.proj (.cover)

end FullGenericPresentation

end StandardModularActualGenericBoundary
end VasiuICM

#print axioms VasiuICM.StandardModularActualGenericBoundary.genericShimuraVariety_indep_of_group_and_level
#print axioms VasiuICM.StandardModularActualGenericBoundary.FullGenericPresentation
