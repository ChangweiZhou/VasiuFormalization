import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.Ext

/-!
# Reflex fields as finite subextensions of a fixed algebraic closure of `ℚ`

This module implements the **third architecture-inversion cluster**: the ambient
type of reflex fields and the reflex *compositum* are moved out of the
caller-selected blueprint signature `VasiuICM.HodgeCoverTheory` and given here
as ordinary global mathematical objects, grounded in Mathlib.

## Source

Vasiu, *Integral canonical models of Shimura varieties of preabelian type*
(`math/0307098`), §2.6:

> The reflex field `E(G,X)` of a Shimura pair `(G,X)` is the field of definition
> of the `G(ℂ)`-conjugacy class `[μ_X]` of Hodge cocharacters, i.e. the subfield
> of `Qbar` fixed by the stabiliser of `[μ_X]` in `Gal(Qbar/ℚ)`.

Two features of the source are load-bearing and are modelled exactly here.

1. **The ambient field is fixed.**  `E(G,X)` is a *subfield of a fixed algebraic
   closure* `Qbar` of `ℚ`, not an abstract number field with an unspecified
   embedding.  We take `Qbar := AlgebraicClosure ℚ` and model a reflex field as
   an element of `IntermediateField ℚ (AlgebraicClosure ℚ)`.  No auxiliary
   embedding `Qbar ↪ ℂ` is needed to define the object, and the compositum of
   two reflex fields lives definitionally in the same ambient field.
2. **The compositum is the field compositum.**  Vasiu §6.5.1.1(c) states a
   compatibility of the shape `E(cover) = E(G,X) · E(toric)`, where `·` is the
   compositum inside `Qbar`.  In Mathlib that is exactly the lattice join `⊔` of
   intermediate fields, so `ReflexNumberField.composite` is *not* an operation
   the caller may choose.

The *values* `E(G,X)` and the toric reflex field remain external: they cannot be
computed before Shimura data `X` and Hodge cocharacters `μ_X` are formalized.
Only their codomain and their composition law are made concrete here.

`E(G,X)` is a number field, i.e. a finite extension of `ℚ` (Vasiu §2.6 notes
that it is a number field because `[μ_X]` has a finite `Gal(Qbar/ℚ)`-orbit), so
the structure carries a finite-dimensionality proof alongside the intermediate
field.
-/

namespace VasiuICM

/-- **Vasiu `math/0307098` §2.6 — the reflex-field codomain.**  A reflex field
is a *finite* subextension of `ℚ` inside the fixed algebraic closure
`AlgebraicClosure ℚ` (Vasiu's `Qbar`).

Only the codomain is modelled here; the source-specific value `E(G,X)` remains
external, because the Shimura datum `X` and its Hodge-cocharacter class `[μ_X]`
are not formalized in this repository. -/
structure ReflexNumberField where
  /-- The underlying subfield of the fixed algebraic closure of `ℚ`. -/
  field : IntermediateField ℚ (AlgebraicClosure ℚ)
  /-- A reflex field is a number field: it is finite over `ℚ`. -/
  finiteDimensional : FiniteDimensional ℚ field

namespace ReflexNumberField

/-- The finite-dimensionality carried by a `ReflexNumberField` is available as
an instance for its own underlying field.  It is deliberately *not* a global
instance on all intermediate fields: only the fields packaged as reflex fields
are known to be finite over `ℚ`. -/
instance instFiniteDimensional (E : ReflexNumberField) :
    FiniteDimensional ℚ E.field := E.finiteDimensional

/-- Two reflex fields are equal as soon as their underlying intermediate fields
are equal: the finite-dimensionality component is a proposition, so the wrapper
equality is as robust as the equality of `.field`. -/
@[ext] theorem ext {E₁ E₂ : ReflexNumberField} (h : E₁.field = E₂.field) : E₁ = E₂ := by
  cases E₁; cases E₂; subst h; rfl

/-- Equality of reflex fields is *equivalent* to equality of the underlying
subfields of `Qbar`. -/
theorem ext_iff' {E₁ E₂ : ReflexNumberField} : E₁ = E₂ ↔ E₁.field = E₂.field :=
  ⟨fun h => congrArg field h, ext⟩

/-- `ℚ` itself, as a reflex field: the bottom subfield of `Qbar`.  This is the
reflex field of a Shimura datum whose Hodge-cocharacter class is defined over
`ℚ`. -/
noncomputable def rat : ReflexNumberField where
  field := ⊥
  finiteDimensional := inferInstance

@[simp] theorem rat_field : rat.field = ⊥ := rfl

/-- **Vasiu §6.5.1.1(c) — the reflex compositum.**  The compositum `E₁ · E₂` of
two reflex fields inside the fixed algebraic closure `Qbar`, i.e. the smallest
subfield of `Qbar` containing both.  In Mathlib this is the lattice join of
intermediate fields; finite-dimensionality is supplied by
`IntermediateField.finiteDimensional_sup`. -/
noncomputable def composite (E₁ E₂ : ReflexNumberField) : ReflexNumberField where
  field := E₁.field ⊔ E₂.field
  finiteDimensional := IntermediateField.finiteDimensional_sup E₁.field E₂.field

@[simp] theorem composite_field (E₁ E₂ : ReflexNumberField) :
    (composite E₁ E₂).field = E₁.field ⊔ E₂.field := rfl

/-- The compositum is commutative. -/
theorem composite_comm (E₁ E₂ : ReflexNumberField) :
    composite E₁ E₂ = composite E₂ E₁ :=
  ext (by simp [sup_comm])

/-- The compositum is associative. -/
theorem composite_assoc (E₁ E₂ E₃ : ReflexNumberField) :
    composite (composite E₁ E₂) E₃ = composite E₁ (composite E₂ E₃) :=
  ext (by simp [sup_assoc])

/-- The compositum is idempotent. -/
theorem composite_idem (E : ReflexNumberField) : composite E E = E :=
  ext (by simp)

/-- The compositum contains its left factor. -/
theorem le_composite_left (E₁ E₂ : ReflexNumberField) :
    E₁.field ≤ (composite E₁ E₂).field := le_sup_left

/-- The compositum contains its right factor. -/
theorem le_composite_right (E₁ E₂ : ReflexNumberField) :
    E₂.field ≤ (composite E₁ E₂).field := le_sup_right

/-- `ℚ` is a neutral element for the compositum. -/
@[simp] theorem composite_rat_left (E : ReflexNumberField) : composite rat E = E :=
  ext (by simp)

/-- `ℚ` is a neutral element for the compositum. -/
@[simp] theorem composite_rat_right (E : ReflexNumberField) : composite E rat = E :=
  ext (by simp)

/-- The compositum is the least reflex field containing both factors. -/
theorem composite_le {E₁ E₂ F : ReflexNumberField}
    (h₁ : E₁.field ≤ F.field) (h₂ : E₂.field ≤ F.field) :
    (composite E₁ E₂).field ≤ F.field := sup_le h₁ h₂

/-- **Degree bound for a compositum.**  `[E₁ · E₂ : ℚ] ≤ [E₁ : ℚ] · [E₂ : ℚ]`,
the standard multiplicativity bound, taken from
`IntermediateField.finrank_sup_le`. -/
theorem finrank_composite_le (E₁ E₂ : ReflexNumberField) :
    Module.finrank ℚ (composite E₁ E₂).field
      ≤ Module.finrank ℚ E₁.field * Module.finrank ℚ E₂.field :=
  IntermediateField.finrank_sup_le E₁.field E₂.field

end ReflexNumberField

end VasiuICM

#print axioms VasiuICM.ReflexNumberField.composite
#print axioms VasiuICM.ReflexNumberField.finrank_composite_le
