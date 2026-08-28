# Cheap-cluster source-type repair — the Weil-restriction source field `F`

This report records the repair selected as item **#1** of the priority table of
`GLOBAL_SOURCE_TYPE_CENSUS.md` §13: the cheapest high-confidence source-type
defect that does *not* depend on the ℚ-algebraic-group carrier.

Scope of the change: **inputs only.**  No endpoint statement was weakened or
strengthened, no new Moonen mathematical endpoint was added, and no proof was
altered to satisfy a gate.

---

## 1. The source statement

Vasiu, `math/0307098` §6.5.1 (as transcribed in
`MOONEN_CLAIM_595_GOOD_HODGE_COVER_SOURCE_AUDIT.md`).  After the product
reduction one may assume the adjoint group is of the shape

```text
G = Res_{F/ℚ} G^s,     F a totally real number field,
                       G^s an absolutely simple adjoint F-group,
```

and unramifiedness of `G` over `ℚ_p` forces `F` to be **unramified at `p`**.

Three separate source objects/properties therefore occur:

1. `F` — a totally real number field;
2. `F` unramified at the rational prime `p`;
3. `G^s` absolutely simple adjoint over `F`, and `Res_{F/ℚ}` itself.

Items 1 and 2 are pure number-field theory.  Item 3 is algebraic-group theory.

---

## 2. Pre-repair signature and why it was detached

```lean
structure GoodHodgeCoverWeilRestrictionSource (T) (A) where
  F : Type u
  IsTotallyReal : Type u → Prop
  F_totallyReal : IsTotallyReal F
  SimpleAdjointGroupOverF : Type u
  IsAbsolutelySimpleAdjoint : Type u → Prop
  ...
  WeilRestriction : Type u → Type u → Type u
  groupAsWeilRestriction : A.Group ≃ WeilRestriction F SimpleAdjointGroupOverF
  IsUnramifiedNumberFieldAt : Type u → ℕ → Prop
  ...
```

Census classification: `DETACHED_SEMANTIC_PREDICATE`
(`GLOBAL_SOURCE_TYPE_CENSUS.md` §4.0).  The defect is not that the mathematics
is external — it is that *no argument of the predicates determines the intended
property*.  `IsTotallyReal` is applied to a bare type with no field, ℚ-algebra
or finiteness structure, so a caller may instantiate it by `fun _ => True`;
likewise for `IsUnramifiedNumberFieldAt`.  `WeilRestriction` is an arbitrary
binary type operation, so `groupAsWeilRestriction` is an equivalence of bare
types.

---

## 3. What was repaired

New file `RequestProject/Concrete/TotallyRealSourceField.lean`:

```lean
def IsUnramifiedNumberFieldAt (F : Type*) [Field F] [NumberField F] (p : ℕ) : Prop :=
  ¬ ((p : ℤ) ∣ NumberField.discr F)

structure TotallyRealUnramifiedField (p : ℕ) where
  carrier : Type u
  [field : Field carrier]
  [numberField : NumberField carrier]
  [totallyReal : NumberField.IsTotallyReal carrier]
  unramifiedAtP : IsUnramifiedNumberFieldAt carrier p
```

together with

| declaration | role |
| --- | --- |
| `isUnramifiedNumberFieldAt_of_algEquiv` | the notion is an invariant of the ℚ-isomorphism class (`NumberField.discr_eq_discr_of_algEquiv`) |
| `rat_isUnramifiedNumberFieldAt` | **positive witness**: ℚ is unramified at every prime (`Rat.numberField_discr`) |
| `exists_ramified_prime_of_one_lt_finrank` | **negative witness / non-vacuity**: every number field of degree `> 1` is ramified at some prime (`NumberField.abs_discr_gt_two`) |
| `TotallyRealUnramifiedField.rat` | the retyped datum is inhabited |
| `TotallyRealUnramifiedField.finrank_pos` | `0 < [F : ℚ]` |

The two witnesses are what distinguish a genuine definition from a predicate
that is satisfied by everything or by nothing: `IsUnramifiedNumberFieldAt` is
provably satisfiable and provably not universally satisfied.

The signature in `RequestProject/Conditional/GoodHodgeCoverData.lean` now reads

```lean
field : TotallyRealUnramifiedField.{u} A.p
SimpleAdjointGroupOverF : Type u
simpleAdjointGroup : Group SimpleAdjointGroupOverF
IsAbsolutelySimpleAdjointOverF : (H : Type u) → [Group H] → Prop
simpleAbsolutelySimpleAdjoint : IsAbsolutelySimpleAdjointOverF SimpleAdjointGroupOverF
weilRestriction : Type u → Type u
weilRestrictionGroup : (H : Type u) → [Group H] → Group (weilRestriction H)
groupAsWeilRestriction : A.Group ≃* weilRestriction SimpleAdjointGroupOverF
```

with `abbrev F S := S.field.carrier` and three derived theorems replacing former
*fields*: `field_unramifiedAtP`, `field_isTotallyReal`, `field_finrank_pos`.

---

## 4. What was deliberately **not** faked

* **Weil restriction.**  `Res_{F/ℚ}` of an algebraic group is a functor on
  `F`-group schemes.  It is not definable over bare types, and Mathlib (pinned
  version) has no algebraic-group Weil restriction.  It therefore stays external.
  The only improvements made are structural, not semantic: it is now a *unary*
  operation belonging to this structure (hence indexed by the actual `field`
  rather than by an arbitrary second type argument), it must carry a `Group`
  structure, and the comparison with `A.Group` is a **monoid isomorphism `≃*`**
  rather than a bare `Equiv`.
* **Absolute simplicity of the adjoint group over `F`.**  Same reason; it is
  now a predicate of this structure on a group, not on a bare type.
* **Dedekind's ramification theorem.**  `IsUnramifiedNumberFieldAt` uses the
  discriminant criterion `p ∤ d_F`.  Its equivalence with `e(P | p) = 1` for all
  `P ∣ p` — the form Vasiu states — is classical but is **not** formalized here.
  This is disclosed in the definition's docstring and is why the field is
  classified `TYPE_FAITHFUL_BLUEPRINT` rather than `TYPE_EXACT` in
  `GLOBAL_SOURCE_TYPE_CENSUS.md` §4.1.

---

## 5. Post-repair classification

Governing status moves

```text
DETACHED_SEMANTIC_PREDICATE  →  SOURCE_INDEXED_BUT_UNDER_TYPED
```

recorded machine-readably by `@[moonenv_source_type_status …]` in
`RequestProject/Audit/SourceTypeCensus.lean`, and prose-wise in
`GLOBAL_SOURCE_TYPE_CENSUS.md` §4.1, §12 and §13.  The G3 justification in
`RequestProject/Audit/Registry.lean` was rewritten to state exactly which half
is repaired and which half is not.

Field-by-field: `field` is `TYPE_EXACT`, `field.totallyReal` is `TYPE_EXACT`,
`field.unramifiedAtP` is `TYPE_FAITHFUL_BLUEPRINT`, and the three group-side
fields remain `SOURCE_INDEXED_BUT_UNDER_TYPED`, blocked on cluster 4
(`Q_ALGEBRAIC_GROUP_CARRIER_FEASIBILITY.md`).

---

## 6. Anti-recurrence guard

`RequestProject/Audit/GateTests.lean` gains a **cheap-cluster guard** that fails
elaboration (hence `lake build`) if

* any of the retired fields `F`, `IsTotallyReal`, `F_totallyReal`,
  `IsUnramifiedNumberFieldAt` reappears as a *field* of
  `VasiuICM.GoodHodgeCoverWeilRestrictionSource`; or
* the typed datum `field` disappears; or
* any of `VasiuICM.TotallyRealUnramifiedField`,
  `VasiuICM.IsUnramifiedNumberFieldAt`,
  `VasiuICM.rat_isUnramifiedNumberFieldAt`,
  `VasiuICM.exists_ramified_prime_of_one_lt_finrank` is deleted.

The check is scoped to the fields of that one structure, so an unrelated
same-named declaration elsewhere is not banned.

---

## 7. Blast radius and honesty statement

`GoodHodgeCoverWeilRestrictionSource` has no consumers in the repository other
than the audit registry and the census, so the retyping changed no endpoint,
no proof and no theorem statement.

Honesty statement, unchanged in substance by this repair:

* **Target H** is closed as a repository-hygiene target only.
* **Target O** remains open: the group side of this signature, and the other
  signatures listed in `GLOBAL_SOURCE_TYPE_CENSUS.md`, are still under-typed.
* **Target M** remains open: no actual Shimura-theoretic instance is
  constructed, and this repair does not construct one.  Producing an inhabitant
  of `TotallyRealUnramifiedField` (e.g. ℚ) is a witness that the *field datum*
  is non-vacuous; it is not a Shimura-theoretic instance.
