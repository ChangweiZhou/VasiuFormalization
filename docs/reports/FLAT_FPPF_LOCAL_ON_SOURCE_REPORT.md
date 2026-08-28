# Round M-CRYS 6K — Stacks 02VL is a theorem, not a hypothesis

## 1. What was assumed, and what is now proved

Rounds 6E–6H-2 carried two general descent facts as explicit named hypotheses,
because the pinned Mathlib does not provide them:

```text
FlatIsFppfLocalOnSource                          (Stacks 02VL)
LocallyOfFinitePresentationIsFppfLocalOnSource   (Stacks 02VM)
```

The first is now **proved** (`RequestProject/Crystalline/FlatFppfLocalOnSource.lean`),
in the stronger form in which local finite presentation of the cover is not
needed:

```text
AlgebraicGeometry.Flat.of_comp_of_surjective :
  Flat c → Surjective c → Flat (c ≫ g) → Flat g
```

## 2. The proof

* `Module.Flat.of_faithfullyFlat_scalarTower` — for a tower `R → B → C` with `C`
  faithfully flat over `B` and flat over `R`, `B` is flat over `R`.  For an
  injective `R`-linear map `f`, the base change `C ⊗_B (B ⊗_R f)` is identified
  with `C ⊗_R f` through `AlgebraTensorModule.cancelBaseChange`, which is
  injective by flatness of `C` over `R`; a faithfully flat `B`-module reflects
  injectivity (`Module.FaithfullyFlat.lTensor_injective_iff_injective`), so
  `B ⊗_R f` is injective, and flatness follows from
  `Module.Flat.iff_lTensor_preserves_injective_linearMap`.
* `RingHom.Flat.of_comp_of_faithfullyFlat` — the same statement for ring
  homomorphisms.
* `AlgebraicGeometry.Flat.of_comp_of_surjective` — the scheme-theoretic
  statement, proved stalkwise (`Flat.iff_flat_stalkMap`): for `x : Q` pick
  `y : P` above it; `c.stalkMap y` is a flat local homomorphism of local rings,
  hence faithfully flat (`Module.FaithfullyFlat.of_flat_of_isLocalHom`), and
  `(c ≫ g).stalkMap y = g.stalkMap (c y) ≫ c.stalkMap y` is flat.

## 3. Consequences inside the project

`Va3.Dieudonne.Messing.flatIsFppfLocalOnSource` supplies the hypothesis, and the
three split-locus theorems of round 6H-2 are restated with it discharged:

```text
contractedProductQuotients_of_split_of_lfpLocal
vectorExtensionPushoutRepresentabilityLocallyFree_of_split_of_lfpLocal
vectorExtensionPushoutRepresentability_of_split_of_lfpLocal
```

each now taking only `LocallyOfFinitePresentationIsFppfLocalOnSource`
(Stacks 02VM) besides splitness.

## 4. Honest scope

Stacks 02VM is **not** proved: descent of local finite presentation along an
fppf cover is a substantially deeper statement and is left as the single
remaining general descent hypothesis of the contracted-product rounds.  The
split-locus restriction, the representability boundary and Target M are
unchanged.

## 5. Verification

* `lake build` of the new modules and of the whole project: clean.
* No `sorry`, `admit`, `axiom`, `native_decide` or `@[implemented_by]`.
* `#print axioms` on every new theorem: `[propext, Classical.choice, Quot.sound]`.
* `RequestProject/Audit/FlatFppfLocalOnSourceGuards.lean` fails the build if the
  corollaries reacquire the Stacks 02VL hypothesis, if the proof stops going
  through the stalkwise criterion and the algebraic descent lemma, or if a
  nonstandard axiom appears.
