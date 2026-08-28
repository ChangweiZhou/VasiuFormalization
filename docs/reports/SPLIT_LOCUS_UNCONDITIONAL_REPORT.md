# Round M-CRYS 6L — the split-locus contracted product is unconditional

## 1. What changed

Rounds 6E–6H-2 packaged the contracted product `E ×^K V` as a Messing vector
extension using an auxiliary structure

```text
ContractedProductQuotient.Inputs
```

whose fields were: local finite presentation of the quotient morphism `q`,
flatness and local finite presentation of `V → S`, and the two general
fppf-local-on-source descent facts

```text
FlatIsFppfLocalOnSource                          (Stacks 02VL)
LocallyOfFinitePresentationIsFppfLocalOnSource   (Stacks 02VM)
```

Round 6K proved the first of these.  Round 6L observes that on the **split
locus** neither is needed at all, and that the auxiliary structure was carrying
more than the construction ever used.

Two changes:

1. `ContractedProductQuotient.Inputs` is now the *minimal* requirement — exactly
   the two properties of the descended projection that
   `MessingVectorExtension` asks for:

   ```text
   proj_flat : Flat D.projQ.left
   proj_lfp  : LocallyOfFinitePresentation D.projQ.left
   ```

   The round-6E formulation survives as
   `ContractedProductQuotient.Inputs.of_fppfLocalOnSource` (both descent facts
   assumed) and, with Stacks 02VL discharged by round 6K, as
   `ContractedProductQuotient.Inputs.of_lfpLocalOnSource` (only Stacks 02VM
   assumed).  Nothing about the general, non-split case is weakened.

2. On the split locus the descended projection is computed outright:

   ```text
   VectorExtensionByGroup.Splitting.projQ_eq :
     (σ.contractedProductQuotient φ).projQ = fst A.overObj V.toGroup.overObj
   ```

   The projection `E ×^K V → A` is *descended* from `(e, v) ↦ proj e` along the
   quotient morphism, and for a split extension the quotient morphism is the
   explicit map `q : E ×_S V → A ×_S V` of round 6H, which already satisfies
   `q ≫ fst = fst ≫ proj`; since `q` is an epimorphism (it is an fpqc cover),
   the descended projection *is* `fst`.  Hence it is the base change of `V → S`
   along `A → S`, so it is flat and locally of finite presentation because a
   locally free vector group is.  This gives

   ```text
   VectorExtensionByGroup.Splitting.inputs :
     (σ.contractedProductQuotient φ).Inputs
   ```

   with no hypotheses beyond the splitting itself.

## 2. Consequences

The three split-locus theorems now assume **splitness alone**:

```text
contractedProductQuotients_of_split                        (round-6E geometric input)
vectorExtensionPushoutRepresentabilityLocallyFree_of_split (round-6D pushout boundary)
vectorExtensionPushoutRepresentability_of_split            (round-6C finite-free boundary)
```

Neither Stacks 02VL nor Stacks 02VM occurs in their statements or anywhere in
their dependency closures — this is machine-checked, see §4.

Because of that, the three round-6K corollaries
`…_of_split_of_lfpLocal` would have become verbatim duplicates carrying an
unused hypothesis; they were deleted, and the deletion is recorded in a note at
the end of `RequestProject/Crystalline/FlatFppfLocalOnSource.lean`.  The general
theorem `flatIsFppfLocalOnSource` (Stacks 02VL) of round 6K is unaffected and is
still what powers `Inputs.of_lfpLocalOnSource`.

## 3. Honest scope

* Stacks 02VM is still **not** proved.  It is now only relevant to the
  **general, non-split** contracted product, through
  `Inputs.of_lfpLocalOnSource`.
* Splitness is a genuine restriction: a general extension is only fppf-*locally*
  split, and the general effectivity of fppf descent for the affine torsor
  `E ×_S V → E ×^K V` (Stacks 0246/02L5) remains open.  The non-vacuity of the
  split hypothesis is witnessed by the trivial extension `A ×_S K`, as in round
  6H.
* The representability boundary of the abelian-scheme rounds and Target M are
  unchanged.

## 4. Verification

* Full `lake build`: clean, 0 errors.
* No `sorry`, `admit`, `axiom`, `native_decide` or `@[implemented_by]` in the new
  or edited files.
* `#print axioms` on every declaration of the round:
  `[propext, Classical.choice, Quot.sound]`.
* `RequestProject/Audit/SplitLocusUnconditionalGuards.lean` fails the build if
  * the split-locus declarations reacquire either fppf-local-on-source
    hypothesis in their types, **or** either statement reappears anywhere in
    their transitive dependency closure (the closure walk was tested against a
    deliberate positive case, so it is not vacuous),
  * `Inputs` stops being the two-field minimal structure,
  * the split-locus input stops going through `projQ_eq`,
  * or a nonstandard axiom appears.
* `RequestProject/Audit/FlatFppfLocalOnSourceGuards.lean` was retargeted at the
  now-unconditional split-locus theorems and checks both forbidden statements.
