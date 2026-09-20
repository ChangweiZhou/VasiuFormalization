# Round report — `hproj` is wired in as a theorem, and the quasi-compactness clause is reduced to the ambient model

Date: 2026-09-19.  Toolchain: Lean v4.28.0 / Mathlib v4.28.0 (pinned).  The
full `lake build` is clean and free of `sorry`, `admit`, custom axioms and
unsafe declarations.

## 1. Va3 6.2.3's field `K` no longer has a caller input

`StandardModularActualProductionProjection.lean` already contained the
argument-free theorem

```
ActualModularProductionInput.va3WiringInputs_hproj
```

— the `𝓜`-coordinate naturality equation of the field `K`: on the generic
fibre of the selected integral component `C''_p`, the Hodge-cover
normalization `ν : 𝓜₁ → 𝓜` agrees with the component comparison followed by
Deligne's generic Shimura functoriality morphism into the base model
([Va3, Lemma 6.2.3] through 3.2.14–3.2.15, with 6.1.2).  That module, however,
was a leaf: nothing imported it, and `Va3WiringInputs` still carried the
equation as the caller field `hproj`.

This round wires it in.

* `RequestProject/Vasiu/StandardModularActualProductionIndex.lean` now imports
  `StandardModularActualProductionProjection`.
* The field `hproj` has been **deleted** from `Va3WiringInputs`.
* `Va3WiringInputs.va3K` — Va3 6.2.3's field `K` at the actual production
  index — is built from the theorem, not from a caller argument.
* No replacement wrapper or assumption was introduced, and the fourteen
  modules that transitively depend on the index needed no repair.

## 2. Va3 6.2.3's quasi-compactness clause is exactly ambient quasi-compactness

New module `RequestProject/Vasiu/StandardModularVa3AmbientQuasiCompact.lean`:

* `quasiCompact_descendedToAmbient` — the descended morphism
  `𝒞_p ⟶ 𝓜_{O_(v₂)}` is quasi-compact, being integral ([Va3, §2.4]), hence
  affine;
* `quasiCompact_baseModelOverTargetPrime` — quasi-compactness of the ambient
  integral canonical model `𝓜 ⟶ Spec O_(v)` ([Va3, 3.2.3]) is inherited by its
  base change `𝓜_{O_(v₂)} ⟶ Spec O_(v₂)`;
* `quasiCompact_descendedComponent_of_baseModel` — hence Va3 6.2.3's
  quasi-compactness clause for the descended component follows from
  quasi-compactness of `𝓜`, using
  `Va3EffectiveGaloisComponentDescent.descendedToAmbient_over`.

New module `RequestProject/Vasiu/StandardModularVa3DescendedQuasiCompact.lean`
supplies the converses, so that the trade is provably lossless:

* `quasiCompact_baseModelOverTargetPrime_of_descendedComponent` — the clause
  implies quasi-compactness of `𝓜_{O_(v₂)}`, the descended morphism being
  surjective (right cancellation, `VasiuICM.quasiCompact_of_surjective_comp`);
* `quasiCompact_baseModel_of_baseModelOverTargetPrime` — and quasi-compactness
  descends back through the affine, surjective arithmetic base morphism
  `Spec O_(v₂) ⟶ Spec O_(v)`;
* `quasiCompact_descendedComponent_iff`,
  `quasiCompact_descendedComponent_iff_baseModel` — the two equivalences.

Consequently the wiring input was replaced:

* `Va3WiringInputs.hqc` (the opaque clause about the Mumford-descended
  component, which moreover mentioned the former field `hproj` in its own
  statement) is gone as a field.  The structure now carries
  `hqcBase : QuasiCompact M.baseModel.structureMorphism`, a standard property
  of Va3's ambient model of [Va3, 3.2.3].
* `Va3WiringInputs.hqc` survives as a **derived theorem** with the same name
  and statement, so every downstream consumer is unchanged.

`Va3WiringInputs` therefore now has exactly two fields: `hqcBase` and
`baseAction`.

## 4. The three [Va3, §2.1] clauses for `G₂(𝔸_f)` are gone from the Hecke input bundles

`Va3CorrectedHeckeInputs` and `Va3FullHeckeInputs` still carried `htopFull`,
`hlcFull`, `htdFull` as caller fields even though all three are theorems
(`StandardModularAdelicTopologicalGroup.fullAmbientGroup_isTopologicalGroup`,
`fullAmbientGroup_locallyCompact`, `fullAmbientGroup_totallyDisconnected`,
the last from the compact open integral level of `G₂(𝔸_f)`).  The three fields
have been deleted from both bundles and every consumer now uses the theorems;
`Va3CorrectedHeckeCore.toInputs` no longer supplies them.  No replacement
assumption was introduced.

## 5. Not achieved

Quasi-compactness of the ambient model itself is **not** proved: at infinite
prime-to-`p` level it does not follow from the integral-canonical-model
predicate (which supplies smoothness, surjectivity, the generic-fibre
identification and the extension property), nor from the compact-open tower
carried by `ActualModularProductionInput`, whose projections are not asserted
to be affine.  What is now settled is that this single ambient property is the
**entire** content of Va3 6.2.3's quasi-compactness clause at the actual
modular production index.

Also still open, unchanged by this round: `baseAction`, `hbaseLevel`, `hequiv`,
nonconstancy of the base compact-open tower, and the production input itself.
