# Aristotle Integration: 2026-09-09

Input: `/Users/pencilbard/Downloads/output-final_aristotle.zip`, downloaded
2026-09-09. Base checkout: `e1285e3`. The archive has no Git metadata, so this
is a selective source-snapshot integration, not a merge of donor Git history.
The pinned Lean toolchain and Lake manifest match and are unchanged.

## Accepted Mathematics

- Component geometry: polynomial-localization presentations over a general
  characteristic-zero field, including the second cyclotomic factor; product
  scheme components; geometric connectedness of the fixed level-three
  components over `K0 = Frac(W(algebraicClosure (ZMod p)))`.
- Integral level-three algebra: smoothness, nonempty geometric fibres,
  surjectivity, and the generic-fibre isomorphism at the actual modular prime.
  The extension property remains an explicit existing `HasExtensionProperty`
  hypothesis of the conditional ICM theorem, not an imported axiom.
- Cover normalization: the actual relative normalization of the base model
  in the generic cover, constructed using Mathlib's normalization. M1 now
  uses this construction in place of five supplied normalization arguments.
- Arithmetic bases: the reflex-generated identity Galois base and the
  distinct Witt-fraction-field comparison base; healthy-regular restriction
  along equal reflex primes and `p != 2` from `5 <= p`.
- Represented groups: centrality and finiteness of the SL2 adjoint kernel,
  explicit adjoint entry formulas, finiteness and finite presentation of
  `SL2 -> PGL2`, and the sign involution with parity identities.
  Faithful flatness of this map remains open.
- CM arithmetic: local completion-product equivalences, continuous finite-
  adele base change, and injectivity of the CM tensor comparison. Global
  surjectivity and the CM reciprocity law are not claimed.
- Obstruction and example results: arbitrary boundaries can have empty
  generic schemes; the cyclotomic two-level tower is genuinely nonconstant
  but is not the required tower over the modular level-three model.
  The empty-boundary counterexample is about B alone: it does not show
  impossibility under the full production hypotheses, which also assume
  existence of a base integral canonical model.

All accepted proofs are stored inside RequestProject; no dependency points
to the extracted archive or another Downloads checkout.

## Deliberate Exclusions And Repairs

- `StandardModularFixedModelBoundary.lean` and its `M1Production` consumers
  were excluded. Its own documentation says it ignores group and level
  indices. Assigning one curve to all those indices is not the required
  canonical-model functor, and does not justify its isomorphism claims as
  Shimura-theoretic statements.
- The one-field `Va3LevelThreeExtensionProperty` structure was not retained;
  the conditional theorem takes `ICMGeometry.HasExtensionProperty` directly.
- No source text, MinimalCore, toolchain, runner or AGENTS changes were
  imported. Existing focused audits and regression files missing from the
  archive were preserved, not deleted. The global report subsystem stays
  retired. Archive status files and historical reports were not copied over
  current authoritative state.
- The changed component contract records geometric connectedness over a
  distinct K0, following Va3 6.2.3, line 4712. It still carries an E-level
  component comparison and `targetComponentBaseChangeIso`. Those stronger
  requirements remain obligations; the K0 theorem alone does not derive
  them. The updated R6 source reflects the field/type changes.

## Actual Remaining Interface

`modularTransferData` still takes `B`, `baseModel`, `baseModel_isICM`,
`baseTower`, `coverModel_proEtale`, and `coverModel_isICM`, in addition to
the prime bound and standard derived central-isogeny hypothesis. The five
cover-normalization object/proof arguments are constructed internally.

`modularHonestM1Witness` still takes the complete `sourceData`,
`tower_nonconstant` and `transfer_nontrivial`. The optional
`modularVa3SourceDataProducer` supplies E, hrestrict and hp2 internally but
still accepts fourteen dependent fields. Its conditional C producer still
assumes a selected component, original-base geometric connectedness and
isomorphy of the actual generic comparison. This is not a completed C.

The anti-vacuity count remains 12/14; 0/17 source inputs have been eliminated
from the final witness interface. The helper producer's three internally
supplied fields are recorded separately, not promoted to a completed M1
source package. M1 and Target M remain open.

## Verification

Targeted integration build in progress. No full-project build or global
semantic audit is being used. Final results will be recorded before commit.
