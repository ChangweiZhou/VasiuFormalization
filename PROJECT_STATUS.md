# Project Status

**Authoritative status, Revision 5.2, 2026-08-28.** Older reports are
historical where they conflict with this file.

## Targets

| target | state | exact meaning |
| --- | --- | --- |
| **K-IMP** | complete | Conditional Va3 transfer implementation from typed source clauses |
| **K-CERT** | open | Construction of those clauses on actual source objects |
| **M0-T** | open | Translation-complete actual Shimura/model semantics, allowing narrow external source theorems |
| **M1** | open | First nondegenerate modular `A1` invocation of `actualTargetMSpine` |

M1 is a nonvacuity milestone, not the completion of Vasiu's theorem for
`D_n^H`, `n >= 4`. No modular `Va3Lemma623SourceData` exists yet.

## Current Mathematical Reality

The repository contains checked mathematics for represented affine groups,
Hopf ideals and quotients, normalization, local/Kummer arithmetic, quotient
and equalizer descent, torsor smoothness, cotangent/Lie base change, and the
conditional Va3 transfer assembly.

The modular branch now also contains:

- an actual `GL2` Hodge morphism, literal Deligne axioms, adjoint quotient,
  reflex field, full point-set tower, CM subgroup, and standard special pair;
- actual p-adic, away-from-p, and finite-adelic levels for cover, adjoint, and
  target, with all nine compact-open proofs and level compatibilities;
- fixed integral models for `GL2`, `GL2 x G_m`, and represented `PGL2`;
- explicit split torus/opposite-root generation proofs for integral and
  rational represented `PGL2`;
- an explicit fppf-surjectivity proof for the represented quotient
  `GL2 -> PGL2`, obtained from two Laurent charts and finite-cover descent;
- scheme-level fppf descent of smoothness;
- a compiled M1 root whose `modularHonestM1Witness` fills twelve anti-vacuity
  clauses at the exact dependent objects.

The modular constructors no longer accept rational or integral reductivity
inputs, or a caller-supplied fppf theorem for the explicit map
`GL2 -> PGL2`. The canonical fppf theorem is constructed and consumed
internally.

## Unresolved Semantics And Mathematics

- The modular integral-model carrier still depends on the legacy
  `IntegralModelAtP.modelReductive` field, whose type is weighted-root
  generation rather than source-faithful reductivity.
- The modular good-embedding predicate is a specialized stipulation, not a
  complete formal translation of Va3 5.1/5.8.
- `ModelGeometryBoundary.genericShimuraVariety` can return an arbitrary scheme
  unrelated by its type to the group, datum, or level.
- No actual scheme-level modular canonical model or nonconstant finite-etale
  tower is constructed.
- The seventeen fields of `Va3Lemma623SourceData` have no modular producer.
  In particular, effective Galois component descent, selected-component
  faithful flatness, pro-etale EP descent, the compact-level generic map,
  Remark 3.2.15, and pro-finite integrality remain source mathematics.
- `AffineGroupHopf.IsReductive` remains a misleading public name for weighted
  root generation. The fixed-model proofs do not repair that general notion.
- `CorrectedPreabelianTransferData.actual_content` is a weak consequence
  theorem, not an anti-triviality result. `HonestM1Witness` is the production
  anti-vacuity gate.

The endpoint derives normalization, ICM transport, smoothness, and other
conclusions from the source package, but its open-immersion clause is supplied
by the unproved Va3 Remark 3.2.15 field. Status prose must describe the theorem
as conditional on that source step.

## Active Decision

The shortest current edge is a fixed represented `PGL2/Z_(p)` production
certificate that lets the modular Hodge-cover path stop consuming
`IntegralModelAtP.modelReductive`. After that local containment repair, work
moves to source-faithful good-embedding and canonical generic-model semantics,
then to the actual `Va3Lemma623SourceData` producer. The K-CERT fields are the
theorem content and may not be hidden behind a new wrapper or classified as
generic infrastructure.

The post-M1 program must separately address the advertised `D_n^H` case. An
`A1` modular witness validates the machinery but does not settle that case.

## Evidence And Policy

- Active roadmap: `docs/VASIU_FULL_FORMALIZATION_ROADMAP.md`.
- Current dependency inventory: `CURRENT_FRONTIER.md`.
- Continuation ledger: `TASK_STATE.md`.
- Source ledger: `docs/SOURCE_LEDGER.md`.

Verification uses focused probes, source checks, and named builds. The retired
global semantic report and repository-wide administrative build are not used.
