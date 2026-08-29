# Project Status

**Authoritative status, Revision 5.3, 2026-08-29.** Older reports are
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
- exact fixed-model coordinate identifications, direct flatness proofs, and
  actual generic-fibre equivalences for those models;
- the actual scheme-theoretic image and integral schematic closure of the
  rank-two modular symplectic embedding, with zero defining Hopf ideal and an
  explicit bialgebra equivalence to fixed `GL2/Z_(p)`;
- smoothness and connectedness of every field-valued fibre of that exact
  represented closure, proved from the principal-localization presentation of
  fixed `GL2/Z_(p)` and transported through the bialgebra equivalence;
- an explicit bialgebra equivalence from every field-valued fibre of that
  closure to standard represented `GL2` over the same field;
- the actual determinant character and represented determinant-one `SL2`
  subgroup over every fibre field, transported into the exact closure fibre;
- determinant-one factorizations of both opposite represented roots through
  that `SL2`, transported at the exact dependent indices into every closure
  fibre;
- the represented coroot `t ↦ diag(t,t⁻¹)` through that same `SL2`, with
  the Weyl/coroot identity proved on all commutative algebra-valued points and
  transported into the determinant-one subgroup of every exact closure fibre;
- both weight-`±2` coroot-conjugation identities for the represented opposite
  roots, proved on all commutative algebra-valued points and transported into
  that exact determinant-one closure-fibre subgroup;
- the opposite-root Gauss decomposition on `D(1 + uv)`, proved on actual
  represented `GL2` and `SL2` points and transported into that exact dependent
  closure-fibre determinant-one subgroup;
- arbitrary-point `U⁻ T U⁺` factorization on the unit locus of the upper-left
  matrix entry, with determinant one derived from the kernel Hopf ideal and
  the theorem transported to the exact dependent closure-fibre subgroup;
- actual object-level source-faithful split rank-one data at every exact
  represented closure fibre: transported torus and opposite roots, weight
  equations, ideal-generation, coroot, Gauss, Weyl, and algebra-valued
  conjugation identities;
- a complete represented rank-one criterion package at the exact determinant-
  one closure fibre, including closed-map surjectivity for the torus and both
  roots, all-algebra rank-one identities, injective principal-cell restriction,
  and all-algebra `U⁻ T U⁺` factorization;
- point-level equality of the represented generic embedding, transported
  through the exact base-change and fixed `GL2` point maps, with the actual
  `ModularCurveGoodLattice.symplecticEmbedding`;
- the specialized complete split type-`A1` reductive-group-scheme theorem for
  the exact represented integral closure, proved from smoothness, connected
  fibres, and complete split root data after every field base change;
- elimination of the modular `reductiveZariskiClosureAtP` caller premise,
  with the represented theorem consumed through Corollary 5.8.6;
- the rational affine `j`-line, its Galois-equivariant complex points, and
  their classification as actual complex elliptic Weierstrass models up to
  variable change;
- explicit split torus/opposite-root generation proofs for integral and
  rational represented `PGL2`;
- an explicit fppf-surjectivity proof for the represented quotient
  `GL2 -> PGL2`, obtained from two Laurent charts and finite-cover descent;
- scheme-level fppf descent of smoothness;
- a compiled M1 root whose `modularHonestM1Witness` fills twelve anti-vacuity
  clauses at the exact dependent objects.

The modular constructors no longer accept rational or integral reductivity
inputs, a legacy `IntegralModelAtP.modelReductive` field, or a caller-supplied
fppf theorem for the explicit map `GL2 -> PGL2`. The canonical fppf theorem is
constructed and consumed internally. The represented adjoint integral model
is now consumed through the fixed `PGL2/Z_(p)` production certificate. The
former `HEq`-fitted modular good-embedding predicates are removed; production
fixes reductive closure to the represented split type-`A1` meaning and derives
good embedding by applying Va3 Corollary 5.8.6 to its proved theorem at the
exact modular lattice.  No caller supplies the reductive-closure proof.

## Unresolved Semantics And Mathematics

- The exact represented modular closure now satisfies the specialized complete
  split type-`A1` reductive-group-scheme predicate, and that theorem removes
  the modular reductivity caller premise.  The broader arbitrary
  `GoodEmbeddingBoundary` and its source implication remain until Gate 3D;
  this is distinct from the closed represented-closure theorem.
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

The shortest current edge is Gate 3C: the actual generic modular canonical
model at the exact represented group, modular datum, reflex field, and full
finite-adelic level.  The algebraic candidate is now the rational affine
`j`-line, whose complex points are identified equivariantly with `C` and with
complex elliptic models modulo variable change.  The immediate missing
mathematics is the analytic/adelic `j`-uniformization of the actual
`ComplexShimuraPoints` quotient.  Its closest prerequisite is the full-level
strong-approximation reduction to complex lattices or the classical modular
quotient.  Hecke compatibility, standard CM reciprocity, and uniqueness must
then be proved before the arbitrary generic-scheme choice can disappear.

After Gate 3C and arbitrary-boundary removal, work moves to the actual
`Va3Lemma623SourceData` producer. The K-CERT fields are theorem content and may
not be hidden behind a new wrapper or classified as generic infrastructure.

The post-M1 program must separately address the advertised `D_n^H` case. An
`A1` modular witness validates the machinery but does not settle that case.

## Evidence And Policy

- Active roadmap: `docs/VASIU_FULL_FORMALIZATION_ROADMAP.md`.
- Current dependency inventory: `CURRENT_FRONTIER.md`.
- Continuation ledger: `TASK_STATE.md`.
- Source ledger: `docs/SOURCE_LEDGER.md`.

Verification uses focused probes, source checks, and named builds. The retired
global semantic report and repository-wide administrative build are not used.
