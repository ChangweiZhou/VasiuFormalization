# Target-M Residual-Boundary Census

**Updated:** 2026-08-30 (Revision 5.5 hostile-audit correction)

This is the current source-boundary ledger for
`RequestProject/Vasiu/TargetMSpine.lean`. It supersedes the earlier R0 census.

## Closed Standard-Mathematics Edges

| Edge | Current theorem-level status |
| --- | --- |
| Fppf descent of smoothness | Closed through `SmoothFppfDescent.smooth_of_pullback_snd_of_fppf`; consumed by the transfer path |
| Cover/target/adjoint levels | All nine p-adic, away-from-p, and finite-adelic levels are actual compact-open subgroups |
| Integral fixed models | Constructed for `GL2`, `GL2 x G_m`, and represented `PGL2` |
| Integral model carrier | Direct flatness and generic-fibre isomorphisms; no modular `modelReductive` dependency |
| Integral/rational represented `PGL2` root generation | Constructed explicitly; this is weighted-root mathematics, not a reductivity certificate |
| Rational adjoint fppf quotient | Closed by the two Laurent charts and finite-cover faithful-flatness descent; consumed internally |
| Corollary 5.8.6 wiring | The fitted `HEq` predicates are deleted; good embedding is derived from the exact closure premise, perfectness, and prime bound |
| M1 clause indexing | Twelve modular clauses are filled by `M1Production.modularHonestM1Witness` |

These items must not be listed as active residuals.

## Upstream Modular Boundaries

| Boundary | Current carrier | Exact issue | Classification |
| --- | --- | --- | --- |
| Reductive modular closure | `GoodEmbeddingBoundary.IsReductiveZariskiClosureWithRespectTo` at `ModularCurveGoodLattice.context` | The represented closure and `HasCompleteSplitA1Presentation` are constructed; connect that presentation to genuine SGA 3 reductivity | semantic/source gap |
| Unramified models and hyperspecial levels | fixed `GL2`, represented `PGL2`, and `GL2 x G_m` models plus actual `Q_p` subgroups | Prove smooth connected reductive geometric fibres and equality of each named level with model integral points; flatness is insufficient | source theorem/construction gap |
| Good embedding | arbitrary `GoodEmbeddingBoundary`, `VasiuCorollary586`, and `goodEmbeddingAtP_of_reductiveZariskiClosure` | Fix the actual modular predicates and consume Corollary 5.8.6 at that context; remove arbitrary `E` and `corollary586` | semantic/source gap |
| Generic Shimura variety | `ModelGeometryBoundary.genericShimuraVariety` | The result type does not tie the supplied scheme or test class to the group, datum, or finite-adelic level | semantic gap |
| Canonical model | bare `ComplexUniformization` plus `ModelGeometryBoundary` | Missing algebraicity, Galois/Hecke equivariance, all-special-pair reciprocity, uniqueness, and a fixed healthy-regular test class | stronger narrow external theorem/interface needed for M1 |
| Production level/tower | coarse full-level `j`-line and weak `FiniteLevelTower` | Use a neat principal level `N >= 3` and the stronger compact-open-indexed finite-etale tower; the coarse `j`-line is auxiliary | design/construction gap |
| Base/cover geometry | arguments of `correctedPreabelianTransferData` | Base ICM, cover normalization, pro-etale map, cover ICM, and nonconstant tower remain inputs | construction gap |
| Standard derived isogeny | `SGA3StandardSL2AdjointCentralIsogeny` | Exact `SL2 -> PGL2` source theorem at constructed objects | standard external theorem unless proved internally |

The malformed universal Hodge-cover isogeny row is retired.  Its former
`AbelianTypeRealization.derived` was caller selected and not an actual derived
subgroup.  The modular transfer constructs the exact target-derived maps it
uses; a future general formalization of 6.5.1.1(b) must first construct actual
derived subgroups.

## Va3 Lemma 6.2.3 Source Package

No modular producer exists for
`Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData`. Its fields are:

| # | Field | Status and role |
| ---: | --- | --- |
| 1 | `E` | finite Galois arithmetic base, action, and quotient; open construction |
| 2 | `C` | generic connected-component comparison; open construction |
| 3 | `I` | selected integral source component; open construction |
| 4 | `A` | extension datum and semilinear action; open construction |
| 5 | `K` | component/base-change compatibility; open coherence proof |
| 6 | `Q` | effective Galois component descent; Vasiu/Mumford source mathematics |
| 7 | `H` | target component stabilizer and compact open; open construction |
| 8 | `R` | compact quotient and pro-etale realization; open construction/source mathematics |
| 9 | `P` | finite-adelic map compatibility; open coherence proof |
| 10 | `hrestrict` | healthy-regular restriction; blocked by caller-selected test-class semantics |
| 11 | `N` | normal-flat generic clopen extension; source theorem |
| 12 | `SFF` | selected-source-component faithful flatness; Vasiu content |
| 13 | `T` | extension-property descent along the pro-etale cover; Vasiu content |
| 14 | `G` | compact-level generic open-and-closed embedding; Vasiu content |
| 15 | `hp2` | free from `5 <= p` |
| 16 | `V` | Va3 Remark 3.2.15 integral open-and-closed continuation; Vasiu content |
| 17 | `F` | pro-finite integrality of the compact quotient; should be derived from finite levels |

The dependency order begins `E -> C -> I -> A -> K -> Q`. `Q`, `SFF`, `T`,
`G`, `V`, and `F` are not fair permanent imports: they are material steps of
Vasiu's argument.

## Endpoint Qualification

`targetMSpine` is a real theorem deriving its conclusion from
`Va3Lemma623SourceData.toTransferTheorem`. The normalization comparison, ICM
transport, closed immersion, and smoothness contain genuine internal proofs.

However, the open-immersion clause is supplied by
`V.integral_isOpenImmersion`, where `V` is the unproved Va3 Remark 3.2.15
field. Therefore the endpoint is a conditional implementation of the Va3
transfer, not a source-certified proof of the theorem.

## Anti-Vacuity Qualification

`CorrectedPreabelianTransferData.actual_content` proves only weak structural
consequences and is satisfied by degenerate probe models. It must not be cited
as excluding trivial groups or point-valued models.

The production anti-vacuity carrier is `HonestM1Witness`, which requires:

- positive dimension;
- a nonzero root subgroup and nontrivial symplectic action;
- all nine compact-open levels;
- a nonconstant finite-level tower;
- nontriviality of the constructed transfer map.

The first twelve clauses are now assembled for the modular objects. The last
two and the full source package remain open.

## Scope Qualification

M1 concerns the modular `A1` case. It is a machinery nonvacuity test and does
not prove the `D_n^H`, `n >= 4`, theorem advertised by GST 8.2.4. That family
requires a separate post-M1 production root.
