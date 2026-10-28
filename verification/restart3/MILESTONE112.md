# M112 — Actual finite flat framed cover and tensor-chart sections

Over an arbitrary affine base, the original proper abelian family admits a produced finite affine cover on which each original identity-divisor module is actually framed. Affine intersections are affine by relative separatedness. The literal structure-map rings, and the actual framed divisor sections, are flat over the base. No reduced or noetherian assumption is used, and no finite-generation claim for chart coordinate rings is made.

For any actually framed module sheaf, FramedTensorChartSections produces the genuine affine tensor chart of the geometric base change and a D-linear equivalence between D tensor_B original chart sections and sections of the native pulled-back sheaf. Its pure-tensor formula is the actual base scalar multiplied by the restricted native pullback of the original section. Both projection equations and the exact chart range are retained; neither a chart nor a section comparison is assumed as an input.

OriginalDivisorFiniteFlatCechCoverV2 and FramedTensorChartSectionsV2 passed fixed-limit Lean 4.28.0 checks (180 seconds, 200000 heartbeats, 6500 MB, one worker). All five exported theorem axiom prints contain only propext, Classical.choice, and Quot.sound. Source bytes match the successful immutable probes. One harmless unused-section-variable warning remains in the cover module.

These are local geometric and algebraic producers, not relative H0 base change. In particular a general finite-cover H1 vanishing means im d0 = ker d1, not surjectivity of d0 onto all C1. Proper cohomological finiteness, global arbitrary-base H0 comparison, and finite local freeness remain open; no finite-complex or desired differential-surjectivity premise is inserted.
