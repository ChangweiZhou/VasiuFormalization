# M319 — Literal flat structure-section comparison and proper clopen descent

For the original quasicompact separated X over an affine base, a finite affine
cover, affine intersections and actual unit frames are produced. Along an
HONESTLY FLAT affine scalar extension the resulting structure-section linear
equivalence has the exact pure-tensor formula d ⊗ s ↦ q*(d) f*(s), with the
original pullback projections and literal baseSections scalar actions. No
nonflat fibre comparison or formal-completion comparison is asserted.

A second genuine geometric step proves that an actual clopen subset on a
proper surjective cover over a local base, saturated on the closed fibre,
is globally saturated and has clopen image on the original target. Proper
closed images missing the closed point are empty. Consequently a SUPPLIED
lift of the pulled-back closed-fibre partition descends. This is not a
producer of a projective/henselian lift; that effectivity premise remains open.

Focused Lean 4.28 checks: QuasiCompactStructureSheafFlatH0BaseChangeV1
7.36 s; StructureModulePullbackRingReadbackV2 3.94 s;
StructureSheafFlatH0RingReadbackV2 7.95 s;
ProperSurjectiveLocalClopenDescentV1 5.95 s. Standard axioms only
(propext, Classical.choice, Quot.sound). Fixed serialized 180 s / 200000
heartbeats / 20000 synthesis heartbeats / 6500 MB checks.

Remaining actual gate: projective henselian closed-fibre effectivity,
including the projective global-section zero-kernel gluing inverse and
uniform polynomial Artin–Rees transport to actual localized fixed-weight
complexes. Laurent terms are NOT asserted finite over the coefficient ring.
Descended geometric connectedness and unrestricted-source H0/Weierstrass
remain open. No arbitrary coherent theorem, global build/audit, or CI pass.
