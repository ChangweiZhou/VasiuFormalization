# Current checked frontier: 2026-10-06 affine coefficient pushout

The actual affine Weierstrass coordinate ring now commutes with arbitrary coefficient base change: its canonical coefficient square is a pushout in CommRingCat. The quotient map preserves the original coefficients and both coordinate generators. A generic AdjoinRoot coefficient pushout was proved explicitly and applied to the concrete Weierstrass polynomial.

Two new focused named modules passed, with six named axiom closures exactly propext, Classical.choice and Quot.sound. They require only arbitrary commutative coefficient rings and a ring map; no domain, smoothness or supplied pushout assumption is needed. See the [endpoint report](docs/AFFINE_COEFFICIENT_BASE_CHANGE_2026-10-06.md) and [focused evidence](verification/affine-base-change-20261006/INDEX.json).

The earlier domain and irreducibility theorems for the actual projective cubic remain checked, as does the recursive whole P/Q marked-tripling tower. Their accepted checks were not rerun or counted as new mathematics here.

Next: actual Y-chart coefficient transport, overlap compatibility and the glued projective pullback. Actual geometric-fibre integrality/connectedness, relative group/multiplication/torsion/full-basis constructions, arbitrary prime-to-p levels and the actual all-level producer remain unfinished. Pure 3-power levels are not cofinal among prime-to-p levels. The final pre-abelian integral model is not complete.

End-to-end work continues after this checkpoint. No full-project build, CM-reciprocity detour or Va3-interface weakening is claimed.

## Historical text

The preceding cubic-domain frontier is [preserved verbatim](docs/archive/CURRENT_FRONTIER_before_affine_base_change_20261006.md), Git blob `0737d9b4dab3335f01a7aee63a41f1bd4bad7a1e`. Its links retain the complete older frontier. Historical task records remain linked from [TASK_STATE.md](TASK_STATE.md).
