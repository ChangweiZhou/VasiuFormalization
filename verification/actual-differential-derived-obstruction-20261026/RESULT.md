# Original differential-coefficient boundary

Base: ChangweiZhou/VasiuFormalization, existing branch
`claude/vigilant-feynman-rglq6l`, verified remote head
`cc62483c5e7d57e5b018d4d75d7e695eb1cf91c3`.

New source: `RequestProject/Vasiu/AbelianCurveDifferentialDerivedObstruction.lean`.

## Constructed result

The actual sheaf map multiplying by an original global differential frame
induces an additive and Γ(A,O)-linear isomorphism
`Ext^q_A(O,O) ≃ Ext^q_A(O,Ω)` for every q. Compatibility with the original
base-ring action is explicit via the structural pullback `A.hom.appTop`.
Composing the actual principal-parts boundary yields the literal
`delta_n(z).comp (Ext.mk₀ (unitHomOfTopSection ω))`.
Its kernel is exactly the image of the ORIGINAL global positive-divisor
projection, and it therefore kills every such projected global section.

The `OfFrame` interface must be instantiated with the SAME ω used in the
accepted local-residue producer. The convenience produced-frame wrappers
use the existing global-frame existence theorem, but their choice is not
asserted to be definitionally the witness of any other existential theorem.
The result is not yet a separately packaged K-linear equivalence.

## Exact remaining critical path

This supplies `omega_* delta_n`, not the proper trace. Still required:

1. Construct `trOmega : Ext^1_A(O,Ω) -> K` for the ORIGINAL arbitrary-field
   proper smooth curve.
2. Prove the local trace/connecting comparison with the accepted Taylor
   residue on the same frame/chart.
3. Apply the checked projected-boundary vanishing. Residue-zero lifting
   remains a separate converse; no nonzero image/rank/H1 result follows here.

The existing arbitrary-base projective-space S3B trace only acts on its
actual Laurent/Čech totals. Transferring it requires an actual closed
projective embedding of A, its regular-immersion atlas, the differential
adjunction identification, and comparison with original Ext. Those are
not fields of AbelianSchemeCore and are not assumed by this source.
Standalone integrality and finite-potent/Tate infrastructure were not begun.

## Verification scope

Final focused check and axiom output: `verification/final-check.json` and
`verification/AbelianCurveDifferentialDerivedObstruction.log`.
Four exported axiom reports use only propext, Classical.choice, Quot.sound.
The eight restored published prerequisites are exact Git-blob matches
recorded in `verification/published-prerequisite-blobs.json`; their focused
checks are in `verification/exact-prerequisite-checks.log`.
Existing 178-module accepted artifacts were reused read-only, not rebuilt.
Only the shared pinned Lean 4.28/Mathlib runtime was reused; no Faltings
project source or compiler target was touched.
Limits remain one Lean process, 6500 MB, 180 seconds, 200000 heartbeats.
No full build, global audit, CI claim, or new branch.
Publication of this checked source and verification notes was separately authorized.

Independent semantic review found no circular trace/vanishing assumption
and confirmed that this supplies precisely the original coefficient
transport needed by the direct trace reduction, with the caveats above.
