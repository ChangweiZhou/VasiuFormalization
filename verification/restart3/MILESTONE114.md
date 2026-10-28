# M114 — Canonical affine section comparison and literal restrictions

FramedTensorChartRestriction proves that the actual pulled-back sections and base scalars commute with restriction, and that the tensor-chart equivalences produced with their literal pure-tensor formulas therefore commute with the actual base-linear restriction maps. No compatibility is merely assumed.

CanonicalAffineTensorSections specializes the geometric tensor-chart comparison over affine source/target bases to the literal canonical open fst-preimage(U), proves that open affine, and retains the exact scalar-times-pulled-back-section formula. No separately chosen isomorphic open is substituted in the endpoint.

ActualCechPushforwardTop identifies the actual Cech global-section module, with its appLE structural scalar action, with the native module-sheaf pushforward sections on the top open. The identity on underlying sections is proved linear using the actual structure-map equality; no cohomological base-change assertion is involved.

The focused successful candidates use Lean 4.28.0 with unchanged limits: 180 seconds, 200000 heartbeats, 6500 MB, one worker. Their printed endpoint axioms contain only propext, Classical.choice, and Quot.sound. Published sources match their successful immutable candidates.

This milestone prepares the actual finite Cech tensor square. It does not claim global flat or arbitrary H0 base change, finite local freeness, or proper cohomological finiteness.
