# M537 — Native affine Spec fullness provider

Added only Mathlib.AlgebraicGeometry.AffineScheme to StandardModularFineLevelThreeUniversalProperty, supplying the native Scheme.Spec.Full instance used by its existing proof. All proof bodies, hypotheses and options are unchanged; original bytes and provenance are retained.

Exact candidate passed in 6.27 seconds, actual importer in 7.70 seconds, and five standard-axiom endpoint readbacks in 7.82 seconds under the fixed 180-second/200000-heartbeat/20000-synthesis-heartbeat/6500MB limits. This repairs the affine scheme/parameter universal-property dependency; it is not the still-pending adelic quotient injectivity or analytic surjectivity theorem.

Checked locally only. Publication remains blocked pending fresh approval; no remote retry or compiled artifacts.
