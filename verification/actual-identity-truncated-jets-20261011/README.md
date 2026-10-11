# Actual truncated identity-jet coordinates

For an original AbelianSchemeCore over Spec R of smooth relative dimension one, each base point has a single constructed affine identity chart and regular parameter t on which every literal quotient by the nth power of the original identity ideal has unique n coefficients in the actual base-chart section ring B. The constructed B-linear equivalence with Fin n → B has inverse a ↦ [sum_i algebraMap(a_i) * t^i]. The same parameter retains its original differential frame. The result includes n = 0 and arbitrary commutative R.

The generic construction first splits the actual augmentation constant from a
jet. Multiplication by the regular parameter identifies the remaining part
with the preceding quotient. This produces C/I^(n+1) ≃ B × C/I^n without
assuming projectivity, freeness, or a chosen module splitting. Recursion gives
the full coefficient equivalence, and the inverse formula proves that its
coordinate vectors correspond to the literal powers 1, t, ..., t^(n-1).

The original-scheme endpoint uses the already constructed identity chart,
augmentation and parameter frame. Its quotients are those of the actual
scheme ideal powers on that chart, with the original structure-map scalar
action on sections.

Three exact sources passed local checks with nine standard-only axiom reports.
Source hashes, matching receipts and log hashes are in source-manifest.json.
The one-thread, 6500 MB, 180-second per-file bounds and default Lean heartbeat
limits stayed unchanged. Prior accepted source bodies were reused.

These are coordinates on local infinitesimal identity neighborhoods. Global pole sections of O(n[e]), their base-change theorem, relative Riemann-Roch, and arbitrary-family local Weierstrass presentation existence remain open. The next geometric stage must attach the actual divisor sheaves and prove their global-section assertions from the original proper smooth family. M1 and Target M remain incomplete; full EP belongs to the inverse limit, while finite quotients retain smooth finite-type geometry. Canonical-model comparison, full Hecke action, CM reciprocity, and healthy-regular extension remain separate.
