# Checked local principal-part and overlap milestones (2026-10-18)

Base: ChangweiZhou/VasiuFormalization, branch claude/vigilant-feynman-rglq6l,
commit 60e6ff9e644d32529238742c2de31882fdb11022.

This publication adds six checked source files and promotes four checked import-only compatibility variants to their original source paths. Non-import bodies of the four variants are byte-for-byte line-identical to the originals. The patches and compatibility manifest record the exact bounded import changes.

The combined closure comprises 178 successfully checked modules: 168 exact published sources, four import-only variants, and six additions. All 178 source SHA256 values were rechecked against the successful receipts before publication. Lean 4.28.0 and pinned Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365 were used with unchanged focused-check limits. The included accepted receipts and logs record those checks; no full-repository build or CI pass is claimed. Manifest paths are relative to this audit directory, except source paths, which identify the repository sources. Original local-workspace paths in historical metadata are provenance only.

## Proved boundary

Fraction-field Taylor extension; affine/global principal-part coefficient comparison with the literal identity-stalk fraction residue; construction of the global Kaehler frame and its unit Taylor factor; canonical positive-divisor normalization; and the actual off-identity overlap equation. No separate translation-invariance certificate is exported for that global frame.

## Open gaps

Global residue vanishing, a proper smooth-curve trace on the original carrier, compatibility of that trace with the actual local residue and original connecting map, and the residue-zero lifting/Mittag-Leffler converse remain OPEN. The finite-map-to-P1 alternative also lacks the necessary carrier integrality/finite separating map and differential-trace compatibility. The direct trace route and its precise unformalized argument are documented in DIRECT_RESIDUE_REDUCTION.md. Restricted Aristotle P1 Laurent/Cech results do not close these general geometric steps.

Historical reviews retain their original point-in-time wording; the formerly next overlap milestone is now checked in IdentityDivisorGlobalOverlap.lean. No unfinished proof candidates, compiled artifacts, archives, secrets, or backups are published here.
