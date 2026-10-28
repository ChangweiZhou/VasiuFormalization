# M298 — Actual localized syzygy rows and restriction squares

Predecessor: M297, 52bf32a42b3d5e62d4758da1ec2ea71cedb2afb4.

The SAME original homogeneous polynomial matrix commutes with actual Laurent coordinate restriction, including the literal R-linear fixed-weight maps. Its actual kernels therefore have canonical restriction maps with the exact subtype square. For two consecutive exact homogeneous polynomial matrices, the preceding localized fixed-weight matrix is a genuine surjection onto the next kernel; its kernel inclusion, middle free term, and target kernel form an exact row, compatible with those actual restrictions.

Checked immutable modules: PartialLaurentShiftedMatrixRestrictionV2 (6.24s), PartialLaurentShiftedKernelRestrictionV1 (3.17s), PartialLaurentShiftedKernelSurjectionV2 (5.14s). Standard axioms only; unchanged compiler caps and sole-compiler discipline.

This constructs degreewise data, not yet the native short-exact cochain assembly. Consecutive original homogeneous matrices and their exactness are explicit inputs here; producing/iterating them for the original ideal remains the next join. No kernel freeness/projectivity or finite free resolution is assumed. Coherent/proper finiteness, geometric connectedness and unrestricted-source relative H0/Weierstrass remain open. No global audit/build.
