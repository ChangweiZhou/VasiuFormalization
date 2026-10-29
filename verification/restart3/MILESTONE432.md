# M432 — Bounded recheck of the actual rational deck involution

The existing StandardModularDeckInvolution source is rechecked with only its two legacy limits lowered: synthInstance.maxHeartbeats 800000 to 20000, and maxHeartbeats 2000000 to 200000. All original mathematical statements, proof bodies and imports are unchanged. The exact replacement probe passes in 24.41s and its importer check in 23.66s. The exact dependent StandardModularDeckMarkedSwap source passes in 7.83s.

A focused axiom readback (9.07s) verifies sigmaEquiv, orderOf_sigmaEquiv and sigmaRingHom_sigmaRingHom use only propext, Classical.choice and Quot.sound. Original bytes/hash and source-only correction provenance are preserved; the original provenance's pending status is historical, superseded by these explicit successful receipts. This is a resource-policy correction and exact named-cone recheck, not a new global build or a mathematical failure of the original proof.

The action's native projective marked-family comparison is still being checked. The rational deck swaps the marked pair (S); it is not silently identified with the differently marked adelic D action. Canonical Shimura/action and P0/source/tower/healthy-regular gaps remain open. Locally checked/frozen only; publication pending approval. Failed probes and binaries excluded.
