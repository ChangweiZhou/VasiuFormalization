# M1174 — original full local rings are Noetherian

Checked locally, 2026-10-31 (UTC). Publication remains separately blocked. Logical predecessor M1173; actual remote head M1155, 94a33e0f296b7bee9c0168548ca04c52e18725f9. M1156 exists unattached; do not overwrite/replay blindly.

## Exact conclusion
For a commutative Noetherian ground ring R with 3 invertible and every prime P of the literal original prescribed Drinfeld limit ring, H = Localization.AtPrime P is Noetherian. Its literal scheme stalk is identified through Spec.stalkIso, not replaced.

The SAME maximal-ideal completion Hhat is Noetherian by FG(m_H) and its residue field. It is flat over A, the actual contracted coefficient localization, using Noetherian A, actual H/A flatness, and the actual equality m_A H = m_H. The genuine completion change-base equivalence identifies these two adic completions.

The pre-existing actual finite-stage restriction theorem turns A-flatness into H-flatness. Only those finite stages, not H itself, carry essentially-finite-type/formally-unramified hypotheses. Residue evaluation shows m_H Hhat is proper, giving faithful flatness without assuming H Noetherian or Hhat local. Ideal-extension/contraction then gives an order embedding and descends Noetherianity. No hidden finite-type assumption on H.

## Verification and provenance
All 435 necessary recovered M1173 importers passed on official Lean 4.28.0 and pinned Mathlib 8f9d9cff, unchanged 180s/6500MB/200000-heartbeat/20000-synthesis caps, serial. The missing Integral module was reconstructed and freshly checked, not claimed byte-identical. The 12 included accepted-context sources are historically hash-matched and freshly rechecked.

The approved NYLL ten-file closure is pinned to 8c1b16d10afaca09e0dc72753c6575e230d31a55. LICENSE, NOTICE, and upstream hashes are retained. Adaptations preserve statements, fix pinned API names/explicit arguments, and replace unavailable newer completion implementation with two own pinned-only FG kernel/self-completeness proofs. No donor scripts/toolchain upgrade/new axioms. Every new module has successful exact probe and importer receipts; terminal axiom prints show only propext, Classical.choice, Quot.sound. Failed candidates are excluded.

## Still open
Regularity and healthy/source theorem interfaces remain open. Stalk Noetherianity alone does NOT establish locally Noetherian neighborhoods or full-model LFP smoothness. Original M1/Target M predicates were not changed. This packet does not reconstruct every lost M1157–M1173 historical packet and is not an authorization to publish.

## Exact regularity transfer
The actual H/A maximal-ideal heights and ring Krull dimensions agree. The full maximal-ideal generator number is at most that of A. Consequently the genuine coefficient numerical regularity criterion transfers to H. The coefficient criterion is an explicit premise and is NOT yet produced for the arithmetic base. See SOURCE_INTERFACE_REGULARITY.md for exact Va3 source evidence and the separate full-neighborhood/healthy predicate gap. All four transfer endpoints passed probe and importer with standard axioms.
