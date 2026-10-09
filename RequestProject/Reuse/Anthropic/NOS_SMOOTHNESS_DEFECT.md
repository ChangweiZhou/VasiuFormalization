# Smoothness defect zero at a DVR-valued point

Prepared 2026-10-09. All three foundations are checked: étale local
normality in actual 70410 (11.262 seconds), smooth local normality and
the actual defect definition in actual 32788 (4.042 and 2.560 seconds).
The cotangent-rank criterion passed in actual 93407 (42.939 seconds),
and the exact zero-defect/smooth-closed-point equivalence passed in actual
13586 (8.355 seconds), tag nos-defect-zero-consumer-final-20261009T0941.
All five source modules in this slice are checked. This preparation is separate from the accepted denominator and
finite-model-family producers.

The target is the exact donor theorem
`NeronModelInfra.smoothnessDefect_eq_zero_iff_apply_closedPoint_mem_smoothLocus`:
for DVRs R and R', a scheme X locally of finite type over Spec R, and an
actual map a : Spec R' → X whose generic point is in the smooth locus, the
torsion length of the pulled-back relative Kähler module is zero if and only
if the closed-point image is smooth. It does not assume special-point
smoothness or any Néron model.

## Finite source closure

1. `AnthropicEtaleLocalNormal.lean`: localization of an étale algebra at a
   prime is a normal domain when the base is a normal domain. No further
   donor dependency. The proof uses Mathlib's smooth base-change theorem
   for integral closure and its description of finite-type étale field
   algebras as finite products of fields.
2. `AnthropicSmoothLocalNormal.lean`: localization of a smooth algebra at a
   prime is a normal domain over a UFD domain. It constructs an étale chart
   over a polynomial algebra and invokes (1).
3. `AnthropicCotangentRankSmoothness.lean`: for a finite-type algebra over a
   DVR and primes q ≤ p, smoothness at q and equality of the two cotangent
   ranks imply smoothness at p. The proof constructs a Jacobian presentation,
   uses local normality from (2), proves the remaining relation kernel is
   zero, and produces formal smoothness at p. It retains the donor's exact
   hypotheses and does not assume the desired rank criterion.
4. `AnthropicSmoothnessDefect.lean`: only the actual stalk algebra maps and
   the length-of-torsion definition. Unused identity examples and audit
   commands are omitted. This introduces no substitute group/model carrier.
5. `AnthropicSmoothnessDefectZero.lean`: the actual scheme criterion,
   reducing the pulled-back torsion-free module to a free module over the
   test DVR, comparing generic/residue cotangent ranks, and applying (3).

The pinned sources, blobs and selected imports are in
`NOS_SMOOTHNESS_DEFECT_SOURCES.json`; all original snapshots are retained in
`reuse/anthropic-6e837e7/`. Source: anthropics/fermats-last-theorem, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, copyright 2026 Anthropic, PBC,
Apache-2.0. Existing LICENSE and NOTICE apply.

The only packaging changes are narrowed imports, ordinary namespaces,
removal of global attribute suppression, omission of the unavailable
`backward.isDefEq.respectTransparency` elaborator option, and removal of
unused gates/audits. The first current-Mathlib repair replaces an overbroad
idempotence simp with `IsIdempotentElem.map`, and uses the existing
`Ideal.disjoint_powers_iff_notMem f hp.isRadical` API. The cotangent
rank source uses the existing `comap_map_of_isPrime_disjoint` name in place
of the later Mathlib `under_map_of_isPrime_disjoint` name. No additional mathematical
hypothesis is introduced.

## Bounded validation plan

`nos-smoothness-defect-plan.json` at the work root saves two direct-handoff
stages. First check the two normality producers and independent defect
definition. Then, on a later allocated turn, check the cotangent-rank
criterion and the final scheme criterion. Each stage uses the existing
locked runner and -j1/-M6500/180-second per-module bounds. Stop on its first
failure, hand the compiler back before diagnosis, and repair only the
affected source. Do not build donor snapshot modules.

## Still missing after this criterion

The actual defect-reducing modification source was inspected but not ported.
Besides this criterion it uses these unported actual producers:
- `smoothnessDefect_affineDilatation_add_one_le_of_isSmoothAt_of_mem_freeLocus`;
- `exists_hom_isIso_morphismRestrict_compl_iso_affineDilatation_of_antitone_isClosed`;
- `exists_antitone_isClosed_forall_indexOne_chart_of_smooth_pullback_snd`;
- `AlgebraicGeometry.Scheme.Hom.smoothLocus_le_preimage_of_isPullback`.

The uniform smoothness-defect bound is also still needed for the finite
iteration. Its separate source preparation is recorded in
`NOS_UNIFORM_DEFECT_BOUND.md`. Thus even a checked defect-zero criterion is not a completed
smoothening or Néron-existence theorem. No closure for the modification branch
has been fetched; the next preparation should start from one of those exact
producers only.

