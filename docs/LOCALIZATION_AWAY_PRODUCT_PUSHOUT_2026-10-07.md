# Standalone product-localization pushout checked — 2026-10-07

## Result and mathematical scope

The new module [LocalizationAwayProductPushout.lean](../RequestProject/Vasiu/LocalizationAwayProductPushout.lean) proves one public theorem:

`VasiuICM.WeierstrassCubic.clearedYZIntersectionAwayProduct_isPushout`.

For every commutative ring `R` and elements `x,y : R`, the canonical maps from `R` into `Localization.Away x` and `Localization.Away y`, followed by the canonical maps into `Localization.Away (x * y)`, form a categorical pushout in `CommRingCat`. The proof constructs the universal map by the localization universal property and proves both restrictions and uniqueness.

This removes the generic ring-level pushout construction obligation. It is a reusable foundation for a later geometric consumer. It does not establish the categorical intersections of the actual cleared Y/Z opens. None of those six intended endpoints is accepted by this checkpoint.

The actual geometry frontier remains the cleared Y/Z Agreement tranche at parent commit `f96d0df0a0734c813be5c9d69bf13afe134f757a`: actual partial addition on the defined secant/tangent union, cleared homogeneous identities, actual cleared Y-chart morphisms, and corresponding Y/Z sum comparisons. Its existing 21-tuple catalog is unchanged. The generic foundation is recorded separately as one new standalone tuple.

## Focused verification

The single `#print axioms` query returned exactly `propext`, `Classical.choice`, and `Quot.sound`. See the [byte-exact axiom log](../verification/localization-away-product-pushout-20261007/localization_away_product_pushout.log) and [verification index](../verification/localization-away-product-pushout-20261007/index.json) for all source, receipt, control, dependency and genuine output pins.

The module imports three external modules and zero project modules. The pre- and post-run dependency brackets each passed for exactly 3,258 recursive external modules, 27,852 files and 2,857,057,134 bytes; their observed identity and input tuple hashes match. Source and command-input identities are equal before and after the check. The run exited 0 with no errors, the leader was reaped, and its owned process group was strictly empty at `2026-10-07T18:27:28.629079+00:00`. Total supervised time including both brackets was 26.17877798099653 seconds; Lean child peak RSS was 2,388,447,232 bytes.

This was a focused check with Lean 4.28.0 and the pinned mathlib revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Publication preparation did not rerun Lean or qualification. No whole-repository build or global semantic audit is claimed.

- Source: 5,002 bytes; SHA256 `fe9f988b3ab76d49ffb289f9ea01f813ba72c2d29ba5e80116ed55537bc1604c`.
- Complete terminal receipt: 92,399 bytes; SHA256 `f28839a3bc8f5dd8d57e244a5f9680fcdd16dcff373429fae31df5578a998b7b`.
- Genuine `.olean`: 205,696 bytes; SHA256 `77288da5f1eface142bcbb307137d5c8756f4766776fd99103640396796baa26`.
- Genuine `.ilean`: 17,687 bytes; SHA256 `112495666d247579b968207e16c1100fb7995a182ce94d0331fbe33f8c100756`.

The compiled outputs are identified in this record and preserved privately; their bytes are excluded from the Git payload.

## Independent private preservation

The actual standalone-result archive completed independent Library download and fresh readback verification at `2026-10-07T18:42:00.886454+00:00`. It verified all 80 members and 6,476,955 payload bytes, the complete terminal receipt, exact named source/input/artifact tuple, all 36 control pins, and the single standard-three axiom closure.

- Library file: `libfile_f3b533aebb408191b4b49655619a0990`, version 0; backing file `file_00000000374081f5ba5da14afc299b1d`.
- Archive: 2,009,989 bytes; SHA256 `82ac205924976d9a837f0e4d38bd3172fe92eb7951fd01668021d4faecdc58d4`.
- Manifest SHA256: `1bdcee61d91a53bcb1dc4ca6f885c1c141e7acf69adf7aa82191690d93f4d079`.
- Readback receipt: 9,126 bytes; SHA256 `06022a8add3c338c46d802889dd2e980a21dddf7790efd7bc9956362339eb9f8`.
- Actual result-binding SHA256: `b008b967f973e8cbb6728d5a36aa0c11cb2c2f76169e6d028de6fc19bce00886`.

These are preservation counts, not counts of new proof checks. The existing Agreement checkpoint and failed-intersection preservation chain remain linked in the index. Private preservation does not promote the generic helper into an actual geometric intersection theorem.

## Remaining source-faithful work

The actual six cleared Y/Z categorical intersection endpoints remain unaccepted. Cross-pair compatibility, larger-union gluing, complementary and input-infinity coverage, total addition/multiplication and global group laws remain open. The cleared triples may vanish outside the stated principal opens, and the defined secant/tangent union is not known to cover the full relative square.

Arbitrary prime-to-p torsion and full bases, compatible arbitrary-level cofinality, the actual all-level producer and the full pre-abelian integral model are still unfinished. The historical marked 3-power tower does not prove arbitrary prime-to-p cofinality.

The canonical failed intersection source remains `d6e172d9c659916da939a9136f64662ce687d444a31d1fffaf6d4ce9c396da1b`, unchanged and unaccepted. Combined and typed intersection attempts and the phase diagnostic remain separately preserved failed or stopped evidence. Their cause is unknown; partitioning tests a hypothesis and does not establish that the diagnosis is solved. Unrun tangent-only proposals, consumers, compatibility and the six-endpoint audit are excluded.

Earlier report and state text is retained as historical evidence. The preceding [frontier](archive/CURRENT_FRONTIER_before_generic_pushout_20261007.md) and [task state](archive/TASK_STATE_before_generic_pushout_20261007.md) are archived byte-exact; the preceding [Agreement report](ACTUAL_PARTIAL_ADDITION_CLEARED_YZ_2026-10-07.md) continues to describe the accepted geometry frontier.
