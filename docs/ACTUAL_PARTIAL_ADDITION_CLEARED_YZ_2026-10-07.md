# Actual partial addition and cleared Y/Z agreement

Four accepted constructions now connect the original secant/tangent addition maps to actual maps on cleared Y charts with agreement on the corresponding overlaps: an actual partial addition morphism on the defined secant/tangent union, denominator-cleared homogeneous cubic identities, actual Y-chart morphisms, and agreement of each Y-chart sum with its corresponding original sum on their simultaneous localizations.

Every construction works over an arbitrary commutative coefficient ring `A` and Weierstrass curve `W`. The focused verification covers four modules and 74 named axiom queries, with every closure exactly `propext`, `Classical.choice`, and `Quot.sound`. The accepted source and genuine artifacts have completed independent private Library readback and restoration. This is a publication of existing checked results; no new compiler run or whole-repository build is claimed.

## Mathematical outcomes

1. **Partial addition on the defined union.** `VasiuICM.WeierstrassCubic.secantTangentSum` is an actual morphism from the union of the images of the original secant and tangent-neighborhood opens in the relative cubic square to the original cubic. `secantToUnion_sum` and `tangentNeighborhoodToUnion_sum` prove its literal restrictions; `secantTangentSum_over`, `secantTangentSum_unique`, and `secantTangentUnionInclusion_range` establish the base identity, uniqueness, and exact stated domain. Gluing uses the previously checked categorical tangent/secant intersection together with the existing sum-agreement theorem. This union has not been shown to cover the full relative square.

2. **Denominator-cleared homogeneous identities.** `VasiuICM.WeierstrassCubic.clearedSecantCoordinates_equation` and `VasiuICM.WeierstrassCubic.clearedTangentCoordinates_equation` prove that the actual cleared triples satisfy the homogeneous Weierstrass equation without cancelling denominators. The triples can vanish, so these identities alone do not define projective points or morphisms everywhere.

3. **Actual cleared Y-chart morphisms.** `VasiuICM.WeierstrassCubic.clearedSecantYSum` and `VasiuICM.WeierstrassCubic.clearedTangentYSum` are actual maps to the original cubic on the principal opens where the respective cleared Y coordinate is invertible. The endpoints `clearedSecantYOpenInclusion_isOpenImmersion`, `clearedTangentYOpenInclusion_isOpenImmersion`, `clearedSecantYSum_over`, and `clearedTangentYSum_over` identify their open embeddings into the relative square and base compatibility. The construction descends the actual ratios X/Y and Z/Y through the original Y-chart quotient.

4. **Corresponding Y/Z sum agreement.** `VasiuICM.WeierstrassCubic.clearedSecantYZOverlap_sum` and `VasiuICM.WeierstrassCubic.clearedTangentYZOverlap_sum` establish the two actual comparison equations on the simultaneous Y/denominator localizations:

   - `clearedSecantYZOverlapToY W ≫ clearedSecantYSum W = clearedSecantYZOverlapToSecant W ≫ secantSum W`
   - `clearedTangentYZOverlapToY W ≫ clearedTangentYSum W = clearedTangentYZOverlapToTangent W ≫ tangentNeighborhoodSum W`

No field, domain, reducedness, characteristic, discriminant, smoothness, denominator cancellation, or caller-supplied conclusion is added. The product-localization comparison schemes in the fourth result are not yet identified as categorical intersections of the actual cleared Y/Z opens.

## Evidence and interpretation

The [focused verification index](../verification/accepted-catchup-20261007/index.json) gives all 74 fully qualified endpoint names, all 74 axiom closures, exact source/input/artifact tuples, successful terminal records, qualification pins, actual import cones, checked supersets, and private restoration identities. The four exact accepted logs are linked below. Counts are 21 + 5 + 34 + 14 = 74; imported or historical tuples are not new proof checks.

The pinned runtime was Lean 4.28.0 with Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Each accepted receipt records matching complete external pre/post qualification brackets over 9,980 modules and 107,940 file streams. Those brackets and source/input hashes are historical evidence of the focused checks; preparing this publication does not rerun the compiler or rehash the full runtime.

The full resource history, failed elaborations, intentionally failing normalization diagnostic, metadata-finalizer stops, and checkpoint-helper history remain in the verified private continuation chain. They are excluded from acceptance. The four individual reports are byte-exact historical snapshots; earlier pending preservation/publication text in them is superseded by this aggregate and the completed readback records below. The preceding Intersection verification-index checkpoint is now published at `e95499eceb62381f6061c3749acda18d9314313c` on `claude/vigilant-feynman-rglq6l`. Historical denial records are unchanged; they are not a current publication blocker.

## Remaining construction

The categorical cleared Y/Z intersections remain unaccepted. Cross-pair compatibility, gluing on a larger union, complementary and input-infinity coverage, total multiplication, and global group laws remain open. `WeierstrassCubicClearedYZIntersection` and its new split producer/audit are excluded from this checkpoint.

Arbitrary prime-to-p torsion, full bases and compatible arbitrary-level cofinality, the actual all-level producer, and the end-to-end pre-abelian integral model remain unfinished. The historical marked 3-power tower does not establish arbitrary prime-to-p cofinality.

The preceding [frontier](archive/CURRENT_FRONTIER_before_accepted_catchup_20261007.md) and [task state](archive/TASK_STATE_before_accepted_catchup_20261007.md) are retained under new historical archive paths by their exact existing Git blob references.

## Exact accepted tuples and private restoration

### RequestProject.Vasiu.WeierstrassCubicPartialAddition

[Accepted source](../RequestProject/Vasiu/WeierstrassCubicPartialAddition.lean) · [exact log](../verification/accepted-catchup-20261007/partial_addition.log) · [historical report](../docs/archive/accepted-catchup-20261007/PARTIAL_ADDITION_CHECKED_REPORT_20261007.md)

Main endpoint names (all 21 queried names and their closures are in the verification index):

- `VasiuICM.WeierstrassCubic.secantTangentSum`
- `VasiuICM.WeierstrassCubic.secantToUnion_sum`
- `VasiuICM.WeierstrassCubic.tangentNeighborhoodToUnion_sum`
- `VasiuICM.WeierstrassCubic.secantTangentSum_over`
- `VasiuICM.WeierstrassCubic.secantTangentSum_unique`
- `VasiuICM.WeierstrassCubic.secantTangentUnionInclusion_range`

- Source SHA256: `a3c10bdbaa9a218a27ac39a7b27700eb4cd592c7a1836b9dd06330e9c349b936` (12754 bytes).
- Accepted receipt SHA256: `6cb41c85fbf45f2ea1d6d999226d25914a4c4e950fd457e2ec3a90c2746ded4e` (428270 bytes).
- Axiom log SHA256: `7e0f744f53650277addd2cba69415bbeaa134b6e2b7a9a21a545f589b0def3a3` (2414 bytes).
- Historical report SHA256: `d3626fb150b453ef1ce3d8e8e282941ae80f884a51f6490911e41c39c7b4f0a3` (5112 bytes).
- Genuine `.ilean`: 46865 bytes, SHA256 `887bafeec53bffabacf30dc9434dd34a8e7b52529bc2b5c9db2b62d7a5ed4922`.
- Genuine `.olean`: 299928 bytes, SHA256 `5c05ee780d0b5c91eacd6735c178d14f796da8ed1bfa8eba84c130c34fcbd362`.
- Exact command input-pins SHA256: `3e6930d519f91d8b9890d0eb139a6db3ebb6da142c5b3ae01e6a88c00931bc3a`.
- Accepted source binding SHA256: `38bc11660d2f5446b322eb5bbde369b6acb05bbf2d5cf7023c63a6b6ebce9869`.

Completed private restoration: `libfile_0a219f45fe1c81919283f1f1b33c0983` version 0; 696107 archive bytes; archive SHA256 `00d9363c19eaff86a19394696738ec1d0347ddaa29d66d1133652fa7e42cdc86`; manifest SHA256 `de268dc800ee6c095769becc8f6538b05b72fb4522421d998698d4670cb9ca7c`; independent readback receipt SHA256 `13bae619f06f0ce44b90f6770a1b96fa8ae3b4b928e2f742afc61f9d6a516382`. Verified at `2026-10-07T07:23:42.597281+00:00`.

This restoration checked 120 archive members / 119 payload files, 1205 inherited files, 29 historical extras, 17 prior layers and 18 accepted tuples.

### RequestProject.Vasiu.WeierstrassCubicClearedAddition

[Accepted source](../RequestProject/Vasiu/WeierstrassCubicClearedAddition.lean) · [exact log](../verification/accepted-catchup-20261007/cleared_addition.log) · [historical report](../docs/archive/accepted-catchup-20261007/CLEARED_ADDITION_CHECKED_REPORT_20261007.md)

Main endpoint names (all 5 queried names and their closures are in the verification index):

- `VasiuICM.WeierstrassCubic.clearedSecantCoordinates_equation`
- `VasiuICM.WeierstrassCubic.clearedTangentCoordinates_equation`

- Source SHA256: `b3a9a99314224b1ab96f73d57b5d1a00e8f0836861074d5ea31d10e27b8576a3` (7865 bytes).
- Accepted receipt SHA256: `9bf8b15ec3fe7b3d055f6546283b498283c7356674c4788bdbd300fdc827b07d` (356308 bytes).
- Axiom log SHA256: `893bd712c395cffb7a93326395a91d7ec017b80f92c64a1d4adb707f88e0f0f2` (876 bytes).
- Historical report SHA256: `41fd78cce8599dd1d52c27142ae44084d7208f711116b79dd77c95036f5dc0c9` (4574 bytes).
- Genuine `.ilean`: 34168 bytes, SHA256 `3c524bde161b5f255ff0e00c7691d706cf66fe53b6f9f523e22f4ad525f531a2`.
- Genuine `.olean`: 1851144 bytes, SHA256 `d9cc5c8fce0841a5fbc0b8bec8220665d116811a24902e85f384cfa36abf49fb`.
- Exact command input-pins SHA256: `b221a9ae8cc5c9b90794dc839a854ceacb37352879365d9ca013ff6a33de7512`.
- Accepted source binding SHA256: `f960344b24badf745dc48a7ceb7c093cd587c470e133a078353f2098d22b96b7`.

Completed private restoration: `libfile_3a1c6568b4fc81919448e725d4bdb596` version 0; 990807 archive bytes; archive SHA256 `b71dd981309c85fad5107d3e3003c14df57ff176c3fb12df1976c8c849edc2f6`; manifest SHA256 `598f1ba1015adda8aecf6981db1f5d643947945eb4de93e48f0f75c1434517f4`; independent readback receipt SHA256 `ec7e5f6e64e7182d46e7943e57c813a339b2be78e8d20d655038525f816e1cba`. Verified at `2026-10-07T08:02:20.988467+00:00`.

This restoration checked 63 archive members / 62 payload files, 1324 inherited files, 29 historical extras, 18 prior layers and 19 accepted tuples.

### RequestProject.Vasiu.WeierstrassCubicClearedYCharts

[Accepted source](../RequestProject/Vasiu/WeierstrassCubicClearedYCharts.lean) · [exact log](../verification/accepted-catchup-20261007/cleared_y_charts.log) · [historical report](../docs/archive/accepted-catchup-20261007/CLEARED_Y_CHARTS_CHECKED_REPORT_20261007.md)

Main endpoint names (all 34 queried names and their closures are in the verification index):

- `VasiuICM.WeierstrassCubic.clearedSecantYSum`
- `VasiuICM.WeierstrassCubic.clearedTangentYSum`
- `VasiuICM.WeierstrassCubic.clearedSecantYOpenInclusion_isOpenImmersion`
- `VasiuICM.WeierstrassCubic.clearedTangentYOpenInclusion_isOpenImmersion`
- `VasiuICM.WeierstrassCubic.clearedSecantYSum_over`
- `VasiuICM.WeierstrassCubic.clearedTangentYSum_over`

- Source SHA256: `db02f7f27ed6a7ec0416b72a37ab2c15b9afbcfdac4ced6187e28652202d9d61` (17363 bytes).
- Accepted receipt SHA256: `6ff89619bf8dfac3c5f3e73092d9b6e8dfc48340baa7ac2cede015eab6969c49` (435011 bytes).
- Axiom log SHA256: `424a9a2735c2e9a54c93042fe9c0e4b7121508cb1fddc7b0c4b85d1ca3978aaf` (3841 bytes).
- Historical report SHA256: `575cda335d3b0bc194c71396c265f9a891a1694f630db31bf0521d2ce29b530a` (7911 bytes).
- Genuine `.ilean`: 72679 bytes, SHA256 `8f42dd20d2c72e424a502f34a36984c6b1e8fe2b96b222075eb132ea80fbc328`.
- Genuine `.olean`: 633208 bytes, SHA256 `ac6a50b1b0c623ef87ded06feae3c0e9deae078a755751f1cfd144619070a431`.
- Exact command input-pins SHA256: `fb87ecf473aad3097ade0af3cdb90d47afe76e418e72cf5a8ba6a2a81c521070`.
- Accepted source binding SHA256: `a7b7558a9e9f92040f0b5a3519d94248db4b965601edfc029eace4d3a3d0f64a`.

Completed private restoration: `libfile_da895fe691d08191a7e299edbce9731f` version 0; 1207814 archive bytes; archive SHA256 `4be3d82c310918910a2c028f65409140058295a6fc46fcfcdc9fc097b6c76d3b`; manifest SHA256 `ca35cefd90c4068d853c63e179cb7ad14c6b84f3d7b9be2796f2aea6bf9167e9`; independent readback receipt SHA256 `0c7579c4af658017073c71363de1006ea1a8d55afd039bfc8cb350a98e544231`. Verified at `2026-10-07T10:17:22.024225+00:00`.

This restoration checked 203 archive members / 202 payload files, 1386 inherited files, 29 historical extras, 19 prior layers and 20 accepted tuples.

### RequestProject.Vasiu.WeierstrassCubicClearedYZAgreement

[Accepted source](../RequestProject/Vasiu/WeierstrassCubicClearedYZAgreement.lean) · [exact log](../verification/accepted-catchup-20261007/cleared_y_z_agreement.log) · [historical report](../docs/archive/accepted-catchup-20261007/CLEARED_YZ_AGREEMENT_CHECKED_REPORT_20261007.md)

Main endpoint names (all 14 queried names and their closures are in the verification index):

- `VasiuICM.WeierstrassCubic.clearedSecantYZOverlap_sum`
- `VasiuICM.WeierstrassCubic.clearedTangentYZOverlap_sum`

- Source SHA256: `0d8d503c72ed0b66a4988c669fc881eefc6b16460f927fc0e44f59745fd69f1c` (38476 bytes).
- Accepted receipt SHA256: `9f2d148b23dbc393e267b6e1861cc20c151195fff852c6c5373f07357571af58` (561470 bytes).
- Axiom log SHA256: `f15b870266a2f975e1f0be66e77c796223a6ff6b0f7a7c9282db48391d318586` (2383 bytes).
- Historical report SHA256: `0d7df68d32c8a8302511a7b18d697894927d23f6167ae03c3cbd65718d7dd623` (4573 bytes).
- Genuine `.ilean`: 206814 bytes, SHA256 `c181922563e0b7847b3434282aaeb01ea21a64e81e9a078e89b57a666df9908f`.
- Genuine `.olean`: 1280104 bytes, SHA256 `23acb83632ce83ca21b2b509139e6ca992f97aa1cd6b04d460f00d42d5f1fadb`.
- Exact command input-pins SHA256: `f12f1d017aa3e6f2c82e2f43fa2fc92e29de341140ad374ed8b0c5b2f98c664d`.
- Accepted source binding SHA256: `eb2dc92176f6e8730b8070df2efcb7b477b71cd1dc16c7fb86aa9bb3e773de72`.

Completed private restoration: `libfile_ed5c90a2cf14819192e77a0380565d89` version 1; 2281808 archive bytes; archive SHA256 `ecc9ccf0dbd67b297f258d3c69e61811dc989daa77874ca50eace4fd02aecf84`; manifest SHA256 `8dba3744f60824b8a803a02a99d875e090efb67f9b70c6b1dcb043fe188275da`; independent readback receipt SHA256 `323cc2cbc78936c5071f1103a0d6f3bd7fcf89142d2692e9a639bcc91a6efc01`. Verified at `2026-10-07T13:41:33.977729+00:00`.

This restoration checked 327 archive members / 326 payload files, 1588 inherited files, 29 historical extras, 20 prior layers and 21 accepted tuples.

## Shared external qualification pins

All four receipts contain two successful brackets with the following identical qualification pins. These identify the exact qualified input evidence, rather than a new runtime scan during publication.

- `file_table_sha256`: `553bd36acefc7c438867c7f32bf0bdd495227bd1ac6ae416fd7875da324f3fd7`
- `graph_sha256`: `f0e48ac038ab1c8bc6ead8f31a1c40408b74061ed5ec426625e84a3a105e48ea`
- `input_tuple_sha256`: `f3cd7e9e54b6f3d2e00b8d37d0dfa9d34b744f6ac4c8560ddcaf6b3a03545fc8`
- `input_verifier_sha256`: `ca45d38a72a4a251b491ed359d6b66ab62781c70434246f0f980c9f9c1e85869`
- `manifest_view_sha256`: `b5b5dcd0ab139eb2d4916f5825fadb3aa3920c7208a80c176f9c43b0fac434fa`
- `observed_identity_sha256`: `75cda3c4eb84715a2685860588d5974815ef832741618ffedbfb7129569f58a6`
- `runtime_binary_identities_sha256`: `7865405a1ba1b54ae73f813bed2c6b6ab14009980dab537af3829151fcc5b3e3`
- `selected_index_sha256`: `c8af726d7356bedac7d8b744cd394f079f1ee61a7da91fe4d9e1762bb42d61bf`

The full two brackets for each module, source control pins, actual dependency cone and conservative checked superset are recorded in the verification index.
