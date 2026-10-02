# Iteration 5 recovery checkpoint — 2026-10-01

## Current fresh verification

As of 2026-10-02T06:17:06Z, the restored environment has checked **129/129 required project
prerequisites**, **2/2 helper modules**, and **3/3 actual integration modules** with zero failures.

The named integration endpoints `Va3GaloisComponentDescentCore`,
`CorrectedPreabelianTransferSourceData`, and `Va3ComponentNormalization` all passed
`lake env lean` on their actual sources. The final normalization check is non-emitting;
the other 133 successful checks emitted the `.olean` artifacts required by downstream imports.
All 134 source/receipt pairs and 133 compiled-output hashes were verified before backup.

Both `FlatFpqcDescent` and `HealthyCoverGenericActionExtension` passed freshly. This completes
the scoped integration compilation that was pending before the runtime loss. It does not
close a mathematical roadmap gate. **0/17 remains unchanged**; S2, K-CERT, M1 and Target M
remain open.

The pinned Lean 4.28.0/Mathlib revisions, proof sources and hypotheses were unchanged.
Necessary imports used a hash-verified byte-identical exported Mathlib artifact cache.
Completed checks were reused across interruptions; no global build, semantic audit/report,
or broad regression suite ran. The historical twelve-declaration helper axiom checks remain
historical evidence; no fresh broad or axiom audit is claimed by this compilation result.

Private backups retain the sources, successful compiler receipts, logs and import artifacts.
No controlled cache speedup or final-blocker claim is made.

## Historical recovery record

The runtime stopped responding at about 21:15 UTC and returned with the working directories
and temporary build outputs absent. The pending source changes were recovered before any
new build was attempted. This is a durability checkpoint, not a completed mathematical round.

## Exact source recovery

The following files match their recorded pre-loss SHA-256 hashes:

- `RequestProject/Foundations/FlatFpqcDescent.lean`:
  `b2b0dc49887ff4b6e60d299211b2e6a87d79bc2ae4672581bd83db07caa74776`
- `RequestProject/Conditional/HealthyCoverGenericActionExtension.lean`:
  `4aab16ac7624df4e4d5d95f5fdd95a4a8f8d01fd3ecc5a84b7901aaf1ea58c2b`
- `RequestProject/Conditional/Va3GaloisComponentDescentCore.lean`:
  `71f9552aea0e2476547b3710ae49a2ebc62d4424ef56a11a7bc6834683a142d8`

The original status documents were also recovered exactly, then amended in this checkpoint
so they do not imply that the lost compilation cache still exists. The source baseline is
`835c0b138882daf955dda57329a605d5a43a3f4f`, with pinned Lean/Mathlib 4.28.0.

## Historical verification and current limits

Before the reset, both new helper modules and their named oleans passed; the axiom closures
of all twelve public declarations contained only `propext`, `Classical.choice`, and
`Quot.sound`. A separate extracted density argument also passed. The required named import
cone reached 90/129 successful modules, with no failures recorded. The compiled cache and
local per-module receipts did not survive. These facts are historical checks, not current
cache entries or a new verification receipt.

The integration source check in `Va3GaloisComponentDescentCore` and the downstream checks in
`CorrectedPreabelianTransferSourceData` and `Va3ComponentNormalization` had not started.
Those checks subsequently passed in the fresh verification summarized above. The integration
source was included in checkpoints because the user requested regular GitHub updates after the runtime loss. No source proof was replaced by an axiom,
`sorry`, `admit`, `unsafe` implementation, or additional conclusion-shaped assumption.

## Next verification and mathematical frontier

The requested named-import recovery and three integration checks are complete. Preserve the
source and compiled-artifact checkpoints. Any broader regression or audit belongs after
requested implementation, not as preflight. No global audit/report or R6/R7 build is authorized
by this recovery.

The legacy component smoothness field, remaining finite-type/normalization uses, all-level
ambient translations, compact quotient geometry, and output-side correction remain open.
S2, K-CERT, M1 and Target M remain open; roadmap count stays **0/17**.

## Scoped fresh-check receipts

```json
{
  "as_of_utc": "2026-10-02T06:17:06Z",
  "scope": "Only the required import cone of Va3GaloisComponentDescentCore, CorrectedPreabelianTransferSourceData and Va3ComponentNormalization",
  "lean": "4.28.0",
  "mathlib": "8f9d9cff6bd728b17a24e163c9402775d9e6a365",
  "command_template": "lake env lean -j1 -o <scoped output.olean> <module.lean>; future imports may resolve through byte-identical artifact cache",
  "counts": {
    "named_prerequisites": {
      "pending": 0,
      "running": 0,
      "passed": 129,
      "failed": 0,
      "blocked": 0
    },
    "helpers": {
      "pending": 0,
      "running": 0,
      "passed": 2,
      "failed": 0,
      "blocked": 0
    },
    "integration": {
      "pending": 0,
      "running": 0,
      "passed": 3,
      "failed": 0,
      "blocked": 0
    }
  },
  "receipts": [
    {
      "module": "RequestProject.Foundations.FlatFpqcDescent",
      "source_sha256": "b2b0dc49887ff4b6e60d299211b2e6a87d79bc2ae4672581bd83db07caa74776",
      "started_utc": "2026-10-01T22:00:23Z",
      "completed_utc": "2026-10-01T22:00:42Z",
      "seconds": 19.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "befa5d13f749ac3206ad923f9f84836d9adfb4b861cd59d283595602f5d9365c"
    },
    {
      "module": "RequestProject.Concrete.SymplecticSimilitude",
      "source_sha256": "1f3b29cd1b511feb55c8173810d3fef29ced7198557f39df4124ee271427fa06",
      "started_utc": "2026-10-01T22:00:42Z",
      "completed_utc": "2026-10-01T22:03:46Z",
      "seconds": 184.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "ca10b2ef65ab3e2f4312051ed3048e7996425ea6c59c2799065bde1fa37973fa"
    },
    {
      "module": "RequestProject.Concrete.LocalizedIntegers",
      "source_sha256": "1c90c858d3d31911887e673ab9359ae78df35d9591e51f9936d45b7a5775e5b1",
      "started_utc": "2026-10-01T22:00:23Z",
      "completed_utc": "2026-10-01T22:03:46Z",
      "seconds": 203.5,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "1b40f774518f8a40209973ece03fd4b8995b6da023fc8929b888edd6e8c21a22"
    },
    {
      "module": "RequestProject.Concrete.AlternatingPairing",
      "source_sha256": "c2146292ae6c11d30ded93c6a2d13fc85c2c7ccf30f3e14d5c98d21f340049d0",
      "started_utc": "2026-10-01T22:03:46Z",
      "completed_utc": "2026-10-01T22:08:03Z",
      "seconds": 256.7,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "1cbcdae813aca1a9713feb47351fc2e26075f6c9c815f010efae524c6e14f35c"
    },
    {
      "module": "RequestProject.Concrete.ReflexNumberField",
      "source_sha256": "c6cf56d205dbc430a70a3a86c84801975b8f1788646a38217c7bcf60d4bc3e7d",
      "started_utc": "2026-10-01T22:03:46Z",
      "completed_utc": "2026-10-01T22:08:04Z",
      "seconds": 257.9,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "461e0648d849d43eb3f8b527008da6c5fed3eb1aadc9a4c3b7326bb6feeb605f"
    },
    {
      "module": "RequestProject.Concrete.TotallyRealSourceField",
      "source_sha256": "c082cfb6f1590a1f59d84df18c0f43326612f5b2fdcfa9cd8040f85c0f4b5d56",
      "started_utc": "2026-10-01T22:08:05Z",
      "completed_utc": "2026-10-01T22:12:17Z",
      "seconds": 252.5,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "99a3bd0fa53e91601b5baf5698ce3f097568acfac53f9a06a6242352d3619451"
    },
    {
      "module": "RequestProject.Concrete.PerfectAlternating",
      "source_sha256": "c418f5d8e8a6088cdb7c018c4d59b6a3eeb48e62deef91d18f4527aa927a9703",
      "started_utc": "2026-10-01T22:08:03Z",
      "completed_utc": "2026-10-01T22:12:18Z",
      "seconds": 255.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "39927302223019fddf22ae3683fc70dd7bcaf39479b1b3d4a0a0933abac521dc"
    },
    {
      "module": "RequestProject.Concrete.AffineGroupHopf",
      "source_sha256": "30b722079879dbeb377fcb611b5cf016643e0f4db23208fcdbc51a4953363302",
      "started_utc": "2026-10-01T22:12:17Z",
      "completed_utc": "2026-10-01T22:16:21Z",
      "seconds": 243.9,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "c0acae1bf3eda98f39673824e8653a76ec04ed35119e2d3cf95d2129f0c5fa3c"
    },
    {
      "module": "RequestProject.Concrete.GoodLattice",
      "source_sha256": "1d39746401d5492d4c8fe1c265bed674b251f6fc0e27f4a2868a87f59f9d93c2",
      "started_utc": "2026-10-01T22:12:18Z",
      "completed_utc": "2026-10-01T22:16:44Z",
      "seconds": 265.8,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "8de8be38aa9eaad1c587045f343da13d565f018ff0c451555e12e83c7e0e51f7"
    },
    {
      "module": "RequestProject.Concrete.AffineGroupPoints",
      "source_sha256": "11940151d200c0c0097e49cc047ce39bc7dded0fd7360eb01a42c68f52f244fc",
      "started_utc": "2026-10-01T22:16:21Z",
      "completed_utc": "2026-10-01T22:23:51Z",
      "seconds": 450.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "a7cf997157dd8bc1dc822316fc26c42b8feb563ab7562c2e03706e089e83ecf2"
    },
    {
      "module": "RequestProject.Conditional.HodgeCoverTheory",
      "source_sha256": "50dec973597edb3349a45f96adda7998c1f74792c60bdc1d15ac6a936acb6976",
      "started_utc": "2026-10-01T22:16:44Z",
      "completed_utc": "2026-10-01T22:24:10Z",
      "seconds": 446.1,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "5425c069ceb74078e93d76812a16cc54121ab6d108eae328721c771153f35485"
    },
    {
      "module": "RequestProject.Concrete.LaurentPowerMap",
      "source_sha256": "acadda30ef41b09fd0e4e15426a977f90cf7ea199c8fe882607a9fc2639cac6d",
      "started_utc": "2026-10-01T22:24:10Z",
      "completed_utc": "2026-10-01T22:28:19Z",
      "seconds": 249.1,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "8e0f20492c463bde159589ae99d423ac92d2eae78749595528e3fab7449cef34"
    },
    {
      "module": "RequestProject.Concrete.HopfIdeal",
      "source_sha256": "322679f3471bc3181a13a9f1d28777cd5ecc9df6b21dd9fcbcfc8efebd95d152",
      "started_utc": "2026-10-01T22:23:52Z",
      "completed_utc": "2026-10-01T22:29:26Z",
      "seconds": 334.5,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "b3bf6a9215251b68eed145751e4e2fea183dabcb454372a762b0afbea330ec38"
    },
    {
      "module": "RequestProject.Concrete.AffineGroupProduct",
      "source_sha256": "6be56860c1e41d01ab2e7a0a312330948f828c214da7ad74eeeba605442cc414",
      "started_utc": "2026-10-01T22:28:19Z",
      "completed_utc": "2026-10-01T22:34:08Z",
      "seconds": 348.7,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "3e50087203a42d85d9127061e2f0767fcabb86082d6d3ed94427ae42abbd302a"
    },
    {
      "module": "RequestProject.Concrete.AffineClosedSubgroup",
      "source_sha256": "316042cb36869643a52966d24bb4e9e9742058c30c46ecd354552073866cd263",
      "started_utc": "2026-10-01T22:29:26Z",
      "completed_utc": "2026-10-01T22:35:01Z",
      "seconds": 334.8,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "58ab8cf02a162acd89027e07b160ebf8ca569cc093f3fb725a6bd6bfac859447"
    },
    {
      "module": "RequestProject.Concrete.AffineGroupSchemeMaps",
      "source_sha256": "f90d83e066143950cd30a08188955c6090ab835d45dcc77988b2973365438571",
      "started_utc": "2026-10-01T22:34:08Z",
      "completed_utc": "2026-10-01T22:41:06Z",
      "seconds": 417.9,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "9e121df50ed499ece8d8f8243c7f4dfce16329255dde95b3a7d34715746089b7"
    },
    {
      "module": "RequestProject.Concrete.AffineGroupBaseChange",
      "source_sha256": "81fbb36eb8894f55dd48e9b3282c817a7fb95f1de4456057166be18a344cd1de",
      "started_utc": "2026-10-01T22:35:02Z",
      "completed_utc": "2026-10-01T22:47:08Z",
      "seconds": 725.7,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "89ae53382466314e03e9def8a7250e7efbaff1108768f25cbf427e8319e77d79"
    },
    {
      "module": "RequestProject.Concrete.AffineGroupDirectProduct",
      "source_sha256": "dcf70a2d99a847d29a65a8f28590f23f27c129bb61c09cd543443be986d1186a",
      "started_utc": "2026-10-01T22:41:06Z",
      "completed_utc": "2026-10-01T22:48:51Z",
      "seconds": 465.4,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "71b5c6e3d228bc4c1cf537658978a52eb51b5c297690f4e89e85e88cd8332dba"
    },
    {
      "module": "RequestProject.Verified.FactorialUnitBinomial",
      "source_sha256": "0e7b1b9cea88ff9fb3eda975423f7cd38695ba1af7f53e4847b675250fb0d618",
      "started_utc": "2026-10-01T22:49:20Z",
      "completed_utc": "2026-10-01T22:49:39Z",
      "seconds": 19.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "944868b90aca135157636db9b84d25215d8f2ebc8b1577054aa4a0f91b23fe87"
    },
    {
      "module": "RequestProject.Verified.TruncatedExponential",
      "source_sha256": "e5b0a46fbe4c969d696b9c96c6719220044274d9a9fa06dd4a85c613298ec67c",
      "started_utc": "2026-10-01T22:49:39Z",
      "completed_utc": "2026-10-01T22:50:26Z",
      "seconds": 47.1,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "a7850ac5267bd76837bc6f0d86e96fe5abe04c233b0eb516896518f264781f01"
    },
    {
      "module": "RequestProject.Concrete.GeneralLinearCoordinate",
      "source_sha256": "7fff0d2d2a7a4c895f2a29a62260819453662514bd73936bb83b698d84e19d70",
      "started_utc": "2026-10-01T22:49:20Z",
      "completed_utc": "2026-10-01T22:56:17Z",
      "seconds": 416.9,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "7b458639a66c4916e85465024b508b1cf0a52214c10955e93723281835b72c6a"
    },
    {
      "module": "RequestProject.Verified.RootMatrixOneParameter",
      "source_sha256": "40c3323b0f11df7c23e898cf38071b854f36fae4d34e475f39f8d46bff5e81c8",
      "started_utc": "2026-10-01T22:50:26Z",
      "completed_utc": "2026-10-01T23:00:43Z",
      "seconds": 617.3,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "41ba739a4e8b68f47914684f2446f4e4b99ec0f08d884fd59c1b7bec8f33fc2c"
    },
    {
      "module": "RequestProject.Concrete.AdditiveGroupHopf",
      "source_sha256": "e69249068342a34830a322412de3eee06fc824c518e392a798f362c3e2f67a57",
      "started_utc": "2026-10-01T22:56:17Z",
      "completed_utc": "2026-10-01T23:04:45Z",
      "seconds": 508.7,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "f3f27cd3c5f482720430de44fca2a3a1715b10d168c2e9d00f701099055020b9"
    },
    {
      "module": "RequestProject.Concrete.GeneralLinearHopf",
      "source_sha256": "267106aacbad49956694faba50965b4cfcfbbb512c140703095f5e57f20a6dd4",
      "started_utc": "2026-10-01T23:00:43Z",
      "completed_utc": "2026-10-01T23:12:17Z",
      "seconds": 693.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "cc2f54b2b181bef27066299eef424f53de618d86ff64a7301a2f20c9f40b3f55"
    },
    {
      "module": "RequestProject.Verified.BoundedAdditiveMatrixFamily",
      "source_sha256": "3ada529f2fd2c366e00c07d9633b2b1ec8d098598b2c1cb6931b465e9c5e25eb",
      "started_utc": "2026-10-01T23:04:47Z",
      "completed_utc": "2026-10-01T23:16:31Z",
      "seconds": 703.8,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "7a98946b413d4f9f4ca8a7ad651d6acb5f783b617e7bb5e6352edefd2bf9df5c"
    },
    {
      "module": "RequestProject.Concrete.GeneralLinearRootSubgroup",
      "source_sha256": "f647a6d8285e1dbd7787a7ecfe5410fecac478f4bd8c0aa3da926f83d07e24d5",
      "started_utc": "2026-10-01T23:12:17Z",
      "completed_utc": "2026-10-01T23:26:11Z",
      "seconds": 834.1,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "73abc2f73aa40cd02ed6d178718b31b1ededfccc224055aa3c97437d9d94aecc"
    },
    {
      "module": "RequestProject.Conditional.PolynomiallyRepresentedRootFamily",
      "source_sha256": "3a078aad48a1fa4e3d5c7d7537a7ba0d0a0b0fde56ac0b896618f731e60cdbf0",
      "started_utc": "2026-10-01T23:16:31Z",
      "completed_utc": "2026-10-01T23:31:27Z",
      "seconds": 896.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "8ecf83a492f8a1b948a6fccbfe06a4639c40e31c037472468b454b44a01b2e72"
    },
    {
      "module": "RequestProject.Verified.RootStringPrimitiveCoordinate",
      "source_sha256": "9e6ae56748b39c74f4bd475c38cc2f3c538abbc280118cf62341c4ac14fea40a",
      "started_utc": "2026-10-01T23:26:11Z",
      "completed_utc": "2026-10-01T23:42:37Z",
      "seconds": 986.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "82098b08f19c55df4d63b554754de4a2d7ad0e2acbe93aa08599e278dbef7b55"
    },
    {
      "module": "RequestProject.Verified.OneDimensionalTorusCharacters",
      "source_sha256": "2911630b91d9b0c9bdb74bf1cc682036e8a199da86b99d926cd15ec71927de82",
      "started_utc": "2026-10-01T23:31:27Z",
      "completed_utc": "2026-10-01T23:56:10Z",
      "seconds": 1483.0,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "254225c32bb3e6c2b6e92d0f9ec9b080722306ad80c346266d78355fd8b5a6e3"
    },
    {
      "module": "RequestProject.Verified.EndomorphismNilpotenceDescent",
      "source_sha256": "0184b85cd59cbe41bdac4b60cf862008b21c760d05f9ff48cc58c709afebc9bb",
      "started_utc": "2026-10-01T23:56:10Z",
      "completed_utc": "2026-10-01T23:58:49Z",
      "seconds": 158.7,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "77866569c7a16376b7b9c27adfd0238548b4630cfb247c1a94cd952a008c51d7"
    },
    {
      "module": "RequestProject.Verified.SeparatedSpectrumProjectors",
      "source_sha256": "b71629bad65c91d23c44911008c2f9d5237677983d0dd098894f1087fda2b4a1",
      "started_utc": "2026-10-01T23:42:38Z",
      "completed_utc": "2026-10-02T00:00:49Z",
      "seconds": 1090.8,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "50d39b4f431078df846fcff618abe7ad9c9b367e7caa93b2ef00c20f3586cf10"
    },
    {
      "module": "RequestProject.Conditional.IntegralChevalleyRootStrings",
      "source_sha256": "cf5c2356e34851ddac6bbbb89871f18aa5d4744bd38ef0c73cc38de3a5fe8e29",
      "started_utc": "2026-10-02T00:17:53Z",
      "completed_utc": "2026-10-02T00:21:47Z",
      "seconds": 234.4,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "fbd788d1d1a664d61f5fc6d372af8f0070c2fba15590458752436b06565f83d2"
    },
    {
      "module": "RequestProject.Conditional.QuotientBaseGeometry",
      "source_sha256": "ae193da5a6ecded28670a61299a3618db2e78926f13b66f56efbf3d1ccc47039",
      "started_utc": "2026-10-02T00:17:53Z",
      "completed_utc": "2026-10-02T00:27:27Z",
      "seconds": 573.6,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "753b57a9de286528aae103a28c7210921fca8d93b030f0df3ecc00a8c5fc1340"
    },
    {
      "module": "RequestProject.Conditional.ElementaryPLieRecoverable",
      "source_sha256": "4da673118e152e8b048d6c0f34ba0a083bfce887334b9567b1eedd939285795f",
      "started_utc": "2026-10-02T00:21:47Z",
      "completed_utc": "2026-10-02T00:36:21Z",
      "seconds": 873.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "249369d387139feb1e2a009e0a3619325c139c0ef2daaa9f4a7e22ff094fb61b"
    },
    {
      "module": "RequestProject.Verified.FiniteOrthogonalIdempotents",
      "source_sha256": "41e453e5b0ac375758c9864b36ecd3c169190de707ba90b488c68e5a5792470d",
      "started_utc": "2026-10-02T00:37:44Z",
      "completed_utc": "2026-10-02T00:39:27Z",
      "seconds": 102.4,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "562e7bf0f4f29ca667711862ac4de06979ddb003b46625704bbf7a398e9d0a6f"
    },
    {
      "module": "RequestProject.Verified.CommutingPolynomialProjectors",
      "source_sha256": "b47b8fc3e620d24fac98e169a69789beec8abe790b990f23f3352e76e545953a",
      "started_utc": "2026-10-02T00:37:44Z",
      "completed_utc": "2026-10-02T00:39:29Z",
      "seconds": 104.7,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "c52378fe9c6e9724c0451ebd072394940ca2eb8246b99155281ef9f2bb869708"
    },
    {
      "module": "RequestProject.Concrete.AffineGroupProperties",
      "source_sha256": "e00260d10342c91532d8aa7a0d62c97027362d259a8505a8fbcbf8239198043b",
      "started_utc": "2026-10-02T00:39:29Z",
      "completed_utc": "2026-10-02T00:46:37Z",
      "seconds": 428.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "cb20e50e5ef39d8426a6b5d80214e39f5380c83aa429f968ac935c2ae3365707"
    },
    {
      "module": "RequestProject.Verified.Sl2StringPositionRecovery",
      "source_sha256": "bed857e15908d160e80f9c1265971be2c853c25b344f56ad6a9bd3cb7395469d",
      "started_utc": "2026-10-02T00:39:27Z",
      "completed_utc": "2026-10-02T00:47:05Z",
      "seconds": 458.4,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "09e89b1b1404760273d0f071b3faeae56fdad233dc1e0a4e2b71c4e67fab301a"
    },
    {
      "module": "RequestProject.Conditional.AE3PiLocalizationBase",
      "source_sha256": "e2d0c252568c670d76e281095e46f0637d43eb3042b346626d25985fd21eb88b",
      "started_utc": "2026-10-02T00:47:36Z",
      "completed_utc": "2026-10-02T00:54:56Z",
      "seconds": 440.1,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "cb1f34e3e50571ae13fc9066b1e16390ac04babdc2b6923ec1c81db57047fd7f"
    },
    {
      "module": "RequestProject.Conditional.AE3NormalizedRootRecovery",
      "source_sha256": "b86cec1bf5b8d3972a07973032e8a37ff29cb3c70eff97a723ca81ee4aaf2409",
      "started_utc": "2026-10-02T00:47:36Z",
      "completed_utc": "2026-10-02T00:55:00Z",
      "seconds": 444.7,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "15c9c43321f4b4bb7f99f689f6febc1a1ab3c4c5e278cb231dd7828fd2d0332f"
    },
    {
      "module": "RequestProject.Verified.Sl2StringSumRecovery",
      "source_sha256": "923aa65000bf06dfc7284c8a856e5fbfc5488d57fb47cba968d27cf5007e2a00",
      "started_utc": "2026-10-02T00:55:00Z",
      "completed_utc": "2026-10-02T01:11:13Z",
      "seconds": 973.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "35be4ec616cf0e4306551309ec7913919143de640a2b4cb8755d2147f9bc5871"
    },
    {
      "module": "RequestProject.Conditional.PLieRecoverableTorus",
      "source_sha256": "72d5cc3176a6b9add067e363558534a63c54059b98cb9dde29574a1fd350fd80",
      "started_utc": "2026-10-02T00:54:56Z",
      "completed_utc": "2026-10-02T01:11:14Z",
      "seconds": 978.1,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "df197232152478936e53284cd45cde0865ab8e3c06501d7d85f7ba6ba47733bb"
    },
    {
      "module": "RequestProject.Concrete.AffineGroupTransport",
      "source_sha256": "418a2abdabaff0f5ca2de83093c1310a19dd7328eeb7b577d0f55f81e3e26f30",
      "started_utc": "2026-10-02T01:11:13Z",
      "completed_utc": "2026-10-02T01:22:05Z",
      "seconds": 651.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "28a507ba2efe7b40a1febcd11a3fba96b75adac120a8e6de1727734a9dd5abdd"
    },
    {
      "module": "RequestProject.Concrete.GeneralLinearBaseChange",
      "source_sha256": "ca4ca8cd2c94a95eaa63583420d94e4cb55477435950200fcab79d40dca8001e",
      "started_utc": "2026-10-02T01:11:14Z",
      "completed_utc": "2026-10-02T01:22:39Z",
      "seconds": 685.4,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": false,
      "olean_sha256": "2b63dba9144cff158ef5164d0f9dd35a305c65be5d1a4d63d9a66f8e74a1518a"
    },
    {
      "module": "RequestProject.Conditional.AE3ModuleBaseChange",
      "source_sha256": "0948bcb810fd87705083515980fde1a9c69e19fcd046c8c83df3c8386c2e1416",
      "started_utc": "2026-10-02T01:23:11Z",
      "completed_utc": "2026-10-02T01:27:30Z",
      "seconds": 259.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "f0ee1a0d1cac202a0d5ced1bcce31e139398a6782eaa5b48eab3d3a6e25b7a1e",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Concrete.GenericFibreLocalization",
      "source_sha256": "22774983eaa73ef222d4f095dcb3877c93275458a25b26fd305bbc44538c9ee4",
      "started_utc": "2026-10-02T01:23:11Z",
      "completed_utc": "2026-10-02T01:27:35Z",
      "seconds": 263.4,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "f9986702c49fe0332a2ac989727342e692631b14428561297eddddf71ce70bd1",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Verified.NilpotentConjugationLinearization",
      "source_sha256": "48aa3c46df81774c05f5a8630816dd212c4ad95573879728e316a657afaed87b",
      "started_utc": "2026-10-02T01:27:35Z",
      "completed_utc": "2026-10-02T01:31:58Z",
      "seconds": 263.7,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "6a02be70640565300a5fd0c62ea7ac6358d0069eea430f92f2e1cdd00f591237",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Concrete.PiLocalizedFibre",
      "source_sha256": "5020476b17ac8cce67023aa46d17ccc9d7b69dd45facb8e55f825d16adfb30ba",
      "started_utc": "2026-10-02T01:27:30Z",
      "completed_utc": "2026-10-02T01:32:06Z",
      "seconds": 275.6,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "7709a89f8cb8f5aac1e603edfe554d11e27e6f195e42d1eec93d8cc9d10b83dc",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.SGA3CommonAmbientBigCell",
      "source_sha256": "a7df82711b9c2b73eb6cc22cc06eb5028ab1255dfe7b9111baad8b1859f2d7b5",
      "started_utc": "2026-10-02T01:31:58Z",
      "completed_utc": "2026-10-02T01:36:29Z",
      "seconds": 270.3,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "2c1549d66e1c09461a606ec963b47d5b71426084e8e3cef76c03f11bab11541a",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.SGA3RepresentedBigCell",
      "source_sha256": "d215c9cdabaa4c4b8535e28b78c23fc649fc884992046c5e4dfffe4accd2787c",
      "started_utc": "2026-10-02T01:32:06Z",
      "completed_utc": "2026-10-02T01:36:50Z",
      "seconds": 284.1,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "6a5957527dff2fb7954d1e953e86dae4d97439428f2b4fa2900dd64d7e795b5d",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.StandardSl2RepresentationBound",
      "source_sha256": "4e15fb1d183b1ab4a6b51eca2106b21fb2a75b6a213199fff8fdbbded1fd739a",
      "started_utc": "2026-10-02T01:36:32Z",
      "completed_utc": "2026-10-02T01:43:29Z",
      "seconds": 417.5,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "43c35776c0d6e29c8326af174ab3a21077ca5092b261fba18b303680a1ef3af0",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.StandardSl2CorootWeights",
      "source_sha256": "4b742df11db98dcd7281371501ba195c207527fc2cae3118cab31e13be339e0c",
      "started_utc": "2026-10-02T01:36:50Z",
      "completed_utc": "2026-10-02T01:45:16Z",
      "seconds": 506.1,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "be240b9740a2e92a6258acb16af6be0a6db94809b2046c1693c746654cd12fb2",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Concrete.AffineGroupMorphismProperties",
      "source_sha256": "8da6392ea2fc5a3e61b6acdd7f3d4fea9d5869472694db84599a87ead9830519",
      "started_utc": "2026-10-02T01:43:29Z",
      "completed_utc": "2026-10-02T01:51:26Z",
      "seconds": 476.3,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "265e5cfc22c826f5f8dcea0e4b6e40c29d8d0204f184889833e8dd337445a7c3",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3PiLocalizedGroup",
      "source_sha256": "ae30cbc69bf68044eac01cd575cee5a3269360bc0aeb7983507a1c337feb9e43",
      "started_utc": "2026-10-02T01:45:17Z",
      "completed_utc": "2026-10-02T01:54:14Z",
      "seconds": 537.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "2f9950ef036198eab8e23d04a92854f10577cd281a2d934ad088c6fbef12d770",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3PiSchematicClosure",
      "source_sha256": "ee4dbd316ac3725404af5869c41e3792cd3a1735cbb735dfb57e53ffbbadb24a",
      "started_utc": "2026-10-02T01:51:26Z",
      "completed_utc": "2026-10-02T01:59:57Z",
      "seconds": 511.8,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "31c2cd204e11f0792deb1128cc59de053bae56c9e60f982fb268c5a8f8e30ffa",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.NilpotentLayerQuotient",
      "source_sha256": "4e23a7735d617e0925c9ccced7bac87fecb49d9f2a2a6ee1757e241e00e4746f",
      "started_utc": "2026-10-02T01:54:18Z",
      "completed_utc": "2026-10-02T02:01:07Z",
      "seconds": 409.9,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "f91c0505845aa26c1e9dce29b41a5acfc190281da3563efbbe9dfce0975e5421",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3ProjectorCorrection",
      "source_sha256": "79b94268a381e93bd119df7a34a2285592ecc41f22dfde3ae8c767d0d24d6e3e",
      "started_utc": "2026-10-02T01:59:57Z",
      "completed_utc": "2026-10-02T02:06:14Z",
      "seconds": 376.4,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "9971391cb1bcf8a4d2a7a6233e82b0e84a000504dd9ceca1932ca08efa3c548f",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3ReductiveOverlapRecovery",
      "source_sha256": "9f5696d81bf0a5fa30b069d484a4b194ab6356416afb227cab31e28eaa4ca68f",
      "started_utc": "2026-10-02T02:01:07Z",
      "completed_utc": "2026-10-02T02:06:27Z",
      "seconds": 319.3,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "70a74318af86360a465d6c45d2ce122e0556ce2da79b72a4aa3de204623886ab",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Open.FlatSchematicClosureTarget",
      "source_sha256": "efc1092ae29426354fbc95638bc65af8078c13bca69d3387efbec45ec960a934",
      "started_utc": "2026-10-02T02:06:14Z",
      "completed_utc": "2026-10-02T02:16:53Z",
      "seconds": 638.7,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "f4d9b32afe321a7580ab0c8cfb9b9d265a4cd9cd86899141e473210207cc231d",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3EasyRangeTorusRecovery",
      "source_sha256": "df6b38fea1bc30cb3eecd32c0fc8c6e049c55aa14248dfd9be6990d3e5219ea1",
      "started_utc": "2026-10-02T02:06:27Z",
      "completed_utc": "2026-10-02T02:17:22Z",
      "seconds": 655.3,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "254673d252dff34b75daa53a516c8dd40318da7ed79973da2ac03354c59193bc",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.StandardRootCorootWeightRecovery",
      "source_sha256": "fd33325f09bdf3040f0d61ffa9ea51312259ceac31c7da28b58f637453632f69",
      "started_utc": "2026-10-02T02:16:56Z",
      "completed_utc": "2026-10-02T02:27:56Z",
      "seconds": 659.7,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "631c6d9da7a6be2d76c564f3683d1aedc8d7953c66f8a08bc2ff300519fba0bb",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3RepresentedPiClosure",
      "source_sha256": "3ae2f8e7c9773a7ed7e19889466ce87b911cbac75d3aecf7bc13c6dfe0c8caf5",
      "started_utc": "2026-10-02T02:17:22Z",
      "completed_utc": "2026-10-02T02:29:23Z",
      "seconds": 720.5,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "0ba9c01db53afa03a2cf9d56ee473c2b5f7914befd89fa4e6c07bfae50f432a9",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3ComponentGroups",
      "source_sha256": "c6dcd9e2f928b8c7dd39c4b9c970758c6e9415292af5d7cbf9807a236efe9e0c",
      "started_utc": "2026-10-02T02:27:56Z",
      "completed_utc": "2026-10-02T02:38:22Z",
      "seconds": 625.9,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "384f235bec8dadc344c044f6d70589673b2f03fdea1e174e3593920f9b7557de",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3ComponentPiRegularity",
      "source_sha256": "0d52f8a70965d51725c5f8f9a2057ad0eaf13cb964d899f534a9b76d233ba298",
      "started_utc": "2026-10-02T02:29:23Z",
      "completed_utc": "2026-10-02T02:41:07Z",
      "seconds": 704.6,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "6f7c560d075080656c92010b04c7762c6939a3f10942ef9e0473fa91e43d1c8a",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Concrete.AffineGroupBaseChangeTower",
      "source_sha256": "37bd6b0840700539ca19d1f906a6148addbb5cb275fd041089fea37645df09a2",
      "started_utc": "2026-10-02T02:38:22Z",
      "completed_utc": "2026-10-02T02:50:33Z",
      "seconds": 730.8,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "fb8158a844403a2dbcf51904d4e26281dea25d22f674fdd81eeeb277d86ce121",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3TorusLieCongruence",
      "source_sha256": "064a6b1a0d553b797f59013ca7be6f2c0697316dadead00674aa2893baefff20",
      "started_utc": "2026-10-02T02:57:48Z",
      "completed_utc": "2026-10-02T03:00:30Z",
      "seconds": 161.8,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "b7265b688e4e322a48b7677daf116bb330716b7d17c3d5b6258c5f4966f61bee",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AffineAmalgamatedGroup",
      "source_sha256": "4c52a4f1fa4427b704a304540167ae86068592276a190ea8e018b4fed64643fa",
      "started_utc": "2026-10-02T02:57:48Z",
      "completed_utc": "2026-10-02T03:00:30Z",
      "seconds": 162.0,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "c3fee2708ce9efbab08a7c82428ed79c8a48ac499b71a0bb228d7127d8238e1d",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3AUTssSpecialFibre",
      "source_sha256": "4b23d7f5a5dda75510ab25bfd321bea8dd834e796adf79331f3fb8db4c8097ed",
      "started_utc": "2026-10-02T03:00:30Z",
      "completed_utc": "2026-10-02T03:06:28Z",
      "seconds": 357.6,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "7aa3c11ca1fc301a69c14b6d249ec5b51a26eff58ba3f8c051bfc8c0368eba5b",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3RepresentedComponentPiClosure",
      "source_sha256": "82531df4a696b6e39f8d916677d0fb1d2f2f63de0b8d97e6caee57c011d91c33",
      "started_utc": "2026-10-02T03:00:30Z",
      "completed_utc": "2026-10-02T03:07:02Z",
      "seconds": 391.4,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "4d821859a555f73cd05fd080570f1d9ce424955460608b5e47053ea81b0409de",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3GlobalReductiveClosure",
      "source_sha256": "dc3f43a5d9c436aa955c6082408ec0c2d01c4b95984b35a6667ebeec7029ea96",
      "started_utc": "2026-10-02T03:06:28Z",
      "completed_utc": "2026-10-02T03:15:57Z",
      "seconds": 569.8,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "29ec4e6727cd3e9512643bb2a2fdac89f1e595f38106d61558d0e0cbd483375e",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3RepresentedComponentMigration",
      "source_sha256": "1dcdcfbf6d1a015a6c7f6bca18615b8ee80973f27839713cc21c7c416edc591f",
      "started_utc": "2026-10-02T03:07:02Z",
      "completed_utc": "2026-10-02T03:18:42Z",
      "seconds": 699.9,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "78b322ff1e31a4990242398fc2ac37247dc00ce19731cf38078300d24f12d321",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Verified.FlatCoverDescent",
      "source_sha256": "0e812df5b4b50dfb01cc9c76fe0589e2c7c82d356781821f40f9b50bb0614c40",
      "started_utc": "2026-10-02T03:16:03Z",
      "completed_utc": "2026-10-02T03:18:46Z",
      "seconds": 163.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "385e294e2ae6f3c9e3ba72c03ff5598647af4a1e0360881c5059f9ecee5dc095",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3OverlapGroups",
      "source_sha256": "f56d060cbc73dc3dd060dc67fba64aaf128c379720d79940dddd0b820a7581a1",
      "started_utc": "2026-10-02T03:18:46Z",
      "completed_utc": "2026-10-02T03:25:26Z",
      "seconds": 399.6,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "ef288f8d63aad36563cfc09c96df452efb9bd0c0f1938b48acef823aaad6f796",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.VasiuAE3ActualSourceData",
      "source_sha256": "cee2643ba2a4b4c6b0f5ebdee88a43b43214add8926688f6b5b7f70fdd8ee5c3",
      "started_utc": "2026-10-02T03:18:42Z",
      "completed_utc": "2026-10-02T03:25:49Z",
      "seconds": 427.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "7b48c375a6ec5c277c22a657a5faf5d68be85fb8cd7b271c4c989af206d19f00",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3PiContractedFactorization",
      "source_sha256": "238ba445d9b9053f04acfe44e81611bd8d6d80a3d7303b8a83b7dac289f889e0",
      "started_utc": "2026-10-02T03:25:49Z",
      "completed_utc": "2026-10-02T03:32:03Z",
      "seconds": 373.7,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "fbc5e595da69c3be110d88a5fc839768b7867dc978ebcb8c6833a2c7c52391b5",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3ContractedQuotientFlatness",
      "source_sha256": "08841284952a8a57cf18726ee9432952ae89bbad2e1e172ea6478b58126dcfb3",
      "started_utc": "2026-10-02T03:25:26Z",
      "completed_utc": "2026-10-02T03:32:38Z",
      "seconds": 432.5,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "8f375a96fa4af72a7df5c052c063cf9f92a56f89b6ade0997ab476ddbf9f91fe",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3QuotientBase",
      "source_sha256": "3adc12751e8e45e250ee0af998636f6e112544204d8b903f241f438a1a489f38",
      "started_utc": "2026-10-02T03:32:08Z",
      "completed_utc": "2026-10-02T03:38:54Z",
      "seconds": 405.9,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "27f6912205ec6a5c2aac15ea76736f6f61bd2c52ec7ab06307b1da6ce30b20bd",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3RepresentedOverlapMigration",
      "source_sha256": "2c113b2db1bc8bc412bdb1958653122cdf7cdf51b05c8c8bad93481a5d30551b",
      "started_utc": "2026-10-02T03:32:38Z",
      "completed_utc": "2026-10-02T03:38:55Z",
      "seconds": 376.3,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "06eade5d4197bf7f3c4dce6353fba838df574fd5a50d9c21da16886d8ba4583b",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Concrete.TwoIdealQuotientEqualizer",
      "source_sha256": "9c6388cb691a54f1f8d6a4bb9aa1f35e85aca61752b0659beb794d7451ce28b4",
      "started_utc": "2026-10-02T03:38:54Z",
      "completed_utc": "2026-10-02T03:39:18Z",
      "seconds": 23.9,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "8990aaf451d480ef4f7d6f0ec00ca520f0597244613e2d25ab5c4df6698eae29",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3H0PrimeRootBigCellSmoothness",
      "source_sha256": "e0fdd56517c8fa901ed98a51342ef4a83bb55b7c9e0b773ed610396ff8f65906",
      "started_utc": "2026-10-02T03:38:55Z",
      "completed_utc": "2026-10-02T03:44:59Z",
      "seconds": 364.0,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "d49de4fc4f09467db18037ab733350088c74c78c7d125853b6e09eb5a739579f",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3SourceBaseAmalgam",
      "source_sha256": "69e8a28bb2fda139bf70c73f50721c8d2ceffeda85b4242bea29799ff9b7dfa5",
      "started_utc": "2026-10-02T03:39:18Z",
      "completed_utc": "2026-10-02T03:45:48Z",
      "seconds": 390.0,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "699d5aa2a2878a8d28d8dfe648bf2a1f2a60ce9f4f07e3a2afa395e66f9f7d4a",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3AffineGroupHopfPilot",
      "source_sha256": "62ebd55282a9c5f3d3835d3dfc6079596e69d936bdccf56eb4cb16579c7eccbd",
      "started_utc": "2026-10-02T03:57:27Z",
      "completed_utc": "2026-10-02T03:58:53Z",
      "seconds": 85.9,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "f59f3559a50d4a84cd78681f0b04aa3ab86f0be7ccba0caf3abe79e39f7d04a2",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3GlobalAmalgamation",
      "source_sha256": "93186dcf668918697e9e09710e3cd8d570534e41153ab1e6d0f7135870099b62",
      "started_utc": "2026-10-02T03:57:27Z",
      "completed_utc": "2026-10-02T03:58:53Z",
      "seconds": 86.0,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "d922dde89883827030769f11de6b04ef8c6a53b749a3c9f8ab9909bfb6e64e31",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.FiniteLevelIntegralModels",
      "source_sha256": "2dec5673e9d7fb76e8a6efb45158c826343271e4b2aacea2ba5457ef87e50b69",
      "started_utc": "2026-10-02T03:58:53Z",
      "completed_utc": "2026-10-02T03:59:07Z",
      "seconds": 13.9,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "24d84671ba23d2fef755e9fa4331d61cd57c01d74631b4c82f0a858cba253fc1",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Concrete.FiniteGroupInvariants",
      "source_sha256": "f92441444a788e290d48329c4f2db30479a5db8feef3a041d2fd0d563e378f5f",
      "started_utc": "2026-10-02T03:58:53Z",
      "completed_utc": "2026-10-02T04:01:34Z",
      "seconds": 160.5,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "f7f7f5d01a2179c47354149d982394f75d7f5cbed446741983594a811ccd81dc",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3RepresentedOverlapRecovery",
      "source_sha256": "9ebf4eb9853f119c1bee35a18e79ed667ab3c64ce8f45247f25f0c91346cf191",
      "started_utc": "2026-10-02T03:59:07Z",
      "completed_utc": "2026-10-02T04:08:47Z",
      "seconds": 579.9,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "5ac7e1d650b60d4cf9ad0c66c8c0c0bb8dbfb8bcc0e61a3e1ce079d4667d5756",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3TwoComponentBaseEffectivity",
      "source_sha256": "a40e2970fd06d96371fb29d97d7e8b67306a23a5c14b11db475d1d4f5568cec7",
      "started_utc": "2026-10-02T04:01:34Z",
      "completed_utc": "2026-10-02T04:13:27Z",
      "seconds": 713.3,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "6609e9624603154dbb5520fd72c367b4b9a89a7f22f3f48f257fea6f200aae81",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3RepresentedComponentRootClosure",
      "source_sha256": "5faa0d4451564b9a44e5aadf6f78e1ae18cf5449dd2b9b208f065b3d20e847fd",
      "started_utc": "2026-10-02T04:08:52Z",
      "completed_utc": "2026-10-02T04:17:38Z",
      "seconds": 525.7,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "593eb9b2ace11884e9be74f7e7cf7ad58aad8b79b0583af1db64d16d059408a0",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3RepresentedEqualizerEffectivity",
      "source_sha256": "e64bb6a3d23d5f318438e2ee5a18376c1eef8d2ccee90f38dc7b72475420d165",
      "started_utc": "2026-10-02T04:13:27Z",
      "completed_utc": "2026-10-02T04:22:06Z",
      "seconds": 518.3,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "01aedb35bc01187cd3bd7fc84456b3ef8809991fa1bb75009fb5912f133f3463",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Verified.FaithfullyFlatAmitsur",
      "source_sha256": "175098c945de1cd9f70bae750215848313375263263b2f6313fa93e9edd4da08",
      "started_utc": "2026-10-02T04:17:38Z",
      "completed_utc": "2026-10-02T04:26:04Z",
      "seconds": 506.4,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "d9a0b3877eddc83bda2ba1ba06f2ea3a95cf69a97ae887b23c37c1311b434348",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Concrete.AffineFiniteGroupQuotient",
      "source_sha256": "b971bfe3ee871ce651f14012ee5cc0cacb0b0a7d785658621b8baeef8ad8e60c",
      "started_utc": "2026-10-02T04:22:06Z",
      "completed_utc": "2026-10-02T04:30:07Z",
      "seconds": 481.3,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "84d1c89b0c5205a496449fe420c00e1013dd81831c494c103642d037edacb900",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3RepresentedQuotientAmalgam",
      "source_sha256": "f1fa00fdc74fce3284bdcd8d6b20157844a28200165036fc285af382fa55cc6e",
      "started_utc": "2026-10-02T04:26:04Z",
      "completed_utc": "2026-10-02T04:35:08Z",
      "seconds": 543.3,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "69d6afcaf140d227aa4dff697015d3c770f4f1957cfab3ffa1cd2fdb3a9d41ec",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3TensorEqualizerHopfDescent",
      "source_sha256": "30a37e72b46ad1ca9a6942936bba465583057becfc1b37519684f0657eaa83b1",
      "started_utc": "2026-10-02T04:30:11Z",
      "completed_utc": "2026-10-02T04:39:32Z",
      "seconds": 560.7,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "e7cd064dc61e10e2dd6f893aaa24495d7839de898a5ac81faca2dca88c5664fc",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Concrete.AffineNormalization",
      "source_sha256": "4eb27dc30790af899cf3fbe9e19a4df3401ff53217238a61d6eb75403f1ba558",
      "started_utc": "2026-10-02T04:39:32Z",
      "completed_utc": "2026-10-02T04:42:16Z",
      "seconds": 164.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "a8d5dc1c2251dfee0d48d0466b3bb5b5b05a92a7565fee6ebae09d7b76de9aa7",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Concrete.GroupAlgebraPrimitives",
      "source_sha256": "7812a5af843aef1eccec434d074c545e548d1e5bb6f7bb2d95c7be2cec0bc4b0",
      "started_utc": "2026-10-02T04:35:08Z",
      "completed_utc": "2026-10-02T04:43:44Z",
      "seconds": 516.7,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "e176f21cfd0edc11a1f6957efc84919498b6add36fbacc992a46962e4b001f84",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Verified.FpqcMorphismDescent",
      "source_sha256": "809e328d7c620e7b08db9d8fefe5e3cc854692a2a476bdb34eb4b88be1cc627b",
      "started_utc": "2026-10-02T04:42:16Z",
      "completed_utc": "2026-10-02T04:49:23Z",
      "seconds": 426.7,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "63d714c8f341047c636f45878c9432381761e7a14f4aee2934a9b2aa6859783d",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Concrete.FiniteGroupQuotientTorsor",
      "source_sha256": "c8956d1cc5636b3945515f578fe90e089ff910f471b77de7d8de5c7486d54e48",
      "started_utc": "2026-10-02T04:43:44Z",
      "completed_utc": "2026-10-02T04:50:12Z",
      "seconds": 387.9,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "fe227b4b36e24ead72e5cf053c37543ee4e6085334e6f92c2b0c2c484df2e29e",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Vasiu.GL2AdjointGroup",
      "source_sha256": "10cc121c70451e3d2ae7f657a9cd4afebc7220fc89a630caec355d93ad1057e7",
      "started_utc": "2026-10-02T04:49:29Z",
      "completed_utc": "2026-10-02T05:00:10Z",
      "seconds": 641.1,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "49b3d346154f0a0e953e79326a0f7bd8fb94d2fb30815adc43a28427f686d744",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3RepresentedQuotientTensorDescent",
      "source_sha256": "d328f694ac128f978d630fcaed563710d4f2c275c23880bed3e047d710666d78",
      "started_utc": "2026-10-02T04:50:12Z",
      "completed_utc": "2026-10-02T05:04:41Z",
      "seconds": 868.3,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "5480d5f15977786d0c35cce8ee2b10cce0e1b812dc557e7bdbbcec6b7b3addec",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.SchemeNormalization",
      "source_sha256": "f9b02b2ec11a2686545eddbad5d4d2ebbe666c2991e4e05d8df6846dc2e6c43d",
      "started_utc": "2026-10-02T05:04:41Z",
      "completed_utc": "2026-10-02T05:07:51Z",
      "seconds": 190.1,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "dbcd6fee244942417ac7e220faf6d8fa916eef4a33922fecd9f4d41eff98f9d1",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Concrete.ReductiveGroupScheme",
      "source_sha256": "68bc1387dab0c4259929b6ececa98b5d53cc880ff143093b96d2894cc2cd926d",
      "started_utc": "2026-10-02T05:00:10Z",
      "completed_utc": "2026-10-02T05:09:12Z",
      "seconds": 541.3,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "0a1bfc9b6e82429f3a285193211c8aa021d63b9c422746915df1e659627dd40c",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Verified.FpqcMorphismDescentGeneral",
      "source_sha256": "4be33ac2aa7e3cd205c363054d17bd18895cefa0dfa08d67a2e5f066c03dd2bd",
      "started_utc": "2026-10-02T05:07:51Z",
      "completed_utc": "2026-10-02T05:14:40Z",
      "seconds": 409.3,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "895e63b38bb89ff108c5461c18b3788cefa28929d21fc232a49c30b201bc77da",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Concrete.FiniteGroupQuotientTransition",
      "source_sha256": "384e8171ea605e01e443d624759b513c2ab3664ee4e9961067371acd86ef46fe",
      "started_utc": "2026-10-02T05:09:18Z",
      "completed_utc": "2026-10-02T05:16:39Z",
      "seconds": 440.7,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "07a25f2fd2ac7f3482f5a59d69db91b74754e39a694a6e904f3ce08411db31d4",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Vasiu.StandardModularGroupModels",
      "source_sha256": "bcf2906cbe6a185f21b549338a028e66f121bc327668c670fea0e845d92b519f",
      "started_utc": "2026-10-02T05:14:40Z",
      "completed_utc": "2026-10-02T05:19:25Z",
      "seconds": 285.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "91dc204f9ace4b445ee26de3a234c0d60b042bd984e46dcaab9044f59b64b936",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Vasiu.GL2AdjointBaseChange",
      "source_sha256": "c2b3a7a7a95c6eff0c356658b0f596a83250913add8324b2fbcb1267989e2c01",
      "started_utc": "2026-10-02T05:16:39Z",
      "completed_utc": "2026-10-02T05:22:28Z",
      "seconds": 349.9,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "f9be70c416c6b6d4f6c847e693a9b74c184320f40c6855a61dd51e02823bf9e4",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AE3QuotientBialgBaseChange",
      "source_sha256": "7ac9fdb095baddc026b23fa91fa21545eb5feea2d3f8e14061a8235800c1ed8f",
      "started_utc": "2026-10-02T05:19:25Z",
      "completed_utc": "2026-10-02T05:26:10Z",
      "seconds": 404.8,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "5f3307b4402ab40c884357230fa95b5e353fa41ee5ecf138d37e232a210d7261",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Concrete.FiniteEtaleTower",
      "source_sha256": "1202aebb3361aa036b93a42295d6a49670a1a14ebb23bb834a4b91286ca31814",
      "started_utc": "2026-10-02T05:26:16Z",
      "completed_utc": "2026-10-02T05:28:00Z",
      "seconds": 104.0,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "5286f27773fdda58a0599c8037bc9e6c378c6cea60342c79ba2d3fa909ca5e55",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.IntegralCanonicalModelGeometry",
      "source_sha256": "5dac42c93e73b6e6c1a745c4c624f20362d4d9bd169197f01fecf6a3db1b7d98",
      "started_utc": "2026-10-02T05:28:00Z",
      "completed_utc": "2026-10-02T05:28:24Z",
      "seconds": 24.4,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "9770fdcfd7ff8cc5e62a773011a1eea611cc393a5a96b36be4c1e6a44d6b81aa",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.HealthyCoverGenericActionExtension",
      "source_sha256": "4aab16ac7624df4e4d5d95f5fdd95a4a8f8d01fd3ecc5a84b7901aaf1ea58c2b",
      "started_utc": "2026-10-02T05:28:24Z",
      "completed_utc": "2026-10-02T05:28:33Z",
      "seconds": 9.0,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "7afdc011dcb0225c4b33743f791e870e58fed696260580eb582879bdcd3de651",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Foundations.ExtensionFlatBaseChange",
      "source_sha256": "6d11e211730c257c352d112cdb4a77166ace1907de4e7784c17ed82c4080fc75",
      "started_utc": "2026-10-02T05:28:33Z",
      "completed_utc": "2026-10-02T05:29:31Z",
      "seconds": 58.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "48421332b4427d0bc041ba0a2996472f57e0b8949daa8665305a4ffa5fe7697c",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Concrete.SplitTorusBaseChange",
      "source_sha256": "6d0fcf3e471a68a5a4d49e2eaf50e2213ff245ae12fa785f03989c1376549ac4",
      "started_utc": "2026-10-02T05:22:29Z",
      "completed_utc": "2026-10-02T05:32:19Z",
      "seconds": 590.9,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "b8eae827e3b0ad723215cde970ce87f6d6cea7c67e9870b70d7bf2af986f188e",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Concrete.FpqcFiniteGroupTorsor",
      "source_sha256": "894f884c88e3917b469e78adf489aa74d1f9937b9a4994a79e749e817e9f1e31",
      "started_utc": "2026-10-02T05:29:31Z",
      "completed_utc": "2026-10-02T05:33:19Z",
      "seconds": 227.3,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "3689af53acbfe35fcb5077c2d76e72b84ed9d2bccd30083750927c8221bf69bf",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Vasiu.StandardModularPGL2IntegralModel",
      "source_sha256": "867d975994cf3ee2324f6d0d774e27db4f96453763e30dacac4ec526ce3fdbec",
      "started_utc": "2026-10-02T05:32:24Z",
      "completed_utc": "2026-10-02T05:38:03Z",
      "seconds": 338.6,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "fb210b52abafc7f99ccb023f3deb65b7d66fc994b4f10b1ccb8736d01153d1b5",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Concrete.GeometricReductiveFibres",
      "source_sha256": "0cbac6d37bc9f0e76eb7622efb722ffb9cf1bd95a3b1ba5fcdade31e712cac81",
      "started_utc": "2026-10-02T05:33:19Z",
      "completed_utc": "2026-10-02T05:38:37Z",
      "seconds": 317.9,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "599d61624eb85c935757455e0c0e1095bf0da5efe19ab94da63302397aaf40b6",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.VasiuProEtaleCover",
      "source_sha256": "7f2ed7fa7776c6877a8e8325016a71697f18db0ba73cd21e3f1972ef67d147ea",
      "started_utc": "2026-10-02T05:38:37Z",
      "completed_utc": "2026-10-02T05:39:03Z",
      "seconds": 26.6,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "5e9da365a98f61d0212ffd5688b4a755239ca306f14858b66b0bc3d100c78e99",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.ICMBaseChangeCore",
      "source_sha256": "cfd4926e404b195b794ef064bedb5a31aaa00668f31e7e961692b499b6bd5274",
      "started_utc": "2026-10-02T05:39:03Z",
      "completed_utc": "2026-10-02T05:40:34Z",
      "seconds": 90.9,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "bff44b4d902e8bfdf983dee7a3ff5f7609286e818c648518544e4a1d27dff0b1",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Concrete.AdelicLevel",
      "source_sha256": "f93ffb49e9172ac255cded7d3e3f9a333ce55f8549c9e183b12bb664d0f5b582",
      "started_utc": "2026-10-02T05:38:03Z",
      "completed_utc": "2026-10-02T05:41:06Z",
      "seconds": 182.9,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "861a2b0c4f6d61bd98fc6dee20db83e6cf336e6db3b1fb707125adf6b43bf1ac",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Foundations.ExtensionCotangentBaseChange",
      "source_sha256": "2c4a18fdf73f72d6af01bcdf5d9a50bbd70222bb791d39c0e9a80660e2a19c3a",
      "started_utc": "2026-10-02T05:40:39Z",
      "completed_utc": "2026-10-02T05:42:39Z",
      "seconds": 119.5,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "5bc15499b1412d555338f1f06c333a204281420dc1e70347f768d241fbc9423a",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Verified.FppfMorphismDescent",
      "source_sha256": "3385307fd34c7ee028d2318746101eaf8658e7765c827645049fce73e9e1c1cf",
      "started_utc": "2026-10-02T05:41:06Z",
      "completed_utc": "2026-10-02T05:43:19Z",
      "seconds": 132.4,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "a8d4b605ed0ad48a08abd0f9d5f74e0cfe4727e511d6b2b0c03cc42cef38badd",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Concrete.FpqcFiniteEtaleTransition",
      "source_sha256": "fc3f65b41a40c57eb75652c01c8cadc6ab5142600c7a4bb497f3df9dffaa997e",
      "started_utc": "2026-10-02T05:42:39Z",
      "completed_utc": "2026-10-02T05:46:30Z",
      "seconds": 231.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "2d236bb6fa74c84a970e6ca1fc30a4431680cf5e3f1365acf686b1b734291e7c",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Vasiu.StandardModularIntegralModels",
      "source_sha256": "7daa7434c59ccc01488720004e9d953c50d830d382775894a08ec2ce5782897b",
      "started_utc": "2026-10-02T05:43:19Z",
      "completed_utc": "2026-10-02T05:47:02Z",
      "seconds": 223.1,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "4efc864eed60a31265d2e33a82838859422291050ac144f32b6d4267e2bdbadf",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.AllLevelCoverWithEP",
      "source_sha256": "286584304cca08af8672b8d6d7cf0540b4bd4c516a5115b1eca0e44c95341ee6",
      "started_utc": "2026-10-02T05:47:08Z",
      "completed_utc": "2026-10-02T05:48:43Z",
      "seconds": 95.7,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "fa60acebeaaf3be05d8d0d2bd4ed341945d018ee2b3244c4072541a76786956e",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.CorrectedHodgeCoverSourceData",
      "source_sha256": "35ac59ffe969739a7acdf2e3a2c1aeb5c27c2f864cc3d1e76655814ad3f91c08",
      "started_utc": "2026-10-02T05:46:30Z",
      "completed_utc": "2026-10-02T05:49:40Z",
      "seconds": 190.1,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "db7daf93590fa08cc62a3a2ddf16248d5784b4a0880c3ad9d11fa6913c4ea5c5",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.ICMExtensionPropertyBaseChange",
      "source_sha256": "f6dad1406710b8d5f4eadb1f8c2dccfb5f869b7dc56d0bceb74be4351c8bb449",
      "started_utc": "2026-10-02T05:48:43Z",
      "completed_utc": "2026-10-02T05:52:38Z",
      "seconds": 234.5,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "b91d8721428f5aa26d982d562b86a364a082521173d737142275c1d4884ddf01",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Foundations.SmoothFppfDescent",
      "source_sha256": "6c2c7218e59da45dc3c479e6a49fca773366dbecd74538ffa003bffdbd6f0259",
      "started_utc": "2026-10-02T05:49:40Z",
      "completed_utc": "2026-10-02T05:53:34Z",
      "seconds": 233.5,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "84fc14203286effb211fb5d2328c58042f38a278df631c1485b17a4da9b34c12",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Concrete.GlobalFpqcTorsorQuotient",
      "source_sha256": "4e7e85ffc6241b0027d457a84da65fb1511b7d381c30e00d9e167a7d8693e5fe",
      "started_utc": "2026-10-02T05:52:38Z",
      "completed_utc": "2026-10-02T05:56:47Z",
      "seconds": 249.1,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "0733b7fc3ea9b9bc6c158c999cba35f9f5232473c1a28f09140e6e2ebfc22f19",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Vasiu.StandardModularPAdicLevel",
      "source_sha256": "df0543ceb44f968501d1d5336657879aa6af399d56a56161f4b7ec431a06c374",
      "started_utc": "2026-10-02T05:53:34Z",
      "completed_utc": "2026-10-02T05:57:39Z",
      "seconds": 245.2,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "21d63d6f23372a8e14867467e77305afde34f2b1dd45209cc0879473775c66d0",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.CorrectedPreabelianTransferBase",
      "source_sha256": "abd95101d7eea5e92a67070ede829dba97e6911015e7a0a2c3862bf781946bca",
      "started_utc": "2026-10-02T05:57:39Z",
      "completed_utc": "2026-10-02T06:00:38Z",
      "seconds": 178.7,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "6631f22043659ecd6b9c48e0f1da1515fefa57e7557f9fe65f54e3eb26c34317",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.CorrectedPreabelianTransferDataCore",
      "source_sha256": "6059469301d5df9b0df242d5c79803bf03937813bc291ef36a4a344a32c11bfe",
      "started_utc": "2026-10-02T06:00:38Z",
      "completed_utc": "2026-10-02T06:03:03Z",
      "seconds": 145.5,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "159baf5a6ebca0e0d868fc08ca117ded67a854a7b15b07d0704af54f211acb62",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.Va3GaloisBaseSourceModel",
      "source_sha256": "c082b66b2e0fbd5003970765f5905e4441cbbc1978388a2a37b032cafa36d44c",
      "started_utc": "2026-10-02T06:03:03Z",
      "completed_utc": "2026-10-02T06:06:31Z",
      "seconds": 207.9,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "69ca5d4bb98b5086db785d306c53e3b2728040613029bbf08f1f68062c99e17a",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.Va3SourceIntegralComponentCore",
      "source_sha256": "b548816a9337e28b04cc98bfd92e70673600d9317df6fe0783109b3db46930c2",
      "started_utc": "2026-10-02T06:06:31Z",
      "completed_utc": "2026-10-02T06:08:44Z",
      "seconds": 133.4,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "157e95c3c01921560467e36e8733007caffe8906e03b6f901ef9f59c5c691efd",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.Va3GaloisComponentDescentCore",
      "source_sha256": "71f9552aea0e2476547b3710ae49a2ebc62d4424ef56a11a7bc6834683a142d8",
      "started_utc": "2026-10-02T06:08:51Z",
      "completed_utc": "2026-10-02T06:12:22Z",
      "seconds": 211.3,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "41923d4806945d3efcca34079dd94d0081c1001e31f99e5f44b167ce9c30f0ca",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.CorrectedPreabelianTransferSourceData",
      "source_sha256": "e629c86999614ba2dde0a4c6e3c1a6167d1f44ef9d8b0544fe92aa82b54d2dce",
      "started_utc": "2026-10-02T06:12:22Z",
      "completed_utc": "2026-10-02T06:14:30Z",
      "seconds": 128.0,
      "exit_code": 0,
      "emitted": true,
      "import_cache_used": true,
      "olean_sha256": "e3315d381ec47651a4603cf54d1a335ee9cb875c431a3c205981aef5711f2c0e",
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    },
    {
      "module": "RequestProject.Conditional.Va3ComponentNormalization",
      "source_sha256": "bed74a9602f668d0c10e279b71ee6c5fd1a5cf5f3e573f588a6da39e373319b7",
      "started_utc": "2026-10-02T06:14:30Z",
      "completed_utc": "2026-10-02T06:17:06Z",
      "seconds": 155.8,
      "exit_code": 0,
      "emitted": false,
      "import_cache_used": true,
      "import_cache_manifest_sha256": "1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199"
    }
  ]
}
```
