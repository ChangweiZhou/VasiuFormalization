# Iteration 5 recovery checkpoint — 2026-10-01

## Current fresh verification

As of 2026-10-01T22:57:02Z, the restored environment has checked **20/129 required project
prerequisites**, **1/2 helper modules**, and **0/3 integration modules**. There are
no failed checks. These counts are fresh post-reset results, separate from the historical
90/129 count below.

The fresh helper pass is `FlatFpqcDescent`. The action helper's fresh check, all integration
checks, and fresh public axiom-closure probes are still pending. Two compiler workers now
prioritize the longest remaining dependency chains. Previously completed matching artifacts
are retained, and checked objects/receipts are backed up privately in small batches.

Lean 4.28.0 and all pinned package revisions were verified before rebuilding. The exact
source hashes are recorded below; the scoped receipt manifest records compiler exit codes,
source hashes, output hashes and actual check times. No global build or semantic audit ran.
This is verification progress, not a mathematical gate closure; **0/17 remains unchanged**.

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
They remain pending. The pending integration is included now because the user requested
regular GitHub checkpoints after the runtime loss. No source proof was replaced by an axiom,
`sorry`, `admit`, `unsafe` implementation, or additional conclusion-shaped assumption.

## Next verification and mathematical frontier

Restore the pinned runtime and only the named imports required by those three modules;
then check the actual integration and its public axiom closures. Preserve source and
verification checkpoints as work proceeds. No global audit/report or R6/R7 build is authorized
by this recovery.

The legacy component smoothness field, remaining finite-type/normalization uses, all-level
ambient translations, compact quotient geometry, and output-side correction remain open.
S2, K-CERT, M1 and Target M remain open; roadmap count stays **0/17**.

## Scoped fresh-check receipts

```json
{
  "as_of_utc": "2026-10-01T22:57:02Z",
  "scope": "Only the required import cone of Va3GaloisComponentDescentCore, CorrectedPreabelianTransferSourceData and Va3ComponentNormalization",
  "lean": "4.28.0",
  "mathlib": "8f9d9cff6bd728b17a24e163c9402775d9e6a365",
  "command_template": "lake env lean -j1 -o <scoped output.olean> <module.lean>",
  "counts": {
    "named_prerequisites": {
      "pending": 107,
      "running": 2,
      "passed": 20,
      "failed": 0,
      "blocked": 0
    },
    "helpers": {
      "pending": 1,
      "running": 0,
      "passed": 1,
      "failed": 0,
      "blocked": 0
    },
    "integration": {
      "pending": 3,
      "running": 0,
      "passed": 0,
      "failed": 0,
      "blocked": 0
    }
  },
  "receipts": [
    {
      "module": "RequestProject.Conditional.HodgeCoverTheory",
      "source_sha256": "50dec973597edb3349a45f96adda7998c1f74792c60bdc1d15ac6a936acb6976",
      "olean_sha256": "5425c069ceb74078e93d76812a16cc54121ab6d108eae328721c771153f35485",
      "started_utc": "2026-10-01T22:16:44Z",
      "completed_utc": "2026-10-01T22:24:10Z",
      "seconds": 446.1,
      "exit_code": 0
    },
    {
      "module": "RequestProject.Concrete.GoodLattice",
      "source_sha256": "1d39746401d5492d4c8fe1c265bed674b251f6fc0e27f4a2868a87f59f9d93c2",
      "olean_sha256": "8de8be38aa9eaad1c587045f343da13d565f018ff0c451555e12e83c7e0e51f7",
      "started_utc": "2026-10-01T22:12:18Z",
      "completed_utc": "2026-10-01T22:16:44Z",
      "seconds": 265.8,
      "exit_code": 0
    },
    {
      "module": "RequestProject.Concrete.LocalizedIntegers",
      "source_sha256": "1c90c858d3d31911887e673ab9359ae78df35d9591e51f9936d45b7a5775e5b1",
      "olean_sha256": "1b40f774518f8a40209973ece03fd4b8995b6da023fc8929b888edd6e8c21a22",
      "started_utc": "2026-10-01T22:00:23Z",
      "completed_utc": "2026-10-01T22:03:46Z",
      "seconds": 203.5,
      "exit_code": 0
    },
    {
      "module": "RequestProject.Concrete.SymplecticSimilitude",
      "source_sha256": "1f3b29cd1b511feb55c8173810d3fef29ced7198557f39df4124ee271427fa06",
      "olean_sha256": "ca10b2ef65ab3e2f4312051ed3048e7996425ea6c59c2799065bde1fa37973fa",
      "started_utc": "2026-10-01T22:00:42Z",
      "completed_utc": "2026-10-01T22:03:46Z",
      "seconds": 184.2,
      "exit_code": 0
    },
    {
      "module": "RequestProject.Concrete.PerfectAlternating",
      "source_sha256": "c418f5d8e8a6088cdb7c018c4d59b6a3eeb48e62deef91d18f4527aa927a9703",
      "olean_sha256": "39927302223019fddf22ae3683fc70dd7bcaf39479b1b3d4a0a0933abac521dc",
      "started_utc": "2026-10-01T22:08:03Z",
      "completed_utc": "2026-10-01T22:12:18Z",
      "seconds": 255.2,
      "exit_code": 0
    },
    {
      "module": "RequestProject.Concrete.AlternatingPairing",
      "source_sha256": "c2146292ae6c11d30ded93c6a2d13fc85c2c7ccf30f3e14d5c98d21f340049d0",
      "olean_sha256": "1cbcdae813aca1a9713feb47351fc2e26075f6c9c815f010efae524c6e14f35c",
      "started_utc": "2026-10-01T22:03:46Z",
      "completed_utc": "2026-10-01T22:08:03Z",
      "seconds": 256.7,
      "exit_code": 0
    },
    {
      "module": "RequestProject.Concrete.ReflexNumberField",
      "source_sha256": "c6cf56d205dbc430a70a3a86c84801975b8f1788646a38217c7bcf60d4bc3e7d",
      "olean_sha256": "461e0648d849d43eb3f8b527008da6c5fed3eb1aadc9a4c3b7326bb6feeb605f",
      "started_utc": "2026-10-01T22:03:46Z",
      "completed_utc": "2026-10-01T22:08:04Z",
      "seconds": 257.9,
      "exit_code": 0
    },
    {
      "module": "RequestProject.Concrete.TotallyRealSourceField",
      "source_sha256": "c082cfb6f1590a1f59d84df18c0f43326612f5b2fdcfa9cd8040f85c0f4b5d56",
      "olean_sha256": "99a3bd0fa53e91601b5baf5698ce3f097568acfac53f9a06a6242352d3619451",
      "started_utc": "2026-10-01T22:08:05Z",
      "completed_utc": "2026-10-01T22:12:17Z",
      "seconds": 252.5,
      "exit_code": 0
    },
    {
      "module": "RequestProject.Concrete.AffineGroupBaseChange",
      "source_sha256": "81fbb36eb8894f55dd48e9b3282c817a7fb95f1de4456057166be18a344cd1de",
      "olean_sha256": "89ae53382466314e03e9def8a7250e7efbaff1108768f25cbf427e8319e77d79",
      "started_utc": "2026-10-01T22:35:02Z",
      "completed_utc": "2026-10-01T22:47:08Z",
      "seconds": 725.7,
      "exit_code": 0
    },
    {
      "module": "RequestProject.Concrete.AffineClosedSubgroup",
      "source_sha256": "316042cb36869643a52966d24bb4e9e9742058c30c46ecd354552073866cd263",
      "olean_sha256": "58ab8cf02a162acd89027e07b160ebf8ca569cc093f3fb725a6bd6bfac859447",
      "started_utc": "2026-10-01T22:29:26Z",
      "completed_utc": "2026-10-01T22:35:01Z",
      "seconds": 334.8,
      "exit_code": 0
    },
    {
      "module": "RequestProject.Concrete.HopfIdeal",
      "source_sha256": "322679f3471bc3181a13a9f1d28777cd5ecc9df6b21dd9fcbcfc8efebd95d152",
      "olean_sha256": "b3bf6a9215251b68eed145751e4e2fea183dabcb454372a762b0afbea330ec38",
      "started_utc": "2026-10-01T22:23:52Z",
      "completed_utc": "2026-10-01T22:29:26Z",
      "seconds": 334.5,
      "exit_code": 0
    },
    {
      "module": "RequestProject.Concrete.AffineGroupPoints",
      "source_sha256": "11940151d200c0c0097e49cc047ce39bc7dded0fd7360eb01a42c68f52f244fc",
      "olean_sha256": "a7cf997157dd8bc1dc822316fc26c42b8feb563ab7562c2e03706e089e83ecf2",
      "started_utc": "2026-10-01T22:16:21Z",
      "completed_utc": "2026-10-01T22:23:51Z",
      "seconds": 450.2,
      "exit_code": 0
    },
    {
      "module": "RequestProject.Concrete.AffineGroupHopf",
      "source_sha256": "30b722079879dbeb377fcb611b5cf016643e0f4db23208fcdbc51a4953363302",
      "olean_sha256": "c0acae1bf3eda98f39673824e8653a76ec04ed35119e2d3cf95d2129f0c5fa3c",
      "started_utc": "2026-10-01T22:12:17Z",
      "completed_utc": "2026-10-01T22:16:21Z",
      "seconds": 243.9,
      "exit_code": 0
    },
    {
      "module": "RequestProject.Concrete.LaurentPowerMap",
      "source_sha256": "acadda30ef41b09fd0e4e15426a977f90cf7ea199c8fe882607a9fc2639cac6d",
      "olean_sha256": "8e0f20492c463bde159589ae99d423ac92d2eae78749595528e3fab7449cef34",
      "started_utc": "2026-10-01T22:24:10Z",
      "completed_utc": "2026-10-01T22:28:19Z",
      "seconds": 249.1,
      "exit_code": 0
    },
    {
      "module": "RequestProject.Concrete.AffineGroupDirectProduct",
      "source_sha256": "dcf70a2d99a847d29a65a8f28590f23f27c129bb61c09cd543443be986d1186a",
      "olean_sha256": "71b5c6e3d228bc4c1cf537658978a52eb51b5c297690f4e89e85e88cd8332dba",
      "started_utc": "2026-10-01T22:41:06Z",
      "completed_utc": "2026-10-01T22:48:51Z",
      "seconds": 465.4,
      "exit_code": 0
    },
    {
      "module": "RequestProject.Concrete.AffineGroupSchemeMaps",
      "source_sha256": "f90d83e066143950cd30a08188955c6090ab835d45dcc77988b2973365438571",
      "olean_sha256": "9e121df50ed499ece8d8f8243c7f4dfce16329255dde95b3a7d34715746089b7",
      "started_utc": "2026-10-01T22:34:08Z",
      "completed_utc": "2026-10-01T22:41:06Z",
      "seconds": 417.9,
      "exit_code": 0
    },
    {
      "module": "RequestProject.Concrete.AffineGroupProduct",
      "source_sha256": "6be56860c1e41d01ab2e7a0a312330948f828c214da7ad74eeeba605442cc414",
      "olean_sha256": "3e50087203a42d85d9127061e2f0767fcabb86082d6d3ed94427ae42abbd302a",
      "started_utc": "2026-10-01T22:28:19Z",
      "completed_utc": "2026-10-01T22:34:08Z",
      "seconds": 348.7,
      "exit_code": 0
    },
    {
      "module": "RequestProject.Concrete.GeneralLinearCoordinate",
      "source_sha256": "7fff0d2d2a7a4c895f2a29a62260819453662514bd73936bb83b698d84e19d70",
      "olean_sha256": "7b458639a66c4916e85465024b508b1cf0a52214c10955e93723281835b72c6a",
      "started_utc": "2026-10-01T22:49:20Z",
      "completed_utc": "2026-10-01T22:56:17Z",
      "seconds": 416.9,
      "exit_code": 0
    },
    {
      "module": "RequestProject.Verified.TruncatedExponential",
      "source_sha256": "e5b0a46fbe4c969d696b9c96c6719220044274d9a9fa06dd4a85c613298ec67c",
      "olean_sha256": "a7850ac5267bd76837bc6f0d86e96fe5abe04c233b0eb516896518f264781f01",
      "started_utc": "2026-10-01T22:49:39Z",
      "completed_utc": "2026-10-01T22:50:26Z",
      "seconds": 47.1,
      "exit_code": 0
    },
    {
      "module": "RequestProject.Verified.FactorialUnitBinomial",
      "source_sha256": "0e7b1b9cea88ff9fb3eda975423f7cd38695ba1af7f53e4847b675250fb0d618",
      "olean_sha256": "944868b90aca135157636db9b84d25215d8f2ebc8b1577054aa4a0f91b23fe87",
      "started_utc": "2026-10-01T22:49:20Z",
      "completed_utc": "2026-10-01T22:49:39Z",
      "seconds": 19.2,
      "exit_code": 0
    },
    {
      "module": "RequestProject.Foundations.FlatFpqcDescent",
      "source_sha256": "b2b0dc49887ff4b6e60d299211b2e6a87d79bc2ae4672581bd83db07caa74776",
      "olean_sha256": "befa5d13f749ac3206ad923f9f84836d9adfb4b861cd59d283595602f5d9365c",
      "started_utc": "2026-10-01T22:00:23Z",
      "completed_utc": "2026-10-01T22:00:42Z",
      "seconds": 19.2,
      "exit_code": 0
    }
  ]
}
```
