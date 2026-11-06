# M1909 publication scope

The M1909 export binds 4,361 accepted Lean modules to source checkpoint
1091 and cache index 792. The source bytes in this checkout match the export
manifest. In `ACCEPTED_MODULES.json`, remove the export's `source/` prefix
to resolve paths in this repository. The 12 pinned dependency source hashes
are recorded separately. The existing Lake project supplies the toolchain
and dependency configuration.

The milestone receipts and focused check logs for M1835–M1909 are under
`verification/restart5/`. They preserve the recorded verification history,
including historical status text and failed attempts where present. The
publication check verified source and receipt hashes. It did not run Lean
again. See the [M1909 milestone](../restart5/MILESTONE1909.md) for its scope.

Original download SHA-256
`7ba63c1160577f6376b4acd119c6c067a296b938d8ad0a2348757436b9c726e9`.
