# Constructed smoothening and smooth model families

The actual geometric defect-decrease construction, its terminating smoothening induction, and finite smooth-model-family assembly are now proved.

For a finite-type quasi-compact model over a DVR with smooth generic fibre, the construction yields a smooth quasi-compact modification with the same generic fibre and lifts every point over every index-one DVR extension. Applying this to a finite separated model family preserves the property of catching all index-one points and yields a finite family of smooth separated models.

The original universal-curve application is saved but not yet compiled: it needs the additional previously published curve/group-law import artifacts. Its bounded-model-family input is already accepted. The generic smoothening theorems introduce no extra frame, smooth-model, or extension assumption.

Neron group-law assembly and mapping property, good reduction, extension of the full marking, and the healthy-regular end-to-end extension theorem remain open. The finite-level extension-property counterexample is preserved.

All three included proof producers passed ordinary Lean 4.28 compilation under the existing one-thread, 6500 MB, 180-second-per-file bounds. Exact source hashes, successful logs and pinned Apache-licensed provenance are included. Their accepted dependencies were reused; no separate audit jobs were run.
