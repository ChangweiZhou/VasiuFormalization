import RequestProject.Reuse.PrimeHeightCompat
/-
Further compatibility lemmas for the Weil-extension closure ported from Anthropic's
`fermats-last-theorem`, commit `6e837e75355538c7f80bab5b956861e86c4eacc2` (Apache-2.0,
Copyright 2026 Anthropic, PBC; see `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`).

Newer-Mathlib (v4.33) names used by the closure, proved here from the pinned Mathlib (v4.28).
Kept separate from `Compat` so that adding them does not rebuild the depth files.
-/
import Mathlib

set_option autoImplicit false

section Height

variable {R : Type*} [CommRing R]

end Height
