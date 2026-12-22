/-
Compatibility layer for the Weil-pairing closure ported from Anthropic's
`fermats-last-theorem`, commit `6e837e75355538c7f80bab5b956861e86c4eacc2` (Apache-2.0,
Copyright 2026 Anthropic, PBC; see `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`).

The donor is built against Mathlib v4.33; this project pins Mathlib v4.28.  This file supplies,
under the newer Mathlib names, the few declarations and notations the ported closure uses that
the pinned Mathlib does not have.  Each is defined or proved here from the pinned API and is
definitionally the pinned object (e.g. `W⁄K` is `(W.baseChange K).toAffine`).
-/
import Mathlib

set_option autoImplicit false

namespace WeierstrassCurve.Affine

variable {R : Type*} [CommRing R]

/-- Newer-Mathlib notation `W⁄S` for `WeierstrassCurve.Affine.baseChange W S`. -/
scoped notation:max W:max "⁄" S:max => baseChange W S

end WeierstrassCurve.Affine

namespace IsDedekindDomain.HeightOneSpectrum

open WithZero

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

end IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain.HeightOneSpectrum

variable {R S : Type*} [CommRing R] [CommRing S]

end IsDedekindDomain.HeightOneSpectrum

-- Newer Mathlib derives `DecidableEq` for affine points; the pinned Mathlib does not.
deriving instance DecidableEq for WeierstrassCurve.Affine.Point
