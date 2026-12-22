/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
Modified 2026-12-22 (Mathlib v4.31.0 upgrade): this file was a backport of
`Mathlib.RingTheory.Extension.Cotangent.BaseChange`, which Mathlib now ships with the same
declarations (`Algebra.Extension.tensorCotangentSpace`, `tensorCotangentOfFlat`,
`tensorToH1Cotangent`, `tensorH1CotangentOfFlat`, `Algebra.tensorH1CotangentOfFlat`).
The backported copies are removed; this module now re-exports Mathlib's file.
The old local name `flatTensorCotangentSpace` is kept as an alias. The three local support
backports it used to import stay as separate modules but are no longer imported here.
-/

import Mathlib.RingTheory.Extension.Cotangent.BaseChange
import Mathlib.Algebra.FiveLemma
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.Tactic.Convert

namespace Algebra.Extension

/-- Old local name for `Algebra.Extension.tensorCotangentSpace`. -/
noncomputable abbrev flatTensorCotangentSpace {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (P : Extension.{u} R S) (T : Type*) [CommRing T] [Algebra R T] :=
  P.tensorCotangentSpace T

end Algebra.Extension
