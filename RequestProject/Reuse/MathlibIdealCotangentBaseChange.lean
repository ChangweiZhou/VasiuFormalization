/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
Selected from pinned Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.
Modified 2026-10-09: supply the small quotient-inclusion and equality-transfer
helpers absent in Lean 4.28 Mathlib; remove newer elaborator options.
Modified 2026-12-23 for the Mathlib v4.31.0 upgrade: Mathlib now ships all six
declarations of this file in `Mathlib.RingTheory.Ideal.CotangentBaseChange`
with the same statements, so this file only re-exports Mathlib's.
-/
import Mathlib.RingTheory.Ideal.CotangentBaseChange
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.TensorProduct.Quotient
