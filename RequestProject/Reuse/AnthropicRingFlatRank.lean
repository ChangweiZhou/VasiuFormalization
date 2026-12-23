/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in RequestProject/Reuse/Anthropic/LICENSE.
Authors: Christian Merten
Extracted from Mathlib at db584cd6d46c92f209a44c0f1c829460d327499d.
Modified 2026-10-09 for the Lean 4.28 dependency boundary: retain only rank,
base-change, and isomorphism compatibility required by the divisor product.
Modified 2026-12-23 for the Mathlib v4.31.0 upgrade: Mathlib now ships every
declaration of this file in `Mathlib.RingTheory.Flat.Rank` (same statements;
`RingHom.finrank_comp_right_of_bijective` is there universe-polymorphic in
`R S T` separately, which generalises the single-universe copy kept here
before). Keeping a second copy makes any module that imports both this file
and all of Mathlib fail, so this file now only re-exports Mathlib's.
-/
import Mathlib.RingTheory.Flat.Rank
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Algebra.Category.Ring.Constructions
