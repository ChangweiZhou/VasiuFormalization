/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in RequestProject/Reuse/Anthropic/LICENSE.
Authors: Christian Merten
Extracted from Mathlib at db584cd6d46c92f209a44c0f1c829460d327499d.
Modified 2026-10-09 for the Lean 4.28 dependency boundary: retain only rank,
base-change, and isomorphism compatibility required by the divisor product.
Modified 2026-12-23 for the Mathlib v4.31.0 upgrade: Mathlib now ships every
public declaration of this file in `Mathlib.AlgebraicGeometry.Morphisms.FlatRank`
with the same statements (`Scheme.Hom.finrank` and its seven lemmas). A second
copy makes any module that also imports all of Mathlib fail, so this file now
only re-exports Mathlib's. The helper `anthropic_isPullback_iterated` had no
users outside this file and is dropped with the copy.
-/
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import RequestProject.Reuse.AnthropicRingFlatRank
import RequestProject.Reuse.AnthropicAffineCompat
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.PullbackCarrier
