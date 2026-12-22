/-
Copyright (c) 2025 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang

The of_hom_ext proof is extracted from Mathlib v4.33.0, commit
  db584cd6d46c92f209a44c0f1c829460d327499d,
  Mathlib/AlgebraicGeometry/Morphisms/FormallyUnramified.lean.
The local quasi-finiteness proof is adapted from Anthropic, PBC (2026),
  anthropics/fermats-last-theorem, commit
  6e837e75355538c7f80bab5b956861e86c4eacc2,
  P2M/Sol/S_AlgebraicGeometry_LocallyQuasiFinite_of_formallyUnramified_of_locallyOfFiniteType.lean.
Modified 2026-10-09: extracted only these two missing scheme-level results;
removed donor P2M packaging. See RequestProject/Reuse/Anthropic/{LICENSE,NOTICE,UPSTREAM_ATTRIBUTION.md}.
-/
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.Unramified.LocalStructure

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace AlgebraicGeometry
namespace FormallyUnramified
variable {X Y : Scheme.{u}}

end FormallyUnramified

theorem LocallyQuasiFinite.of_formallyUnramified_of_locallyOfFiniteType
    {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y)
    [AlgebraicGeometry.FormallyUnramified f] [AlgebraicGeometry.LocallyOfFiniteType f] :
    AlgebraicGeometry.LocallyQuasiFinite f := by
  rw [locallyQuasiFinite_iff]
  intro U hU V hV e
  have hu : (f.appLE U V e).hom.FormallyUnramified := f.formallyUnramified_appLE hU hV e
  have hft : (f.appLE U V e).hom.FiniteType := f.finiteType_appLE hU hV e
  algebraize [(f.appLE U V e).hom]
  exact inferInstanceAs (Algebra.QuasiFinite Γ(Y, U) Γ(X, V))

end AlgebraicGeometry

