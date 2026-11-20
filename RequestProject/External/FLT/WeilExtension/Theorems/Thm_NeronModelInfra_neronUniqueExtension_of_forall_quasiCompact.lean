/-
Adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file `Theorems/Thm_NeronModelInfra_neronUniqueExtension_of_forall_quasiCompact.lean`, under Apache-2.0
(Copyright 2026 Anthropic, PBC). See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: imports are rooted inside this standalone repository; already-ported donor
dependencies are imported from their existing Vasiu copies; environment-tweaking
`attribute [-instance]/[-simp]` lines for declarations absent here are dropped;
compatibility adjustments target Lean/Mathlib 4.28.0.
-/
import Mathlib
import RequestProject.External.FLT.WeilExtension.Compat
import RequestProject.External.FLT.WeilExtension.Definitions.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.WeilExtension.P2M.Sol.S_NeronModelInfra_neronUniqueExtension_of_forall_quasiCompact

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

theorem NeronModelInfra.neronUniqueExtension_of_forall_quasiCompact
    (R : Type u) [CommRing R] [IsDomain R] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsSeparated f]
    (h : ∀ (T : Scheme.{u}) (t : T ⟶ Spec (CommRingCat.of R)), Smooth t → QuasiCompact t →
      Function.Bijective (genericFibreRestrict R K f t)) :
    NeronUniqueExtension R K f := by p2m_exact_reverting @_root_.P2MW.S_NeronModelInfra_neronUniqueExtension_of_forall_quasiCompact.solution
