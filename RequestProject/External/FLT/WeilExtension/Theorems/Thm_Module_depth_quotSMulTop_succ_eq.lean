/-
Adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file `Theorems/Thm_Module_depth_quotSMulTop_succ_eq.lean`, under Apache-2.0
(Copyright 2026 Anthropic, PBC). See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: imports are rooted inside this standalone repository; already-ported donor
dependencies are imported from their existing Vasiu copies; environment-tweaking
`attribute [-instance]/[-simp]` lines for declarations absent here are dropped;
compatibility adjustments target Lean/Mathlib 4.28.0.
-/
import Mathlib
import RequestProject.External.FLT.WeilExtension.Compat
import RequestProject.External.FLT.WeilExtension.Definitions.Def_Patching_SystemTypes
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.WeilExtension.P2M.Sol.S_Module_depth_quotSMulTop_succ_eq

open IsLocalRing RingTheory
theorem Module.depth_quotSMulTop_succ_eq
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    {x : R} (hx : x ∈ maximalIdeal R) (hxreg : IsSMulRegular M x) :
    Module.depth R (QuotSMulTop x M) + 1 = Module.depth R M := by p2m_exact_reverting @_root_.P2MW.S_Module_depth_quotSMulTop_succ_eq.solution
