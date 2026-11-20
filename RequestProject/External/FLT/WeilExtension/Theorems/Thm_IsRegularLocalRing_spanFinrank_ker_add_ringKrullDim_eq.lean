/-
Adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file `Theorems/Thm_IsRegularLocalRing_spanFinrank_ker_add_ringKrullDim_eq.lean`, under Apache-2.0
(Copyright 2026 Anthropic, PBC). See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: imports are rooted inside this standalone repository; already-ported donor
dependencies are imported from their existing Vasiu copies; environment-tweaking
`attribute [-instance]/[-simp]` lines for declarations absent here are dropped;
compatibility adjustments target Lean/Mathlib 4.28.0.
-/
import Mathlib
import RequestProject.External.FLT.WeilExtension.Compat
import RequestProject.External.FLT.SmoothRegular.Base
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.WeilExtension.P2M.Sol.S_IsRegularLocalRing_spanFinrank_ker_add_ringKrullDim_eq

open IsLocalRing

theorem IsRegularLocalRing.spanFinrank_ker_add_ringKrullDim_eq
    {A B : Type*} [CommRing A] [CommRing B] [IsRegularLocalRing A] [IsRegularLocalRing B]
    (f : A →+* B) (hf : Function.Surjective f) :
    ((RingHom.ker f).spanFinrank : WithBot ℕ∞) + ringKrullDim B = ringKrullDim A := by p2m_exact_reverting @_root_.P2MW.S_IsRegularLocalRing_spanFinrank_ker_add_ringKrullDim_eq.solution
