import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_M4aHerbrand_IdeleClassVocab
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_M4aHerbrand_subsingleton_ideleGaloisDescent

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_M4aHerbrand_subsingleton_ideleGaloisDescent.lean` (source SHA-256 `954a042a5d328b1238a6bd7d5ab106f67e4ee2ae5ba3e479cba80302851ed353`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false

theorem M4aHerbrand.subsingleton_ideleGaloisDescent
    (R E F : Type*) [CommRing R] [IsDedekindDomain R] [Field E] [Field F]
    [Algebra R F] [IsFractionRing R F] [Algebra E F] :
    Subsingleton (M4aHerbrand.IdeleGaloisDescent R E F) := by p2m_exact_reverting @_root_.P2MW.S_M4aHerbrand_subsingleton_ideleGaloisDescent.solution
