import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_DedekindDomain_Completion_BaseChange
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_M4aHerbrand_valuation_norm_adicCompletion_eq_pow_inertiaDeg

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_M4aHerbrand_valuation_norm_adicCompletion_eq_pow_inertiaDeg.lean` (source SHA-256 `11c2e9795436723d2fbef01e30df5db4f966a62067883495e07ef5b805a05fcc`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
open NumberField IsDedekindDomain

theorem M4aHerbrand.valuation_norm_adicCompletion_eq_pow_inertiaDeg
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (v : HeightOneSpectrum (𝓞 K)) (w : v.Extension (𝓞 L)) (y : w.1.adicCompletion L) :
    Valued.v (Algebra.norm (v.adicCompletion K) y) =
      Valued.v y ^ Ideal.inertiaDeg' v.asIdeal w.1.asIdeal := by p2m_exact_reverting @_root_.P2MW.S_M4aHerbrand_valuation_norm_adicCompletion_eq_pow_inertiaDeg.solution
