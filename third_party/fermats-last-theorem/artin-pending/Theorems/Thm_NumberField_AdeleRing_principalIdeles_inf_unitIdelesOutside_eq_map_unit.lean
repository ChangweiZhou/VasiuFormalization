import RequestProject.External.FLT.Artin.Compat
import RequestProject.External.FLT.Artin.Definitions.Def_M4aHerbrand_IdeleClassVocab
import RequestProject.External.FLT.Artin.Definitions.Def_IsDedekindDomain_FiniteUnitIdelesOutside
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_NumberField_AdeleRing_principalIdeles_inf_unitIdelesOutside_eq_map_unit

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_NumberField_AdeleRing_principalIdeles_inf_unitIdelesOutside_eq_map_unit.lean` (source SHA-256 `5d05c89a27f83e7c7d5d816f4bb326d4dc0c1726b80d6b4418ae30dd3233b62d`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
theorem NumberField.AdeleRing.principalIdeles_inf_unitIdelesOutside_eq_map_unit
    (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (S : Set (IsDedekindDomain.HeightOneSpectrum R)) :
    M4aHerbrand.principalIdeles R K ⊓ NumberField.AdeleRing.unitIdelesOutside R K S
      = (S.unit K).map (Units.map (algebraMap K (NumberField.AdeleRing R K) :
          K →* NumberField.AdeleRing R K)) := by p2m_exact_reverting @_root_.P2MW.S_NumberField_AdeleRing_principalIdeles_inf_unitIdelesOutside_eq_map_unit.solution
