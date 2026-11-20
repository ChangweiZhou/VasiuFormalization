import RequestProject.External.FLT.Artin.CompatPlaces
import RequestProject.External.FLT.Artin.Definitions.Def_NumberField_IdeleBox
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Artin.P2M.Sol.S_NumberField_AdeleRing_relIndex_ideleBox_unitIdelesOutside

/-
Ported from Anthropic's `fermats-last-theorem` repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2` (Lean 4.33.1 / Mathlib v4.33),
file `Theorems/Thm_NumberField_AdeleRing_relIndex_ideleBox_unitIdelesOutside.lean` (source SHA-256 `2f3f3afce6a2f97a2c1730c21b144e79ebfe111d63cfd845ea49ba147be2e1db`).
Apache-2.0; see `LICENSE`, `NOTICE` and `ATTRIBUTION.md` in this directory.
Changes: module import paths were rewritten under `RequestProject.External.FLT.Artin`, and
the named Mathlib imports were replaced by `Compat` (which imports all of Mathlib v4.28);
any further Mathlib v4.33 -> v4.28 adaptations are marked `-- PORT:` below.
-/
set_option autoImplicit false
theorem NumberField.AdeleRing.relIndex_ideleBox_unitIdelesOutside
    (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [NumberField K] [Algebra R K]
    [IsFractionRing R K] (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (H : (v : IsDedekindDomain.HeightOneSpectrum R) → Subgroup (v.adicCompletion K)ˣ)
    (Hinf : (w : NumberField.InfinitePlace K) → Subgroup (w.Completion)ˣ) :
    (NumberField.AdeleRing.ideleBox R K (↑S) H Hinf).relIndex (NumberField.AdeleRing.unitIdelesOutside R K (↑S))
      = (∏ v ∈ S, (H v).index) * ∏ w : NumberField.InfinitePlace K, (Hinf w).index := by p2m_exact_reverting @_root_.P2MW.S_NumberField_AdeleRing_relIndex_ideleBox_unitIdelesOutside.solution
