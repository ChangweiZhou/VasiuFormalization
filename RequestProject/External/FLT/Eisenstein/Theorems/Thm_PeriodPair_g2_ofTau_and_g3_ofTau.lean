/-
Adapted from Anthropic's `fermats-last-theorem` repository at commit
`aa2d8b34692b16c70f699536de0d8e75b9a3e9ef`, file
`Theorems/Thm_PeriodPair_g2_ofTau_and_g3_ofTau.lean`
(source SHA-256 `ca43f65889eceff9f1d4fe9358ed55b70b6869ae308804720660f870110d818a`).
Apache-2.0.  Imports were localized, and the later `E₄`/`E₆` aliases were
expanded to `ModularForm.E` on the pinned Lean 4.28/Mathlib API.
-/

import Mathlib
import RequestProject.External.FLT.PeriodPairUniformizationDefinitions
import RequestProject.External.FLT.P2MUtil
import RequestProject.External.FLT.Eisenstein.P2M.Sol.S_PeriodPair_g2_ofTau_and_g3_ofTau

set_option autoImplicit false

theorem PeriodPair.g2_ofTau_and_g3_ofTau (τ : UpperHalfPlane) :
    (PeriodPair.ofTau τ).g₂ =
        120 * riemannZeta 4 * ModularForm.E (by norm_num : 3 ≤ 4) τ ∧
      (PeriodPair.ofTau τ).g₃ =
        280 * riemannZeta 6 * ModularForm.E (by norm_num : 3 ≤ 6) τ := by
  p2m_exact_reverting @_root_.P2MW.S_PeriodPair_g2_ofTau_and_g3_ofTau.solution
