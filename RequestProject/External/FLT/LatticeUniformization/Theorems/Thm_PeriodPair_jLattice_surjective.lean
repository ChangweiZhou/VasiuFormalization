/-
Statement adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file
`Theorems/Thm_PeriodPair_jLattice_surjective.lean`, under Apache-2.0
(Copyright 2026 Anthropic, PBC). See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: the donor proof module (`P2M/Sol/S_PeriodPair_jLattice_surjective`, 1054 lines,
plus its discriminant dependency) is not copied.  The statement `PeriodPair.JSurjective`
(already ported in `PeriodPairUniformizationDefinitions`) is discharged by this repository's
own open/closed-map proof `VasiuICM.LatticeJSurjectivity.jTau_surjective` together with
`VasiuICM.StandardModularLatticeDiscriminant.lattice_delta_ne_zero`.
-/
import RequestProject.External.FLT.PeriodPairUniformizationDefinitions
import RequestProject.Vasiu.LatticeJSurjectivity

set_option autoImplicit false

/-- Every complex number is the `j`-invariant `1728 g₂³ / (g₂³ - 27 g₃²)` of a complex
period lattice with nonzero discriminant. -/
theorem PeriodPair.jLattice_surjective : PeriodPair.JSurjective := by
  intro c
  obtain ⟨τ, hτ⟩ := VasiuICM.LatticeJSurjectivity.jTau_surjective c
  refine ⟨VasiuICM.EisensteinTauLattice.tauPair τ,
    VasiuICM.StandardModularLatticeDiscriminant.lattice_delta_ne_zero _, ?_⟩
  rw [← hτ, VasiuICM.LatticeJSurjectivity.jTau_eq]
  rfl
