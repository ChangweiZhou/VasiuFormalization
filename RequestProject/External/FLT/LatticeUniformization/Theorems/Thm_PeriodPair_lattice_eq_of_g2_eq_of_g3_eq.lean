/-
Statement adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file
`Theorems/Thm_PeriodPair_lattice_eq_of_g2_eq_of_g3_eq.lean`, under Apache-2.0
(Copyright 2026 Anthropic, PBC). See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: the donor proof module (`P2M/Sol/S_PeriodPair_lattice_eq_of_g2_eq_of_g3_eq`,
234 lines) is not copied; the statement is discharged by this repository's own
`VasiuICM.PeriodLatticeRigidity.lattice_eq_of_invariants_eq`, which proves the same fact.
-/
import RequestProject.Vasiu.PeriodLatticeRigidity

set_option autoImplicit false

/-- Two complex period lattices with the same Weierstrass invariants `g₂`, `g₃` are equal. -/
theorem PeriodPair.lattice_eq_of_g2_eq_of_g3_eq (L L' : PeriodPair)
    (h₂ : L.g₂ = L'.g₂) (h₃ : L.g₃ = L'.g₃) : L.lattice = L'.lattice :=
  VasiuICM.PeriodLatticeRigidity.lattice_eq_of_invariants_eq L L' h₂ h₃
