import RequestProject.Conditional.EtaleAwayBaseChange

/-!
# (Superseded) Scratch away-tensor base-change experiments

The production declarations that formerly lived here — `awayAlgebra`,
`awayAlgebra_isScalarTower`, `etaleAway_baseChange_generic`,
`EtaleAwayFromUniformizer.baseChange`, and `EtaleAwayFromUniformizer.of_algEquiv`
— were moved (new-prompt Prompt 1, §5) into the production module

  `RequestProject/Conditional/EtaleAwayBaseChange.lean`

so that no preferred/verified module imports a `Scratch` file.  This file is kept
only as a thin compile experiment re-exporting the production module; genuine
unequal-universe regression tests live in
`RequestProject/Scratch/EtaleAwayUniverseRegression.lean`.
-/
