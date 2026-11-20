/-
Stand-in for the donor module `Definitions/Def_WeierstrassCurve_EDSEngine.lean` of Anthropic's
`fermats-last-theorem`, commit `6e837e75355538c7f80bab5b956861e86c4eacc2` (Apache-2.0,
Copyright 2026 Anthropic, PBC; see `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`).
The relevant parts of that engine were already ported (and split) under
`RequestProject/External/FLT/DivisionPolynomialTorsion`; this module re-exports them so the
Weil-pairing closure does not duplicate them.
-/
import RequestProject.External.FLT.DivisionPolynomialTorsion.EDSEngine
