/-
Statement adapted from Anthropic's `fermats-last-theorem`, commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, file
`Theorems/Thm_WeierstrassCurve_card_torsion_of_isAlgClosed.lean`, under Apache-2.0
(Copyright 2026 Anthropic, PBC). See `third_party/fermats-last-theorem/{LICENSE,NOTICE,README.md}`.
Local changes: the donor proof module is not copied; the statement is discharged by the
already-ported `VasiuFLT.DivisionPolynomialTorsion.card_torsion_of_isAlgClosed`
(`DivisionPolynomialTorsion/TorsionCardinality.lean`, same donor proof).
-/
import Mathlib
import RequestProject.External.FLT.WeilPairing.Compat
import RequestProject.External.FLT.WeilPairing.Definitions.Def_FLTPrelim_GaloisRep
import RequestProject.External.FLT.DivisionPolynomialTorsion.TorsionCardinality

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

theorem WeierstrassCurve.card_torsion_of_isAlgClosed {F : Type*} {K : Type*} [Field F] [Field K]
    [Algebra F K] [IsAlgClosed K] [DecidableEq K] (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ}
    (hn : (n : K) ≠ 0) : Nat.card (Submodule.torsionBy ℤ (W⁄K).Point n) = n ^ 2 :=
  VasiuFLT.DivisionPolynomialTorsion.card_torsion_of_isAlgClosed W hn
