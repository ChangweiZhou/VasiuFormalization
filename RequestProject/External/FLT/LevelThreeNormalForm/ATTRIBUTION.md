# Level-three normal-form reuse

The port uses Anthropic's Fermat's Last Theorem repository,
Copyright 2026 Anthropic PBC, licensed under Apache-2.0.

Pinned upstream commit: `6e837e75355538c7f80bab5b956861e86c4eacc2`.

Upstream files:

- [Definitions/Def_ModularCurve_KatzLevelP.lean](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_ModularCurve_KatzLevelP.lean), blob `ffc14c917a29412c48cc93f9f5f54c6797576616`.
- [Definitions/Def_ModularCurve_LevelNormalForm.lean](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_ModularCurve_LevelNormalForm.lean), blob `bc6f1f17c19a826728d91dd7d5d6f72d1a936d0e`.
- [P2M/Sol/S_ModularCurve_IsLevelPStructure_existsUnique_variableChange_isNormalForm.lean](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_IsLevelPStructure_existsUnique_variableChange_isNormalForm.lean), blob `ada9b21d4c0bdf47b19f4d0ed86469db3eee196f`.
- [Theorems/Thm_ModularCurve_IsLevelPStructure_existsUnique_variableChange_isNormalForm.lean](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_ModularCurve_IsLevelPStructure_existsUnique_variableChange_isNormalForm.lean), blob `08694d702293780163012d269fb0987ee89a3d44`.

The repository's full LICENSE and NOTICE are retained at
`third_party/fermats-last-theorem/LICENSE` and
`third_party/fermats-last-theorem/NOTICE`. The exact pinned normalization
proof is retained at
`third_party/fermats-last-theorem/S_ModularCurve_IsLevelPStructure_existsUnique_variableChange_isNormalForm.raw.lean`.

## Modified files, 2026-10-10

- `CoordinateData.lean`: retain the actual coordinate data, independence
  product, six-field `IsLevelPStructure`, coordinate transport formulas,
  and normal-form predicate. Omit Katz modular forms and associated group
  machinery. Narrow imports and move declarations to
  `VasiuFLT.ModularCurve`.
- `Normalization.lean`: retain the actual level-three proof branch, including
  existence and uniqueness of the variable change. Remove the non-three
  branch and donor P2M export/attribute machinery. Replace the one
  general-prime division-polynomial dependency with the elementary argument
  in `UnitTangent.lean`.
- `UnitTangent.lean`: new commutative-ring proof that the tangent denominator
  is a unit. Translate the point to the origin, use its equation and
  three-division relation to obtain `a6 = b8 = 0`, and use an explicit
  polynomial identity expressing the discriminant as `a3^2` times a factor
  modulo `b8`. No general-prime or field-valued torsion theorem is needed.
- `CoordinateTransport.lean`: retain the full coordinate level predicate
  after variable change using the ported division-polynomial covariance,
  and prove its compatibility with ring maps.

## Exact dependency reduction

The donor imports
`WeierstrassCurve.eval_prePsi_Phi_div_PsiSq_eq_zero_of_eval_prePsi_eq_zero`.
For level three, it uses that theorem only at `n = 2` to prove that
`2*yP + a1*xP + a3` is a unit. The new proof replaces precisely this use.
The published field-valued `ThreeTorsion` and `TorsionCriterion` results were
inspected and left unchanged; they do not directly prove the required
arbitrary-commutative-ring unit statement.

The endpoint retains `IsUnit ((3 : T) * W.Δ)` and the actual six-field
`IsLevelPStructure W 3 D`. It introduces no hypothesis that supplies
normalization and no axiom.

## Scope

The predicate is exactly the pinned coordinate predicate. It is not yet
identified with the repository's original intrinsic Drinfeld group-scheme
predicate. The theorem concerns a global Weierstrass presentation. Arbitrary
elliptic-family local presentations, descent, and the original
Drinfeld-to-coordinate compatibility remain distinct obligations.


## Naturality extension

NormalizationBaseChange is a new direct consequence of the preserved unique
normalization theorem: the normalizing change and the complete normalized
marked data commute with every ring map. It retains all the hypotheses
above and does not assume a comparison map, flatness or injectivity.
