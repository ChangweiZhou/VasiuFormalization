# Reusing the level-three normal-form theorem

The current basis cover fixes an explicit elliptic curve over its coefficient
ring. A canonical modular interpretation needs a theorem about arbitrary
elliptic families with the prescribed marking, including descent. The new
compatible-marking fibre removes the extra independent lower marking; it
does not by itself prove that family-moduli theorem.

## Pinned results with actual proof bodies

The reuse source is Anthropic's FLT repository at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`, under Apache-2.0 with the
repository's Copyright 2026 Anthropic PBC notice. The following source bodies
were inspected, but have not yet been ported or kernel-checked here as a full
transitive closure.

- [Unique normal form](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_IsLevelPStructure_existsUnique_variableChange_isNormalForm.lean):
  `ModularCurve.IsLevelPStructure.existsUnique_variableChange_isNormalForm`.
  Over a commutative ring, for prime level at least three, it assumes the
  product of the level and discriminant is a unit and a genuine coordinate
  level structure. It constructs the unique Weierstrass variable change to
  normal form. At level three, the second marked point has equal x and y
  coordinates and the coefficients a2, a4, a6 vanish.
- [Natural Drinfeld-coordinate equivalence](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_DrinfeldGlobal_exists_rawDrinfeldPair_equiv_levelPData_natural_of_isUnit.lean):
  `WeierstrassCurve.DrinfeldGlobal.exists_rawDrinfeldPair_equiv_levelPData_natural_of_isUnit`.
  It assumes an odd prime level, invertible level and discriminant, relative
  group laws satisfying chord-tangent and origin-identity properties, and
  actual section-compatible base-change transport. It constructs the natural
  equivalence; these hypotheses must be retained in any port.

The normal-form proof depends on genuine division-polynomial and torsion
criteria. The Drinfeld-coordinate bridge includes substantial coordinate
existence, independence and converse proofs. Neither is merely a declaration
that can be imported as a new axiom.

## Immediate explicit-coordinate bridge

Here the coefficient ring has B^3 = (B+C)^3 and inverts C and the
Weierstrass discriminant factors. The universal curve has

a1 = 3C - 1, a3 = -3C^2 - B - 3BC, a2 = a4 = a6 = 0,

with marked points P = (0,0), Q = (C,B+C). The direct variable change has
unit u = (B+C)/C and r = s = t = 0. In the inverse-coordinate convention it
sends P to (0,0), Q to (d,d), where d = C^3/(B+C)^2, and gives

a1' = (3C-1) C/(B+C), a3' = a3 C^3/(B+C)^3.

The new coordinate bridge is being checked separately. These identities
connect the explicit presentation to the normalization theorem's convention;
they do not assert arbitrary-family representability.

## Remaining geometry

The pinned rigid-Weierstrass quotient representability result constructs a
ring from representability of raw data and unique normalization. Its objects
are globally presented Weierstrass models modulo variable changes. To obtain
the needed modular comparison, the application still requires:

1. Local Weierstrass presentations for arbitrary elliptic families with the
   relevant marking, and compatibility with the original group-scheme data.
2. Descent and gluing of the normalized presentations and their isomorphisms.
3. Identification of the resulting representing ring with this repository's
   B,C presentation and its chosen universal marking.
4. Specialization of the compatible-marking fibres to that family-moduli
   equivalence, with the actual level-forgetting maps.

The canonical generic tower, prescribed Hecke action and reciprocity require
these geometric identifications. The healthy-regular extension obligation
remains separate; smooth tests cannot replace it.
