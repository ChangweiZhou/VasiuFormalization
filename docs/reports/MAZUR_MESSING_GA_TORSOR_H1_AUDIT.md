# Mazur–Messing: additive `G_a`-torsors and Čech `H¹` — source audit (round M-CRYS 6S)

This audit separates the ingredients of the Mazur–Messing/Messing classification
of vector extensions, so that the present round can implement **only** the first
genuine cohomological layer and nothing else.

## A. Additive `G_a`-torsors

*Source:* Mazur–Messing, LNM 370, Ch. I §§1–2; Messing, LNM 264, Ch. I §1.

An additive torsor over a base `X` is a scheme `T → X` with an action of the
additive group scheme `G_a` such that the comparison morphism

```text
G_a ×_X T ⟶ T ×_X T ,   (g, t) ↦ (g · t, t)
```

is an isomorphism, together with a covering after which `T` becomes the trivial
torsor.  A torsor carries **no** group law: the group law belongs to layer C.
The key elementary input is that the automorphisms of the *trivial* additive
torsor over a base `Y`, as a torsor (equivariant, over `Y`), are exactly the
translations by sections `Y → G_a`.

**In scope this round.**

## B. Čech / fppf `H¹` of `O_A`

*Source:* Mazur–Messing, LNM 370, Ch. I §2 (the classification is stated through
`H¹(O)`); Stacks 0247 (Čech cohomology and torsors under a flat cover).

For a fixed cover `c : U → X`, the additive `1`-cocycles are morphisms
`a : U ×_X U → G_a` with `a₁₃ = a₁₂ + a₂₃` on `U ×_X U ×_X U`; coboundaries are
`δb = p₂^* b − p₁^* b` for `b : U → G_a`; and `Ȟ¹(c, O_X) = Z¹(c)/B¹(c)`.
Refinements `r : U' → U` induce maps on `Z¹` and on `Ȟ¹`, functorially.

**In scope this round.**

## C. Group extensions `0 → G_a → E → A → 0`

*Source:* Mazur–Messing, LNM 370, Ch. I §§1–2; Messing, LNM 264, Ch. I.

An extension of commutative group schemes has, in addition to the torsor
structure of its underlying scheme over `A`, an actual group law on `E` making
`E → A` a homomorphism, and the torsor structure must be compatible with the
group law (the cocycle must be *primitive*).  The classification statement
`Ext(A, G_a) ≃ H¹(A, O_A)` is a statement about these, **not** about arbitrary
torsors.

**Explicitly out of scope this round**, except for the purely forgetful
direction "an extension has an underlying torsor" where it is convenient.

## D. Primitive classes / compatibility with multiplication

*Source:* Mazur–Messing, LNM 370, Ch. I §2; the identification of the subgroup of
`H¹` corresponding to extensions of group schemes requires the cocycle to be
compatible with the group law of `A` (a primitivity/`Ext`-versus-`H¹`
comparison, related to the exact sequence relating `H¹(O)` and `Ext`).

**Out of scope this round.**

## E. Finite locally free vector groups

*Source:* Mazur–Messing, LNM 370, Ch. I §1; Messing, LNM 264, Ch. I §1: the
kernels are vector groups `V(M)` of finite locally free modules.

The project already has `moduleVectorGroup` (`V(M)` for an arbitrary module over
an affine base), `locallyFreeVectorGroupOfFinFree` and the finite-projective
theory.  This round uses only the **rank one** specialisation
`G_a = V(O_R) = moduleVectorGroup R R` as the coefficient group, and the general
theory of this round is stated for an *arbitrary* commutative group scheme over
the base.

**Not extended this round.**

## F. Relative finite projectivity / base change

*Source:* Mazur–Messing, LNM 370, Ch. I §1; Vasiu Va3 §5.2.2.

Base-change compatibility of the classification and of the vector groups.  The
project has `ModuleVectorGroupBaseChange`; nothing new is needed here.

**Out of scope this round.**

---

## What this round implements

Only **A** and **B**, plus the forgetful direction of **C**:

```text
fppf cover U → X   (an object U of Over X with flat, surjective,
                    locally-of-finite-presentation structure morphism)
      ↓
Z¹(c) — additive Čech 1-cocycles a : U ×_X U → G, a₁₃ = a₁₂ + a₂₃
      ↓ quotient by B¹(c) = image of δ
Ȟ¹(c, G)

G-torsor T → X trivialized over U
      ↓ transition automorphism on U ×_X U, which is a translation
Z¹(c) → Ȟ¹(c, G)   (independent of the chosen trivialization)

cocycle a ∈ Z¹(c)  →  descent datum on the trivial torsor U ×_X G
      ↓ effective affine descent (round M-CRYS 6Q)
an actual scheme T → X with an actual G-action
```

## Anti-overclaim guards

The audit module `RequestProject/Audit/GaTorsorCechH1Guards.lean` fails the build
if any theorem of this round concludes an identification of an `Ext`-group of
group-scheme extensions with a Čech `H¹`, and if the forbidden vocabulary
(`R¹f_*O_A`, dual abelian scheme, Picard scheme, `ω_{A^∨}`) is introduced.

## Mathlib coverage checked before starting

* Mathlib has cartesian monoidal structure on `Over X` given by the actual fibre
  product, group objects (`GrpObj`, `IsCommMonObj`), and the induced
  (multiplicatively written) group structure on hom-sets — this is what makes
  "additive cocycle" an actual equation between actual scheme morphisms.
* Mathlib has **no** Čech cohomology of a cover with values in a group scheme,
  **no** theory of torsors under a group scheme, and **no** effective descent of
  affine schemes; the last is supplied by the project's own round 6Q
  (`RequestProject/Verified/FlatModuleDescent.lean`,
  `RequestProject/Crystalline/AffineEffectiveDescent.lean`).
