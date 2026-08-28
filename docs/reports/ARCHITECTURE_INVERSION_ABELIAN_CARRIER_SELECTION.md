# Abelian-carrier route selection (P3B-0)

Round R2, Prompt 3.  Status: **route selected; first negative witness compiled**.

| route | source fidelity | Mathlib implementability | blast radius | degeneracy risk |
| --- | --- | --- | --- | --- |
| relative `Proj` of a Weierstrass equation | medium: direct elliptic-curve presentation, but requires smoothness/properness/group-law infrastructure | low | high | low |
| `Pic⁰` with representability as a narrow `STANDARD_IMPORT` (`FGA`) | high: matches the source's abelian-scheme construction | medium/low: representability and the group law are absent from the pinned library | medium | low |
| retain the trivial object and widen only the negative-witness surface | low for the intended positive-dimensional endpoint | high | low | high; does not close P3B-0 |

## Decision

Select the **`Pic⁰` route with a narrowly stated FGA standard import**.  It has
the best source fidelity and avoids committing the project to a bespoke
Weierstrass implementation before the required representability theorem is
available.  The import must produce an actual positive-dimensional
`AbelianSchemeCore`, not a proposition field on one.

The first bounded witness is now constructed in
`RequestProject/Open/AbelianCarrierNegativeWitnesses.lean`.  The existing
actual affine-space group law gives `𝔾ₐ = 𝔸¹_S` as a
`CommGroupSchemeOver S`; its structure map is proved smooth over every base by
an explicit pullback of the polynomial projection.  For every nonempty `S`, it
is proved nonproper because proper plus affine would imply finite, hence
integral, contradicting affine-space non-integrality.  The `Spec R` witness is
an immediate specialization.  No endpoint is strengthened and the trivial
carrier remains the only positive witness.

The proper disconnected-fibre witness is still open at the group-object
layer. Its underlying carrier is now isolated as the actual binary coproduct
`S ⨿ S → S`, with compiled `IsFinite` and `IsProper` instances, and its
underlying scheme is proved disconnected over every nonempty base. What
remains is the constant order-two `GrpObj (Over S)` law and the corresponding
assembly into `properDisconnectedFibreWitness`.

## Acceptance gap

P3B-0 is not closed by this report: the smooth-nonproper proposition is now a
theorem, but the proper-disconnected-fibre proposition and the selected
positive-dimensional `Pic⁰` carrier still require actual constructions and
proofs.  This is an explicit carrier gap, not an assertion that the
abelian-scheme axioms are vacuous.
