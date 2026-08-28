# SGA 3 big-cell exact boundary

The external theorem still needed is:

> For two closed reductive subgroup schemes `H₁,H₂ ⊂ GL(M)`, if their
> embedded maximal tori and every positive and negative embedded root
> homomorphism agree, then the multiplication morphisms
> `U⁻ × T × U⁺ → GL(M)` have the same open image `Ω`.
>
> If `Ω` is schematically dense in each `Hᵢ`, and the two closed subgroup
> schemes have the same embedded open subscheme `Ω` inside `GL(M)`, then
> `H₁ = H₂`.

A future Lean interface must be indexed by the common ambient scheme or
subgroup functor, the two actual closed subgroup embeddings, the two actual
big-cell morphisms into that ambient object, equality of those morphisms,
equality of their image open subfunctors, and schematic density in each actual
group.  It may not infer group equality from reflexive equality of one shared
arbitrary open term.

No public Lean group-equality theorem is exported at this boundary.
