> **Superseded semantic decision.** Revision 5 found that the selected
> weighted-root-generation datum does not imply reductivity. The constructions
> remain useful under an honest weaker name, but this report no longer
> justifies the public `IsReductive` claim.

# Route selection: defining `IsReductive` on represented affine groups

Round R2, Prompt 1 (P2A part 2).  Decision record for the definition supplied in
`RequestProject/Concrete/ReductiveGroupScheme.lean`.

## The obligation

`RequestProject/Concrete/AffineGroupMorphismProperties.lean` carries

```lean
structure RepresentedGroupBoundary (k : Type u) [CommRing k] where
  IsReductive : AffineGroupHopf.{u, v} k → Prop
```

a caller-selected predicate, i.e. a hole that any model may fill with
`fun _ => True`.  The obligation of this round is to *define* the predicate on
actual represented affine groups (commutative Hopf algebras of finite type over
`k`, the only carrier this tree has), and to witness it positively and
negatively.

## Routes considered

### Route A — intrinsic: smooth affine with trivial geometric unipotent radical

The textbook definition: `G → Spec k` smooth affine with connected geometric
fibres whose unipotent radical is trivial.

*Rejected.*  It needs, over the coordinate-algebra carrier used here: smoothness
of a Hopf algebra over a base, geometric connectedness of fibres, the unipotent
radical of a linear algebraic group over an algebraically closed field, and the
Chevalley decomposition producing it.  None of these exists in this development,
and the pinned Mathlib (v4.28.0) has neither unipotent radicals nor the
structure theory of linear algebraic groups.  Taking this route would mean
introducing several further caller-selected predicates — the exact defect being
removed.  The prompt for this round also directs against it.

### Route B — split form, SGA 3 Exp. XXII–XXVI  **(selected)**

A *split* reductive group over `k` is a represented affine group `G` equipped
with

* a split maximal torus `T ≅ 𝔾ₘ^r` as a closed subgroup of `G`;
* a finite set `R ⊆ X*(T) = ℤ^r` of nonzero roots, symmetric under `α ↦ -α`;
* for each `α ∈ R` a root subgroup `u_α : 𝔾ₐ ↪ G`, closed, on which `T` acts
  through the character `α`;
* the condition that `T` and the `u_α` **generate** `G`.

This is SGA 3, Exp. XXII (root data, the big cell and generation), Exp. XXIII §5
(*groupes réductifs déployés*: a reductive group over a base equipped with a
split maximal torus and a trivialised root datum), and Exp. XXVI (parabolic and
Levi subgroups of split reductive group schemes).  Every ingredient is
expressible with what the tree already has: `AffineGroupProduct.prod`,
`AffineGroupHopf.multiplicativeGroup`, `AdditiveGroupCoordinate.affineGroup`,
`AffineGroupHopf.Hom`, `AffineGroupHopf.ClosedSubgroup`, and the conjugation /
weight coordinate maps built in the new module.

### Route C — keep the field, add axioms characterising it

*Rejected.*  It converts one caller-selected predicate into several, and leaves
`fun _ => True` still available whenever the axioms are vacuously satisfiable by
the trivial model.  This is precisely the failure mode the architecture
inversion programme is removing.

## Selected route and the one deliberate weakening

**Route B**, with one substitution that must be stated plainly.

SGA 3 expresses "the torus and the root subgroups generate `G`" through the
**big cell**: the multiplication map `U⁻ × T × U⁺ → G` is an open immersion onto
a *schematically dense* open subscheme.  Openness of a subscheme is not
expressible for this carrier — an `AffineGroupHopf` is its coordinate algebra
and this development has no site or topology on it.  The definition therefore
uses the *consequence* that the big cell is used for, stated directly on closed
subgroup schemes:

```lean
generated : ∀ H : G.ClosedSubgroup,
  (∀ a ∈ H.ideal.toIdeal, torusEmb a = 0) →
  (∀ α (hα : α ∈ roots), ∀ a ∈ H.ideal.toIdeal, rootEmb α hα a = 0) →
  H.ideal.toIdeal = ⊥
```

"a closed subgroup scheme of `G` through which the torus and every root subgroup
factor is `G` itself".  Over a field, and for the split groups of Exp. XXIII,
this is equivalent to schematic density of the big cell; in general it is a
*weaker* clause than SGA 3's, so `SplitReductiveDatum` is easier to inhabit than
SGA 3 "déployé" and any theorem *assuming* reductivity here is correspondingly
weaker than the same theorem in SGA 3.  No endpoint in this tree assumes it yet
(see `docs/reports/P2A_ISREDUCTIVE_REPORT.md`), so the weakening is currently
inert; it is recorded so it cannot become invisible later.

## Consequence for the general (non-split) case

`IsReductive := IsSplitReductive` by definition, and the docstring says so.  A
reductive group scheme in SGA 3 Exp. XXIV §4 need only be split after a
faithfully flat, finitely presented base change; groups that are reductive but
not split — non-split forms of `SL₂`, unitary groups, and in particular the
groups appearing over non-algebraically-closed fields in Vasiu's argument — are
*not* covered.  The generalization is opened, unproved, as
`VasiuICM.OpenSplitReductive.fppfLocallySplit_isReductive` in
`RequestProject/Open/FppfLocallySplitReductive.lean`.

## References

* SGA 3 = M. Demazure, A. Grothendieck (eds.), *Schémas en groupes*, Exp. XXII
  (root data, big cell, generation), Exp. XXIII §5 (split reductive groups),
  Exp. XXIV §4 (fppf-local splitting), Exp. XXVI (parabolics).
