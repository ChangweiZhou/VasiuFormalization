import RequestProject.Concrete.ReductiveGroupScheme
import RequestProject.Concrete.GeneralLinearHopf
import RequestProject.Concrete.AffineGroupBaseChange

/-!
# Open targets left by the split definition of `IsReductive`

`VasiuICM.AffineGroupHopf.IsReductive`
(`RequestProject/Concrete/ReductiveGroupScheme.lean`) is, by deliberate scope
control, the **split** notion of SGA 3 Exp. XXII–XXVI: `G` is reductive iff it
carries a `SplitReductiveDatum`, i.e. a split maximal torus `𝔾ₘ^r ↪ G`, a
finite symmetric set of nonzero roots, root subgroups `𝔾ₐ ↪ G` on which the
torus acts through the corresponding character, and the generation condition
that no proper closed subgroup scheme of `G` contains all of them.

Three consequences of that choice are recorded here as **precise but unproved**
`Prop`-valued definitions, in the style of `RequestProject/Open/OpenProblems.lean`.
None of them is proved in this repository, and nothing in the main dependency
chain uses them.  They exist so that the boundary of the definition is explicit
and auditable.

## Main declarations

* `VasiuICM.OpenSplitReductive.generalLinear_isSplitReductive` — `GL_n` is split
  reductive.  The positive witnesses actually proved this round are the split
  tori (`VasiuICM.splitTorus_isReductive`, hence `𝔾ₘ` and the trivial group);
  `GL_n` needs the Gauss decomposition of the generic matrix over the
  localization at the leading principal minors, i.e. schematic density of the
  big cell, which is not available here.
* `VasiuICM.OpenSplitReductive.isReductive_baseChange` — split reductivity
  ascends along an arbitrary base change `k → S`.  The torus, the roots and the
  root subgroups base change without difficulty; the *generation* clause does
  not, because it is a statement about all closed subgroup schemes and its
  ascent needs flat-base-change lemmas for Hopf ideals that this development
  does not have.
* `VasiuICM.OpenSplitReductive.fppfLocallySplit_isReductive` — the
  generalization to groups that are only *fppf-locally* split.  This is the
  follow-up item opened by the definition's docstring.

## Source

SGA 3, Exp. XXII (root data and generation by the big cell), Exp. XXIII §5
(split reductive groups over a base), Exp. XXIV §4 (the fppf-local splitting of
a reductive group scheme).
-/

namespace VasiuICM.OpenSplitReductive

universe u v uι uk

open VasiuICM

/-- **Open: `GL_n` is split reductive.**

The datum is the standard one: the diagonal torus `𝔾ₘ^n`, the roots
`e_i - e_j` for `i ≠ j`, and the elementary root subgroups
`u_{ij} : 𝔾ₐ → GL_n` of `RequestProject/Concrete/GeneralLinearRootSubgroup.lean`.
Everything except the generation clause of
`VasiuICM.AffineGroupHopf.SplitReductiveDatum` is constructible from what the
tree already contains; the generation clause is the schematic density of the
big cell `U⁻ · T · U⁺` in `GL_n`, equivalently the Gauss (LU) decomposition of
the generic matrix over the localization at the leading principal minors.  That
argument is partly present in
`RequestProject/Conditional/AE3H0PrimeRootBigCellSmoothness.lean` and in
`RequestProject/Conditional/SGA3RepresentedBigCell.lean`, but not in a form
that discharges the clause, and it is stated here as a target rather than
assumed anywhere. -/
def generalLinear_isSplitReductive (n : Type uι) [Fintype n] [DecidableEq n]
    (k : Type uk) [CommRing k] : Prop :=
  AffineGroupHopf.IsReductive (GeneralLinearCoordinate.affineGroup n k)

/-- **Open: split reductivity ascends along base change.**

For `k → S` the base-changed datum has the base-changed torus embedding, the
same root set, and the base-changed root subgroups; the coordinate maps stay
surjective because `S ⊗[k] -` is right exact.  What is missing is the ascent of
the generation clause: `S ⊗[k] -` applied to a Hopf ideal of `O(G)` need not be
compared with an arbitrary Hopf ideal of `S ⊗[k] O(G)` without flat-descent
lemmas for closed subgroup schemes.  Transport along an isomorphism *is*
proved: `VasiuICM.AffineGroupHopf.IsReductive.transport`. -/
def isReductive_baseChange (k : Type u) [CommRing k] (S : Type u) [CommRing S]
    [Algebra k S] : Prop :=
  ∀ G : AffineGroupHopf.{u, v} k,
    AffineGroupHopf.IsReductive G → AffineGroupHopf.IsReductive (G.baseChange S)

/-- **Open: the fppf-locally-split generalization (SGA 3 Exp. XXIV §4).**

A reductive group scheme in the sense of SGA 3 is *not* required to be split; it
is required to become split after a faithfully flat, finitely presented base
change.  The intended definition is

```text
IsReductive' G  ↔  ∃ S, faithfully flat and of finite presentation over k,
                     with `G ×_k S` split reductive
```

and the intended theorem is that this weaker predicate has the properties the
consumers need (stability under isomorphism, base change, and the quotient
theorem used by Vasiu Lemma 3.1.6).  Recording it abstractly: `IsFppfCover S`
selects the admissible base changes and `SplitAfter G S` says that `G` becomes
split reductive over `S`; the open statement is that split reductivity is the
`S = k` case of a predicate closed under refinement of covers. -/
def fppfLocallySplit_isReductive {Grp Cover : Type*}
    (IsFppfCover : Cover → Prop) (SplitAfter : Grp → Cover → Prop)
    (Refines : Cover → Cover → Prop) : Prop :=
  ∀ (G : Grp) (S T : Cover), IsFppfCover S → IsFppfCover T → Refines T S →
    SplitAfter G S → SplitAfter G T

end VasiuICM.OpenSplitReductive
