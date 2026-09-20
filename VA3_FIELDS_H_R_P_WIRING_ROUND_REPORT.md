# Round report: Va3 6.2.3's fields `H`, `R`, `P` wired at the actual production index

Date: 2026-09-15 (following the `N`, `K`, `Q` round).

## What this round closed

The three modules constructing Va3 6.2.3's fields `H`, `R` and `P` at the actual
modular production datum existed but were *not consumed anywhere*: no producer
of `Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData` used them, so they
could not be counted.  This round builds the production index that consumes
them, and it compiles.

New module: `RequestProject/Vasiu/StandardModularActualProductionIndex.lean`.

* `ActualModularProductionInput.targetLocalRing_isDVR` — the target reflex-prime
  ring of the actual production datum is the discrete valuation ring `ℤ_(p)`,
  the target prime being the base prime.
* `ActualModularProductionInput.va3NormalFlatGenericClopenExtensionN` — **Va3
  6.2.3's field `N` at the exact test class of the actual production boundary**,
  with no caller argument: the boundary interprets healthy regularity by the
  smooth test class at every reflex prime, and the normal-flat generic-clopen
  extension statement for the smooth test class over a discrete valuation ring
  is the unconditional theorem
  `ICMGeometry.normalFlatGenericClopenExtension_smoothTestClass_unconditional`.
* `ActualModularProductionInput.Va3WiringInputs` — the narrow source inputs
  consumed by the wired fields, bundled, with `va3K`, `va3Q`, `va3H`, `va3R`,
  `va3P`, `va3SFF` as its derived fields.
* `ActualModularProductionInput.va3SourceDataProducerFull` — **Va3 6.2.3's
  source package at the actual modular production datum with thirteen of the
  seventeen fields supplied internally**: `E`, `C`, `I`, `A`, `K`, `Q`, `H`,
  `R`, `P`, `hrestrict`, `N`, `SFF`, `hp2`.  Only `T`, `G`, `V`, `F` remain
  caller fields.
* `ActualModularProductionInput.honestM1WitnessFull` — the honest modular M1
  witness fed by that package, so that the wiring is visible downstream as well.

`#print axioms` for all three endpoints reports only
`propext, Classical.choice, Quot.sound`; the module contains no `sorry`, no
custom axiom and no unsafe declaration.

## Accounting

Va3 6.2.3 fields supplied internally at the exact actual production index that
now compiles (`va3SourceDataProducerFull`):

```text
E  C  I  A  K  Q  H  R  P  hrestrict  N  SFF  hp2      13 / 17
remaining caller fields:  T  G  V  F                    4 / 17
```

The previous producer at that index (`va3SourceDataProducer`) supplied six.

## The non-Va3-field arguments that remain

These are *not* fields of Va3 6.2.3; they are the narrow source inputs isolated
by the modules constructing the wired fields, and they are unchanged by this
round:

* the single `M`-coordinate naturality equation of the field `K` (comparison of
  the two generic-fibre identifications carried by the two integral canonical
  models along Deligne functoriality);
* the three ambient topological-group properties of [Va3, §2.1] for the actual
  finite-adelic toric group (topological group, local compactness, total
  disconnectedness of a represented adelic point group);
* the finite-type clause of Va3 6.2.3 for the descended component
  (`LocallyOfFiniteType`, `QuasiCompact`);
* the ambient Hecke action of `G^ad(𝔸_f)` on the generic fibre of `𝓜`
  ([Va3, §3.2.3(1)]);
* surjectivity of the cover model (used only by `SFF`).

## Honest scope of the wired fields

* `H` uses the **actual** finite-adelic toric group `𝔾ₘ(𝔸_f)` — the factor of
  Va3's target group `G₂ = GL₂ × 𝔾ₘ` of §3.2.7(3) on which the component
  invariant lives — acting by the **actual** class-set translation/relabelling
  action on `ℚ^× \ 𝔸_f^× / H^{tor}`, with the **actual** prime-to-`p` principal
  level-three compact open subgroup.  Neither the group nor the action is
  trivial by construction; what is true, and is a theorem about these actual
  objects rather than a definitional collapse, is that at the exact production
  level the class set is a singleton, so the action is the identity there.
* `R` introduces no new quotient carrier: it is the project's own finite-level
  quotient of the actual descended component by that compact open subgroup, and
  the triviality of the level action on it is proved through the extension
  property of [Va3, §3.2.3(1)].
* `P` induces its finite-adelic homomorphism from the actual composite of
  represented `ℚ`-group morphisms, and proves the kernel condition rather than
  assuming it.

## Verification

```text
lake build RequestProject.Vasiu.StandardModularVa3TargetStabilizer
lake build RequestProject.Vasiu.StandardModularVa3TargetCompactQuotient
lake build RequestProject.Vasiu.StandardModularVa3FiniteAdelicMap
lake build RequestProject.Vasiu.StandardModularActualProductionIndex
```

all succeed, the last one being the index in which `H`, `R`, `P` are actually
consumed, and the whole-library `lake build` (8950 jobs) succeeds as well.
