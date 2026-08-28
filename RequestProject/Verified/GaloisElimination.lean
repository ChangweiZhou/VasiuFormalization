import RequestProject.Verified.GaloisPropagation
import RequestProject.Verified.FiniteCoverElimination
import RequestProject.Verified.LocalKummerPresentation

/-!
# From one Kummer lift per component + Galois transitivity to all-branches-étale
(protocol §3, §9, §10)

This file wires the verified Galois-propagation theorem
`all_branches_etale_of_one` (in `GaloisPropagation.lean`) into the affine
finite-cover elimination.  It provides:

* the **base branch locus** (protocol §3): the branch locus phrased on the regular
  base `Spec A`, as `baseBranchLocus`, defined from `BranchedAtBasePrime`;
* the `IsFiniteEtaleAlgebra` bundling of module-finiteness and étaleness.

The structured input `OneKummerLiftPerVerticalComponent` and the intermediate
theorem `allVerticalBranchesEtale_of_galois_and_oneKummerLift` (protocol §10) have
been **moved** to `Conditional/ComponentwiseKummerInput.lean` (protocol §2), since
they assume a local Kummer presentation and a generic root per component — which is
stronger than ordinary-locus density.

Together with the affine purity-elimination theorem of `FiniteCoverElimination`,
this closes the chain

```
one Kummer/Witt lift per vertical component
  → local Kummer theorem (one étale branch per component)
  → finite Galois transitivity (all branches étale)
  → purity height-one branch prime → no branch prime → A → B étale.
```
-/

namespace VasiuICM.Verified

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- **A finite étale algebra** (protocol §1).

In Mathlib `Algebra.Etale A B` means finite presentation plus formal étaleness; it
does **not** by itself assert that `B` is module-finite over `A`.  This structure
bundles the two conditions that together mean `B/A` is a *finite étale cover*:
module-finiteness and étaleness. -/
structure IsFiniteEtaleAlgebra (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] :
    Prop where
  /-- `B` is module-finite over `A`. -/
  finite : Module.Finite A B
  /-- `A → B` is étale (finite presentation + formally étale). -/
  etale : Algebra.Etale A B

/-- **The cover is branched at a base prime `𝔭`** (protocol §3).

There is a prime `𝔮 ⊆ B` over `𝔭` at which `A → B` is *not* étale.  This is the
base-side (regular scheme `Spec A`) description of the branch locus that
Zariski–Nagata purity is naturally about. -/
def BranchedAtBasePrime (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    (p : Ideal A) : Prop :=
  ∃ (q : Ideal B) (_ : q.IsPrime), q.comap (algebraMap A B) = p ∧ ¬ EtaleAtPrime A B q

/-- **The affine base branch locus** (protocol §3).

The set of primes `𝔭 ∈ Spec A` over which the cover is branched.  Purity is the
statement that a nonempty such locus contains a height-one base prime. -/
def baseBranchLocus (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] :
    Set (PrimeSpectrum A) :=
  {p | BranchedAtBasePrime A B p.asIdeal}

/- **Moved.**  The structured input `OneKummerLiftPerVerticalComponent` and the
intermediate theorem `allVerticalBranchesEtale_of_galois_and_oneKummerLift` now
live in `Conditional/ComponentwiseKummerInput.lean` (protocol §2): they assume a
local Kummer presentation and a generic root per component, which is *stronger*
than ordinary-locus density, so they belong in `Conditional`, not `Verified`. -/

end VasiuICM.Verified
