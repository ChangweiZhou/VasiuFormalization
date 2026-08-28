import RequestProject.Verified.GaloisElimination

/-!
# Historical restricted Kummer route (superseded)

This module is retained for source history, but `GSTFiniteLevelFromWittDensity` is the preferred finite-level path.

# Componentwise Kummer input (protocol §2, §9, §10)

This file holds the **structured input** `OneKummerLiftPerVerticalComponent` and
the intermediate theorem `allVerticalBranchesEtale_of_galois_and_oneKummerLift`.

## Why this is `Conditional`, not `Verified` (protocol §2)

`OneKummerLiftPerVerticalComponent` assumes, over each special-fibre component:

* a chosen prime of `B` over the component;
* a *local Kummer presentation* of that branch; and
* a *generic root* of the Kummer equation.

This is **much stronger** than `GST` Proposition 8.2.2 (which asserts only
topological density of canonical-lift reductions — see
`Open.GSTCanonicalLiftReductionsDense`).  It must **not** be identified with
ordinary-locus density.  Accordingly the datum lives here in `Conditional`.

The theorem `allVerticalBranchesEtale_of_galois_and_oneKummerLift` is itself
genuinely proved (it invokes the verified
`Verified.etaleAtPrime_of_localKummerPresentation` and
`Verified.all_branches_etale_of_one`); it remains useful as an *intermediate*
result deriving the strong componentwise interface
`Verified.LiftedEtaleLocusMeetsEveryVerticalComponent` from the (assumed) Kummer
data plus finite `A`-linear Galois transitivity.
-/

namespace VasiuICM.Conditional

open VasiuICM.Verified

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- **One Kummer lift per special-fibre component** (protocol §9).

For each prime `𝔭 ⊆ A` minimal over `(π)` (a generic point of the special fibre),
this structure picks one prime `chosenPrime 𝔭 ⊆ B` over `𝔭`, together with a local
Kummer presentation of `B_{chosenPrime}` over `A_𝔭` and a generic lift of its
Kummer equation.  By `etaleAtPrime_of_localKummerPresentation` this makes the
chosen branch étale — the "one étale branch per component" datum.

This is **stronger** than Proposition 8.2.2 (topological density); it is a
structured conditional input, not a density statement. -/
structure OneKummerLiftPerVerticalComponent
    (V A B : Type*) [CommRing V] [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] (π : V) where
  /-- The chosen prime above each special-fibre component. -/
  chosenPrime : ∀ (p : Ideal A),
    p ∈ (Ideal.span {algebraMap V A π}).minimalPrimes → Ideal B
  /-- The chosen prime is prime. -/
  chosenPrime_isPrime : ∀ p hp, (chosenPrime p hp).IsPrime
  /-- The chosen prime lies over `𝔭`. -/
  liesOver : ∀ p hp, (chosenPrime p hp).comap (algebraMap A B) = p
  /-- A local Kummer presentation of the chosen branch. -/
  presentation : ∀ p hp,
    @LocalKummerPresentation A B _ _ _ (chosenPrime p hp) (chosenPrime_isPrime p hp)
  /-- A generic (fraction-field) lift of the local Kummer equation. -/
  genericLift : ∀ p hp,
    ∃ b : FractionRing (Localization.AtPrime
        ((chosenPrime p hp).comap (algebraMap A B))),
      b ^ (presentation p hp).ℓ =
        algebraMap _ _ (presentation p hp).u *
          algebraMap _ _ (presentation p hp).π ^ (presentation p hp).a

/-- **Galois transitivity + one Kummer lift per component ⟹ all branches étale**
(protocol §10).

Given finite `A`-linear Galois data `D` and one Kummer lift per special-fibre
component (`hLift`), every prime `𝔮 ⊆ B` above every special-fibre component is
étale, i.e. `LiftedEtaleLocusMeetsEveryVerticalComponent V A B π` holds.

Proof: for a component `𝔭` (minimal over `(π)`), the chosen branch is étale by
`etaleAtPrime_of_localKummerPresentation` (using its presentation and generic
lift); then `all_branches_etale_of_one` propagates étaleness to *every* branch
above `𝔭` via the Galois transitivity in `D`.  This theorem visibly invokes both
verified results. -/
theorem allVerticalBranchesEtale_of_galois_and_oneKummerLift
    {V G : Type*} [CommRing V] [Group G] [Finite G]
    [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra V A] [Algebra V B] [IsScalarTower V A B]
    (D : FiniteGaloisAlgebraData A B G)
    {π : V}
    (hLift : OneKummerLiftPerVerticalComponent V A B π) :
    LiftedEtaleLocusMeetsEveryVerticalComponent V A B π := by
  intro p hp q hq hqp
  haveI : p.IsPrime := hp.1.1
  haveI := hLift.chosenPrime_isPrime p hp
  have hetale0 : EtaleAtPrime A B (hLift.chosenPrime p hp) :=
    etaleAtPrime_of_localKummerPresentation (hLift.presentation p hp) (hLift.genericLift p hp)
  exact all_branches_etale_of_one D (hLift.chosenPrime p hp) (hLift.liesOver p hp) hetale0 q hqp

end VasiuICM.Conditional
