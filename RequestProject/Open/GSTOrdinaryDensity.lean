import RequestProject.Verified.FiniteCoverElimination

/-!
# `GST` Proposition 8.2.2 (ordinary-locus density): the `Open` interface
(protocol §3, §16, deliverable 4)

`GST` Proposition 8.2.2 asserts that the reductions of the canonical / Witt-vector
lifts of ordinary points are **Zariski dense** in the special fibre.  This is a
purely *topological density statement* about the special fibre `Spec (A/(π))`.

## Correction (protocol §3, deliverable 4)

The previous surrogate `OrdinaryLiftsDenseAffine` already *concluded* the existence
of an étale branch over every component; that is **not** a density statement, and
it conflated density with the downstream lifting/local-cover theorems.  This file
replaces it by a topologically faithful statement:

* `WittLiftPointData V A` — concrete data for a Witt-valued point
  `Spec V → Spec A`: its (horizontal) generic prime `reductionPrime = ker(mapToDVR)`
  and the `V`-algebra section `mapToDVR : A →ₐ[V] V`.
* `wittReductionSet V A π` — the set of *special-fibre* points
  `x ∈ Spec (A/(π))` that arise as the reduction of some Witt lift point (the
  contraction of the DVR closed point `(π)` along `mapToDVR`).
* `GSTCanonicalLiftReductionsDense V A π := Dense (wittReductionSet V A π)` — the
  faithful Proposition 8.2.2 density statement, containing **only** density.

Deliberately, the density statement does **not** mention: a prime of the cover `B`;
an étaleness conclusion; a Kummer presentation; or a generic root.  Those belong to
the subsequent lifting and local-cover theorems
(`Conditional/ComponentwiseKummerInput.lean`,
`Verified/SectionedQuadraticNormalization.lean`), not to density.

It is **not proved** here; Proposition 8.2.2 (generalized Serre–Tate ordinary
density) is the deep input recorded in `SOURCE_LEDGER.md` and `MOONEN_AUDIT.md`.
-/

namespace VasiuICM.Open

/-- **A Witt-valued point of `Spec A`** (protocol §3, deliverable 4).

Concrete data for a Witt-vector / canonical lift `z : Spec V → Spec A` over the
base DVR `V`: a `V`-algebra section `mapToDVR : A →ₐ[V] V` together with its
(horizontal) generic prime `reductionPrime = ker(mapToDVR)`.  The special-fibre
reduction of `z` — the point it defines on `Spec (A/(π))` — is computed from
`mapToDVR` in `wittReductionSet` and is *not* stored here. -/
structure WittLiftPointData (V A : Type*) [CommRing V] [CommRing A] [Algebra V A] where
  /-- The generic prime of the horizontal lift, `ker (mapToDVR)`. -/
  reductionPrime : Ideal A
  /-- It is a prime ideal. -/
  reductionPrime_isPrime : reductionPrime.IsPrime
  /-- The `V`-algebra section `A → V` defining the Witt-valued point. -/
  mapToDVR : A →ₐ[V] V
  /-- Compatibility: the generic prime is the kernel of the section. -/
  kernel_eq : RingHom.ker mapToDVR.toRingHom = reductionPrime

/-- **The reduction set of Witt-valued points** (protocol §3, deliverable 4).

The set of special-fibre points `x ∈ Spec (A/(π))` that occur as the reduction of
some Witt lift point `z`.  The reduction of `z` is the contraction of the DVR
closed point `(π) ⊆ V` along `mapToDVR`; identifying a special-fibre point with
its preimage prime in `A` (which contains `algebraMap V A π`, since
`mapToDVR (algebraMap V A π) = π ∈ (π)`), the condition is that this preimage
equals `(π).comap mapToDVR`. -/
def wittReductionSet (V A : Type*) [CommRing V] [CommRing A] [Algebra V A] (π : V) :
    Set (PrimeSpectrum (A ⧸ Ideal.span {algebraMap V A π})) :=
  { x | ∃ z : WittLiftPointData V A,
      x.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {algebraMap V A π}))
        = (Ideal.span {π}).comap z.mapToDVR.toRingHom }

/-- **Ordinary-locus density (Proposition 8.2.2), faithful form** (protocol §3,
§16, deliverable 4).

The topological density statement of `GST` Proposition 8.2.2: the reductions of the
canonical / Witt-vector lifts are Zariski dense in the special fibre
`Spec (A/(π))`.  This contains **only** density — no prime of `B`, no étaleness, no
Kummer presentation, no generic root.

It is **not proved** here. -/
def GSTCanonicalLiftReductionsDense (V A : Type*) [CommRing V] [CommRing A] [Algebra V A]
    (π : V) : Prop :=
  Dense (wittReductionSet V A π)

end VasiuICM.Open
