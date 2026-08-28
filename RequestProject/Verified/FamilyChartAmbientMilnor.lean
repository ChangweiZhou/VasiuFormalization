import RequestProject.Verified.FamilyChartEqualizer

/-!
# Bundled ambient Milnor data for the `n`-chart coordinate equalizer

`FamilyChartEqualizer` proves the individual ingredients of `n`-chart Milnor
patching against an *ambient* algebra `A` mapping compatibly onto every chart:

* `ambientMap_surjective_of_kernel_lifting` — surjectivity of `A →ₐ[R] E`;
* `evaluate_surjective_of_ambient` — surjectivity of the chart evaluations;
* `ker_evaluate_eq_smul` — the chart kernels are `I i • E`.

Those are exactly the two hypotheses (`hsurj`, `hker`) that the `n`-chart Hopf
descent, and its represented instantiation, still take as data.  This file
bundles their inputs into a single structure `AmbientMilnorData` and derives
all of them from it, together with two consequences that were previously
available only in the two-chart case:

* `finiteType` — the equalizer is of finite type over the global base as soon
  as the ambient algebra is, because the ambient map onto it is surjective;
* `isNoetherianRing`.

Nothing here uses flatness or distributivity of the chart ideals.
-/

namespace VasiuICM

namespace FamilyChartEqualizer

universe u v w

variable {R : Type u} [CommRing R] {ι : Type v}
variable {B : ι → Type w} [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
variable {Q : ι → ι → Type w} [∀ i j, CommRing (Q i j)] [∀ i j, Algebra R (Q i j)]
variable {rl : ∀ i j, B i →ₐ[R] Q i j} {rr : ∀ i j, B j →ₐ[R] Q i j}

/-- **Ambient Milnor data** for the `n`-chart diagram `(B, Q, rl, rr)` with
chart ideals `I`.

An ambient global algebra `A` together with overlap-compatible chart quotient
maps, subject to the two Milnor conditions:

* `lift`: a chart element which dies on the overlaps with a given finite set of
  charts is the value of an ambient element that dies on those charts;
* `kernelSplit`: an ambient element dying on chart `i` differs, by an element
  of `I i · A`, from one dying on *every* chart.

Together with `chartAnnihilates` — chart `i` really is an algebra over
`R ⧸ I i` — this is everything the `n`-chart descent needs. -/
structure AmbientMilnorData (B : ι → Type w) [∀ i, CommRing (B i)]
    [∀ i, Algebra R (B i)]
    (Q : ι → ι → Type w) [∀ i j, CommRing (Q i j)] [∀ i j, Algebra R (Q i j)]
    (rl : ∀ i j, B i →ₐ[R] Q i j) (rr : ∀ i j, B j →ₐ[R] Q i j)
    (I : ι → Ideal R) (A : Type w) [CommRing A] [Algebra R A] where
  /-- The ambient chart quotient maps. -/
  chartMap : ∀ i, A →ₐ[R] B i
  /-- They agree on every pairwise overlap. -/
  compatible : AmbientCompatibility B Q rl rr chartMap
  /-- Milnor lifting: chart elements vanishing on the overlaps with a finite
  set of charts lift to the ambient without disturbing those charts. -/
  lift : ∀ (b : ι) (s : Finset ι) (c : B b),
    (∀ j ∈ s, rr j b c = 0) →
    ∃ a : A, (∀ j ∈ s, chartMap j a = 0) ∧ chartMap b a = c
  /-- Chart `i` is an algebra over `R ⧸ I i`. -/
  chartAnnihilates : ∀ (i : ι) (r : R), r ∈ I i → algebraMap R (B i) r = 0
  /-- The ideal-theoretic Milnor condition on the ambient chart kernels. -/
  kernelSplit : ∀ (i : ι) (a : A), chartMap i a = 0 →
    ∃ b ∈ I i • (⊤ : Submodule R A), ∀ j, chartMap j (a - b) = 0

namespace AmbientMilnorData

variable {I : ι → Ideal R} {A : Type w} [CommRing A] [Algebra R A]
variable (D : AmbientMilnorData B Q rl rr I A)

/-- Each ambient chart quotient map is surjective: this is the empty-set case
of the lifting condition. -/
theorem chartMap_surjective (i : ι) : Function.Surjective (D.chartMap i) := by
  intro c
  obtain ⟨a, -, ha⟩ := D.lift i ∅ c (by simp)
  exact ⟨a, ha⟩

/-- The ambient coordinate map onto the `n`-chart equalizer. -/
def ambientMap : A →ₐ[R] Equalizer B Q rl rr :=
  FamilyChartEqualizer.ambientMap D.compatible

@[simp]
theorem evaluate_ambientMap (a : A) (i : ι) :
    evaluate B Q rl rr i (D.ambientMap a) = D.chartMap i a :=
  rfl

/-- The ambient coordinate map is surjective. -/
theorem ambientMap_surjective [Fintype ι] [DecidableEq ι] :
    Function.Surjective D.ambientMap :=
  FamilyChartEqualizer.ambientMap_surjective_of_kernel_lifting D.compatible D.lift

/-- Its kernel is the intersection of the ambient chart kernels. -/
theorem ker_ambientMap :
    RingHom.ker D.ambientMap.toRingHom = ⨅ i, RingHom.ker (D.chartMap i).toRingHom :=
  FamilyChartEqualizer.ker_ambientMap D.compatible

include D in
/-- **First Milnor obligation.**  The chart evaluations of the equalizer are
surjective. -/
theorem evaluate_surjective (i : ι) :
    Function.Surjective (evaluate B Q rl rr i) :=
  FamilyChartEqualizer.evaluate_surjective_of_ambient D.compatible
    D.chartMap_surjective i

include D in
/-- **Second Milnor obligation.**  The kernel of the chart evaluation is
exactly `I i` times the equalizer. -/
theorem ker_evaluate [Fintype ι] [DecidableEq ι] (i : ι) :
    LinearMap.ker (evaluate B Q rl rr i).toLinearMap =
      I i • (⊤ : Submodule R (Equalizer B Q rl rr)) :=
  FamilyChartEqualizer.ker_evaluate_eq_smul I i D.compatible D.ambientMap_surjective
    (D.chartAnnihilates i) (D.kernelSplit i)

include D in
/-- **Finite type of the `n`-chart coordinate equalizer.**  It is a quotient of
the ambient algebra, so finite type of the latter suffices.  For two charts
this was proved by hand from the two-ideal pullback presentation. -/
theorem finiteType [Fintype ι] [DecidableEq ι] [Algebra.FiniteType R A] :
    Algebra.FiniteType R (Equalizer B Q rl rr) :=
  Algebra.FiniteType.of_surjective D.ambientMap D.ambientMap_surjective

include D in
/-- The `n`-chart coordinate equalizer is noetherian over a noetherian base
with a finite-type ambient algebra. -/
theorem isNoetherianRing [Fintype ι] [DecidableEq ι] [IsNoetherianRing R]
    [Algebra.FiniteType R A] : IsNoetherianRing (Equalizer B Q rl rr) :=
  letI := D.finiteType
  Algebra.FiniteType.isNoetherianRing R (Equalizer B Q rl rr)

end AmbientMilnorData

end FamilyChartEqualizer

end VasiuICM
