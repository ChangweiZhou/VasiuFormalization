import RequestProject.Verified.FamilyChartAmbientMilnor
import RequestProject.Verified.FamilyAlgebraPatching
import RequestProject.Verified.FamilyIdealDedekindDistributivity

/-!
# The base-change ambient Milnor datum

`FamilyChartEqualizer.AmbientMilnorData` bundles everything the `n`-chart
descent needs from an ambient algebra `A` mapping compatibly onto the charts:
overlap compatibility, the Milnor lifting condition, the fact that chart `i` is
an algebra over `R ⧸ I i`, and the kernel-splitting condition.  Up to now that
structure had to be *supplied*; this file **constructs** it, for the chart
diagram every ambient algebra carries tautologically — its own base changes.

For chart ideals `I : ι → Ideal R` and a flat `R`-algebra `A`, take

```
B i   = A ⧸ I i · A,        Q i j = A ⧸ (I i · A ⊔ I j · A)
```

with the canonical factor maps as restrictions.  Then
`baseChangeAmbientMilnorData` is an `AmbientMilnorData` for that diagram, on
the sole hypothesis that the chart ideals of the base satisfy the
distributivity law of `n`-fold patching — the same hypothesis the descent
already needs, and one which by
`FamilyIdealQuotientEqualizer.distributive_of_isDedekindDomain` and its
companions is automatic in many cases.

The Milnor lifting condition is exactly where the distributivity law is used:
`FamilyAlgebraPatching.chartIdeal_distributive` transfers it from the base to
the chart ideals of `A`, and lifting is then the statement that

```
(⨅ j ∈ s, I j · A) ⊔ I b · A = ⨅ j ∈ s, (I j · A ⊔ I b · A).
```

Consequently the whole `AmbientMilnorData` API applies: the ambient map onto
the coordinate equalizer is surjective, the chart evaluations are surjective
with kernels `I i • E`, and the equalizer inherits finite type and
noetherianity from `A`.
-/

namespace VasiuICM

namespace BaseChangeChartDiagram

open FamilyAlgebraPatching FamilyChartEqualizer

universe u v w

variable {R : Type u} [CommRing R] {ι : Type v} {A : Type w} [CommRing A] [Algebra R A]
variable (I : ι → Ideal R) (A)

/-- The `i`-th base-change chart algebra `A ⧸ I i · A`. -/
abbrev Chart (i : ι) : Type w := A ⧸ chartIdeal A I i

/-- The overlap algebra of the charts `i` and `j`. -/
abbrev Overlap (i j : ι) : Type w := A ⧸ (chartIdeal A I i ⊔ chartIdeal A I j)

variable {A}

/-- Restriction of the `i`-th chart to the overlap with the `j`-th. -/
noncomputable def restrLeft (i j : ι) : Chart A I i →ₐ[R] Overlap A I i j :=
  Ideal.Quotient.factorₐ R le_sup_left

/-- Restriction of the `j`-th chart to the overlap with the `i`-th. -/
noncomputable def restrRight (i j : ι) : Chart A I j →ₐ[R] Overlap A I i j :=
  Ideal.Quotient.factorₐ R le_sup_right

/-- The chart quotient maps of the ambient algebra. -/
noncomputable def chartMap (i : ι) : A →ₐ[R] Chart A I i :=
  Ideal.Quotient.mkₐ R (chartIdeal A I i)

@[simp]
theorem chartMap_apply (i : ι) (a : A) :
    chartMap I i a = Ideal.Quotient.mk (chartIdeal A I i) a := rfl

theorem chartMap_eq_zero_iff (i : ι) (a : A) :
    chartMap I i a = 0 ↔ a ∈ chartIdeal A I i :=
  Ideal.Quotient.eq_zero_iff_mem

/-- The chart quotient maps agree on every pairwise overlap. -/
theorem ambientCompatibility :
    AmbientCompatibility (Chart A I) (Overlap A I) (restrLeft I) (restrRight I)
      (chartMap I) := fun _ _ _ => rfl

/-- Chart `i` is an algebra over `R ⧸ I i`. -/
theorem chartAnnihilates (i : ι) (r : R) (hr : r ∈ I i) :
    algebraMap R (Chart A I i) r = 0 := by
  rw [show algebraMap R (Chart A I i) r
        = Ideal.Quotient.mk (chartIdeal A I i) (algebraMap R A r) from rfl,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_map_of_mem _ hr

/-- The kernel-splitting condition is trivial for base-change charts: an
ambient element dying on chart `i` already lies in `I i · A`. -/
theorem kernelSplit (i : ι) (a : A) (ha : chartMap I i a = 0) :
    ∃ b ∈ I i • (⊤ : Submodule R A), ∀ j, chartMap I j (a - b) = 0 := by
  refine ⟨a, ?_, fun j => by rw [sub_self, map_zero]⟩
  have : a ∈ Submodule.restrictScalars R (chartIdeal A I i) :=
    (chartMap_eq_zero_iff I i a).mp ha
  rwa [chartIdeal_restrictScalars] at this

variable [Module.Flat R A]

/-- **The Milnor lifting condition for base-change charts.**  A chart element
vanishing on the overlaps with a finite set of charts lifts to an ambient
element vanishing on those charts.  This is precisely the distributivity law
for the chart ideals of `A`. -/
theorem lift (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))
    (b : ι) (s : Finset ι) (c : Chart A I b)
    (hc : ∀ j ∈ s, restrRight I j b c = 0) :
    ∃ a : A, (∀ j ∈ s, chartMap I j a = 0) ∧ chartMap I b a = c := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hmem : x ∈ ⨅ j ∈ s, (chartIdeal A I j ⊔ chartIdeal A I b) :=
    (Submodule.mem_iInf _).2 fun j => (Submodule.mem_iInf _).2 fun hj => by
      have hzero := hc j hj
      rwa [show restrRight I j b (Ideal.Quotient.mk (chartIdeal A I b) x)
            = Ideal.Quotient.mk (chartIdeal A I j ⊔ chartIdeal A I b) x from rfl,
        Ideal.Quotient.eq_zero_iff_mem] at hzero
  rw [← chartIdeal_distributive I hdist b s] at hmem
  obtain ⟨a, ha, y, hy, hxy⟩ := Submodule.mem_sup.mp hmem
  refine ⟨a, fun j hj => ?_, ?_⟩
  · rw [chartMap_eq_zero_iff]
    have := (Submodule.mem_iInf _).mp ha j
    exact (Submodule.mem_iInf _).mp this hj
  · have hax : a - x = -y := by rw [← hxy]; ring
    show Ideal.Quotient.mk (chartIdeal A I b) a = Ideal.Quotient.mk (chartIdeal A I b) x
    rw [Ideal.Quotient.eq, hax]
    exact Submodule.neg_mem _ hy

/-- **The base-change ambient Milnor datum.**  Every flat algebra over a base
whose chart ideals satisfy the distributivity law of `n`-fold patching is an
ambient Milnor algebra for its own family of base changes. -/
noncomputable def baseChangeAmbientMilnorData
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)) :
    AmbientMilnorData (Chart A I) (Overlap A I) (restrLeft I) (restrRight I) I A where
  chartMap := chartMap I
  compatible := ambientCompatibility I
  lift := lift I hdist
  chartAnnihilates := chartAnnihilates I
  kernelSplit := kernelSplit I

/-- The ambient coordinate map of the base-change datum is surjective. -/
theorem baseChangeAmbientMap_surjective [Fintype ι] [DecidableEq ι]
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)) :
    Function.Surjective (baseChangeAmbientMilnorData (A := A) I hdist).ambientMap :=
  AmbientMilnorData.ambientMap_surjective _

/-- The ambient coordinate map of the base-change datum is injective over an
exhaustive closed cover. -/
theorem baseChangeAmbientMap_injective [Fintype ι] (hbot : ⨅ i, I i = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)) :
    Function.Injective (baseChangeAmbientMilnorData (A := A) I hdist).ambientMap := by
  intro x y hxy
  refine eq_of_forall_sub_mem_chartIdeal I hbot fun i => ?_
  have hi : chartMap I i x = chartMap I i y :=
    congrArg (fun e => FamilyChartEqualizer.evaluate _ _ _ _ i e) hxy
  rw [← sub_eq_zero, ← map_sub] at hi
  exact (chartMap_eq_zero_iff I i _).mp hi

/-- **A flat algebra is the coordinate equalizer of its own base changes.**
This is `n`-chart Milnor patching in equalizer form, obtained from the ambient
Milnor datum. -/
noncomputable def baseChangeEqualizerEquiv [Fintype ι] [DecidableEq ι]
    (hbot : ⨅ i, I i = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)) :
    A ≃ₐ[R] FamilyChartEqualizer.Equalizer (Chart A I) (Overlap A I)
      (restrLeft I) (restrRight I) :=
  AlgEquiv.ofBijective (baseChangeAmbientMilnorData (A := A) I hdist).ambientMap
    ⟨baseChangeAmbientMap_injective I hbot hdist,
      baseChangeAmbientMap_surjective I hdist⟩

/-- **Over a Dedekind base every flat algebra is an ambient Milnor algebra for
its own base changes**, for an arbitrary family of chart ideals: the
distributivity hypothesis is discharged by
`FamilyIdealQuotientEqualizer.distributive_of_isDedekindDomain`. -/
noncomputable def dedekindBaseChangeAmbientMilnorData [IsDedekindDomain R] :
    AmbientMilnorData (Chart A I) (Overlap A I) (restrLeft I) (restrRight I) I A :=
  baseChangeAmbientMilnorData I
    (FamilyIdealQuotientEqualizer.distributive_of_isDedekindDomain I)

end BaseChangeChartDiagram

end VasiuICM
