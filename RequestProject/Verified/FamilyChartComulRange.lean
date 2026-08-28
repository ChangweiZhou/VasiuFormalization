import RequestProject.Verified.FamilyChartHopfDescent
import RequestProject.Verified.FamilyChartCoassoc
import RequestProject.Verified.FamilyBaseChangePatching

/-!
# The comultiplication range condition from `n`-chart patching

Tensor descent for the `n`-chart coordinate equalizer `E` splits into two
halves.  The uniqueness half is already unconditional for a flat `E` over a
finite exhaustive closed cover
(`FamilyChartEqualizer.comulEffectivity_of_inRange_of_flat`).  The remaining
input is the **range condition**: every chartwise comultiplication family must
be the chart evaluation of a *single* global tensor `z : E ⊗[R] E`.  Until now
that condition was only discharged from an ambient comultiplication
(`FamilyChartEqualizer.comulInRange_of_ambientComul`).

This file discharges it from patching instead.  The chartwise
comultiplications, read through comparison maps into the chart base changes
`(R ⧸ I i) ⊗[R] (E ⊗[R] E)`, form a family of chart elements; if that family
agrees on the pairwise overlaps, `n`-chart Milnor patching in the base-change
presentation (`FamilyBaseChangePatching.exists_tmul_of_compatible`) produces
the global tensor.  So over a base whose ideal lattice satisfies the
distributivity law of `n`-fold patching — by
`Ideal.sup_inf_le_iff_preValuationRing_localization` exactly an arithmetical
base — the range condition follows from *overlap compatibility* of the chart
comultiplications, with no ambient comultiplication and no ambient algebra at
all.

Contents:

* `TensorTargetDescent.comultiplicationInRange_of_patching` — the
  base-independent form;
* `CrossBaseTensorDescent.comultiplicationInRange_of_patching` and
  `…_of_comparisonEquiv` — the native cross-base form, the second one for
  comparison maps that are additive equivalences (then the chart lift is
  canonical);
* `FamilyChartEqualizer.comulInRange_of_patching`,
  `comulEffectivity_of_patching` — the two halves combined for the `n`-chart
  coordinate equalizer: over a finite exhaustive closed cover satisfying the
  distributivity law, a flat equalizer with overlap-compatible chart
  comultiplications has a unique descended comultiplication.
-/

open scoped TensorProduct

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 800000

namespace VasiuICM

universe uR uI uE uS uB uT

namespace TensorTargetDescent

variable {R : Type uR} [CommRing R] {ι : Type uI} [Fintype ι]
variable (B : ι → Type uB) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
variable (T : ι → Type uT) [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
variable (E : Type uE) [CommRing E] [Algebra R E]
variable (ev : ∀ i, E →ₐ[R] B i)
variable (tensorEval : ∀ i, E ⊗[R] E →ₐ[R] T i)
variable (localComul : ∀ i, B i →ₐ[R] T i)

/-- **The range condition from `n`-chart patching.**  Let `E` be flat over a
finite family of ideals satisfying the distributivity law of `n`-fold
patching, and suppose the chart tensor evaluations factor through the chart
base changes of `E ⊗[R] E`.  If every chartwise comultiplication has a chart
base-change lift and these lifts agree on all pairwise overlaps, then the
comultiplication range condition holds. -/
theorem comultiplicationInRange_of_patching [Module.Flat R E] (I : ι → Ideal R)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))
    (comparison : ∀ i : ι, (R ⧸ I i) ⊗[R] (E ⊗[R] E) →+ T i)
    (hfactor : ∀ (i : ι) (z : E ⊗[R] E),
      tensorEval i z = comparison i ((1 : R ⧸ I i) ⊗ₜ[R] z))
    (lift : E → ∀ i : ι, (R ⧸ I i) ⊗[R] (E ⊗[R] E))
    (hlift : ∀ (a : E) (i : ι), comparison i (lift a i) = localComul i (ev i a))
    (hcompat : ∀ (a : E) (i j : ι),
      FamilyBaseChangePatching.overlapLeft I (E ⊗[R] E) i j (lift a i) =
        FamilyBaseChangePatching.overlapRight I (E ⊗[R] E) i j (lift a j)) :
    ComultiplicationInRange B T E ev tensorEval localComul := by
  intro a
  obtain ⟨z, hz⟩ :=
    FamilyBaseChangePatching.exists_tmul_of_compatible (M := E ⊗[R] E) I hdist
      (lift a) (hcompat a)
  refine ⟨z, fun i => ?_⟩
  rw [hfactor i z, hz i, hlift a i]

end TensorTargetDescent

namespace CrossBaseTensorDescent

variable {R : Type uR} [CommRing R] {ι : Type uI} [Fintype ι]
variable (S : ι → Type uS) [∀ i, CommRing (S i)]
variable (B : ι → Type uB) [∀ i, CommRing (B i)]
variable [∀ i, Algebra (S i) (B i)]
variable (E : Type uE) [CommRing E] [Algebra R E]
variable (baseMap : ∀ i, R →+* S i)
variable (ev : ∀ i, ScalarExtensionAlgHom R (S i) E (B i) (baseMap i))
variable (localComul : ∀ i, B i →ₐ[S i] B i ⊗[S i] B i)

/-- **The range condition from `n`-chart patching, native chart tensor
squares.**  The cross-base form of
`TensorTargetDescent.comultiplicationInRange_of_patching`: the chart tensor
square is taken over the chart base `S i`, not over the global base. -/
theorem comultiplicationInRange_of_patching [Module.Flat R E] (I : ι → Ideal R)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))
    (comparison : ∀ i : ι,
      (R ⧸ I i) ⊗[R] (E ⊗[R] E) →+ B i ⊗[S i] B i)
    (hfactor : ∀ (i : ι) (z : E ⊗[R] E),
      tensorEvaluation S B E baseMap ev i z = comparison i ((1 : R ⧸ I i) ⊗ₜ[R] z))
    (lift : E → ∀ i : ι, (R ⧸ I i) ⊗[R] (E ⊗[R] E))
    (hlift : ∀ (a : E) (i : ι), comparison i (lift a i) = localComul i (ev i a))
    (hcompat : ∀ (a : E) (i j : ι),
      FamilyBaseChangePatching.overlapLeft I (E ⊗[R] E) i j (lift a i) =
        FamilyBaseChangePatching.overlapRight I (E ⊗[R] E) i j (lift a j)) :
    ComultiplicationInRange S B E baseMap ev localComul := by
  intro a
  obtain ⟨z, hz⟩ :=
    FamilyBaseChangePatching.exists_tmul_of_compatible (M := E ⊗[R] E) I hdist
      (lift a) (hcompat a)
  refine ⟨z, fun i => ?_⟩
  rw [hfactor i z, hz i, hlift a i]

/-- **The range condition for comparison equivalences.**  If each chart tensor
square is *identified* with the chart base change of `E ⊗[R] E`, the chart
lift of a comultiplication family is canonical, and the only remaining input
is its overlap compatibility. -/
theorem comultiplicationInRange_of_comparisonEquiv [Module.Flat R E] (I : ι → Ideal R)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))
    (comparison : ∀ i : ι,
      (R ⧸ I i) ⊗[R] (E ⊗[R] E) ≃+ B i ⊗[S i] B i)
    (hfactor : ∀ (i : ι) (z : E ⊗[R] E),
      tensorEvaluation S B E baseMap ev i z = comparison i ((1 : R ⧸ I i) ⊗ₜ[R] z))
    (hcompat : ∀ (a : E) (i j : ι),
      FamilyBaseChangePatching.overlapLeft I (E ⊗[R] E) i j
          ((comparison i).symm (localComul i (ev i a))) =
        FamilyBaseChangePatching.overlapRight I (E ⊗[R] E) i j
          ((comparison j).symm (localComul j (ev j a)))) :
    ComultiplicationInRange S B E baseMap ev localComul :=
  comultiplicationInRange_of_patching S B E baseMap ev localComul I hdist
    (fun i => (comparison i).toAddMonoidHom) hfactor
    (fun a i => (comparison i).symm (localComul i (ev i a)))
    (fun _ i => (comparison i).apply_symm_apply _) hcompat

/-- **The range condition is exactly overlap-compatible chart liftability.**
For a flat `E` over a family of ideals satisfying the distributivity law of
`n`-fold patching, the comultiplication range condition holds if and only if
the chart comultiplications admit chart base-change lifts agreeing on all
pairwise overlaps.  The forward direction needs neither flatness nor
distributivity: the chart family of a global tensor is always compatible. -/
theorem comultiplicationInRange_iff_exists_compatible_lift [Module.Flat R E]
    (I : ι → Ideal R)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))
    (comparison : ∀ i : ι,
      (R ⧸ I i) ⊗[R] (E ⊗[R] E) →+ B i ⊗[S i] B i)
    (hfactor : ∀ (i : ι) (z : E ⊗[R] E),
      tensorEvaluation S B E baseMap ev i z = comparison i ((1 : R ⧸ I i) ⊗ₜ[R] z)) :
    ComultiplicationInRange S B E baseMap ev localComul ↔
      ∃ lift : E → ∀ i : ι, (R ⧸ I i) ⊗[R] (E ⊗[R] E),
        (∀ (a : E) (i : ι), comparison i (lift a i) = localComul i (ev i a)) ∧
          ∀ (a : E) (i j : ι),
            FamilyBaseChangePatching.overlapLeft I (E ⊗[R] E) i j (lift a i) =
              FamilyBaseChangePatching.overlapRight I (E ⊗[R] E) i j (lift a j) := by
  classical
  refine ⟨fun h => ?_, fun ⟨lift, hlift, hcompat⟩ =>
    comultiplicationInRange_of_patching S B E baseMap ev localComul I hdist comparison
      hfactor lift hlift hcompat⟩
  choose z hz using h
  refine ⟨fun a i => (1 : R ⧸ I i) ⊗ₜ[R] z a, fun a i => ?_, fun _ _ _ => rfl⟩
  rw [← hfactor i (z a), hz a i]

end CrossBaseTensorDescent

namespace FamilyChartEqualizer

variable {R : Type uR} [CommRing R] {ι : Type uI} [Fintype ι]
variable (I : ι → Ideal R)
variable (B : ι → Type uB) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
variable (Q : ι → ι → Type uB) [∀ i j, CommRing (Q i j)] [∀ i j, Algebra R (Q i j)]
variable (rl : ∀ i j, B i →ₐ[R] Q i j) (rr : ∀ i j, B j →ₐ[R] Q i j)
variable [∀ i, Algebra (R ⧸ I i) (B i)] [∀ i, IsScalarTower R (R ⧸ I i) (B i)]
variable (localComul : ∀ i, B i →ₐ[R ⧸ I i] B i ⊗[R ⧸ I i] B i)

local notation "𝔈" => Equalizer B Q rl rr

/-- **The range condition of the `n`-chart coordinate equalizer from
patching.**  No ambient algebra and no ambient comultiplication are used: the
input is flatness of the equalizer, the distributivity law of the chart ideals,
and overlap compatibility of the chart comultiplications read in the chart base
changes of `𝔈 ⊗[R] 𝔈`. -/
theorem comulInRange_of_patching [Module.Flat R 𝔈]
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))
    (comparison : ∀ i : ι, (R ⧸ I i) ⊗[R] (𝔈 ⊗[R] 𝔈) →+ B i ⊗[R ⧸ I i] B i)
    (hfactor : ∀ (i : ι) (z : 𝔈 ⊗[R] 𝔈),
      CrossBaseTensorDescent.tensorEvaluation (fun i => R ⧸ I i) B 𝔈
          (fun i => Ideal.Quotient.mk (I i)) (chartScalarEvaluation I B Q rl rr) i z =
        comparison i ((1 : R ⧸ I i) ⊗ₜ[R] z))
    (lift : 𝔈 → ∀ i : ι, (R ⧸ I i) ⊗[R] (𝔈 ⊗[R] 𝔈))
    (hlift : ∀ (a : 𝔈) (i : ι),
      comparison i (lift a i) = localComul i (a.1 i))
    (hcompat : ∀ (a : 𝔈) (i j : ι),
      FamilyBaseChangePatching.overlapLeft I (𝔈 ⊗[R] 𝔈) i j (lift a i) =
        FamilyBaseChangePatching.overlapRight I (𝔈 ⊗[R] 𝔈) i j (lift a j)) :
    ComulInRange I B Q rl rr localComul :=
  CrossBaseTensorDescent.comultiplicationInRange_of_patching (fun i => R ⧸ I i) B 𝔈
    (fun i => Ideal.Quotient.mk (I i)) (chartScalarEvaluation I B Q rl rr) localComul
    I hdist comparison hfactor lift hlift hcompat

/-- **Unique tensor effectivity of the `n`-chart coordinate equalizer from
patching.**  Over a finite exhaustive closed cover whose ideals satisfy the
distributivity law of `n`-fold patching, a flat coordinate equalizer whose
chart comultiplications have overlap-compatible chart base-change lifts has a
unique descended comultiplication. -/
theorem comulEffectivity_of_patching [Module.Flat R 𝔈]
    (hbot : (⨅ i, I i) = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))
    (comparison : ∀ i : ι, (R ⧸ I i) ⊗[R] (𝔈 ⊗[R] 𝔈) →+ B i ⊗[R ⧸ I i] B i)
    (hinjective : ∀ i, Function.Injective (comparison i))
    (hfactor : ∀ (i : ι) (z : 𝔈 ⊗[R] 𝔈),
      CrossBaseTensorDescent.tensorEvaluation (fun i => R ⧸ I i) B 𝔈
          (fun i => Ideal.Quotient.mk (I i)) (chartScalarEvaluation I B Q rl rr) i z =
        comparison i ((1 : R ⧸ I i) ⊗ₜ[R] z))
    (lift : 𝔈 → ∀ i : ι, (R ⧸ I i) ⊗[R] (𝔈 ⊗[R] 𝔈))
    (hlift : ∀ (a : 𝔈) (i : ι),
      comparison i (lift a i) = localComul i (a.1 i))
    (hcompat : ∀ (a : 𝔈) (i j : ι),
      FamilyBaseChangePatching.overlapLeft I (𝔈 ⊗[R] 𝔈) i j (lift a i) =
        FamilyBaseChangePatching.overlapRight I (𝔈 ⊗[R] 𝔈) i j (lift a j)) :
    ComulEffectivity I B Q rl rr localComul :=
  comulEffectivity_of_inRange_of_flat I B Q rl rr localComul hbot comparison hinjective
    hfactor
    (comulInRange_of_patching I B Q rl rr localComul hdist comparison hfactor lift hlift
      hcompat)

end FamilyChartEqualizer

/-! ## The range condition of the `n`-chart equalizer from Milnor patching -/

namespace FamilyChartEqualizer

variable {R : Type uR} [CommRing R] {ι : Type uI} [Fintype ι]
variable (I : ι → Ideal R)
variable (B : ι → Type uB) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
variable [∀ i, HopfAlgebra (R ⧸ I i) (B i)] [∀ i, IsScalarTower R (R ⧸ I i) (B i)]
variable (Q : ι → ι → Type uB) [∀ i j, CommRing (Q i j)] [∀ i j, Algebra R (Q i j)]
variable (rl : ∀ i j, B i →ₐ[R] Q i j) (rr : ∀ i j, B j →ₐ[R] Q i j)

local notation "𝔈" => Equalizer B Q rl rr

/-- The chart tensor comparison, as an additive equivalence, under Milnor
patching of the chart evaluations. -/
noncomputable def nativeTensorEquiv
    (hbij : ∀ i, Function.Bijective (chartComparison I B Q rl rr i)) (i : ι) :
    ((R ⧸ I i) ⊗[R] (𝔈 ⊗[R] 𝔈)) ≃+ B i ⊗[R ⧸ I i] B i :=
  AddEquiv.ofBijective (nativeTensorComparisonAdd I B Q rl rr i)
    (nativeTensorComparisonAdd_bijective I B Q rl rr i (hbij i))

theorem nativeTensorEquiv_apply
    (hbij : ∀ i, Function.Bijective (chartComparison I B Q rl rr i)) (i : ι)
    (x : (R ⧸ I i) ⊗[R] (𝔈 ⊗[R] 𝔈)) :
    nativeTensorEquiv I B Q rl rr hbij i x =
      nativeTensorComparisonAdd I B Q rl rr i x := rfl

/-- The canonical chart base-change lift of a chart comultiplication. -/
noncomputable def chartComulLift
    (hbij : ∀ i, Function.Bijective (chartComparison I B Q rl rr i))
    (a : 𝔈) (i : ι) : (R ⧸ I i) ⊗[R] (𝔈 ⊗[R] 𝔈) :=
  (nativeTensorEquiv I B Q rl rr hbij i).symm (chartComul I B i (a.1 i))

@[simp]
theorem nativeTensorComparisonAdd_chartComulLift
    (hbij : ∀ i, Function.Bijective (chartComparison I B Q rl rr i)) (a : 𝔈) (i : ι) :
    nativeTensorComparisonAdd I B Q rl rr i (chartComulLift I B Q rl rr hbij a i) =
      chartComul I B i (a.1 i) := by
  rw [chartComulLift, ← nativeTensorEquiv_apply I B Q rl rr hbij i,
    AddEquiv.apply_symm_apply]

/-- Overlap compatibility of the canonical chart comultiplication lifts. -/
def ComulOverlapCompatible
    (hbij : ∀ i, Function.Bijective (chartComparison I B Q rl rr i)) : Prop :=
  ∀ (a : 𝔈) (i j : ι),
    FamilyBaseChangePatching.overlapLeft I (𝔈 ⊗[R] 𝔈) i j
        (chartComulLift I B Q rl rr hbij a i) =
      FamilyBaseChangePatching.overlapRight I (𝔈 ⊗[R] 𝔈) i j
        (chartComulLift I B Q rl rr hbij a j)

/-- **The range condition from Milnor patching and overlap compatibility.**
Under Milnor patching of the chart evaluations the chart tensor comparisons
are bijective, so the chart comultiplications have canonical chart
base-change lifts; if those lifts agree on the pairwise overlaps, then over a
base satisfying the distributivity law of `n`-fold patching the range
condition holds for a flat equalizer. -/
theorem comulInRange_of_overlapCompatible [Module.Flat R 𝔈]
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))
    (hbij : ∀ i, Function.Bijective (chartComparison I B Q rl rr i))
    (hcompat : ComulOverlapCompatible I B Q rl rr hbij) :
    ComulInRange I B Q rl rr (chartComul I B) :=
  comulInRange_of_patching I B Q rl rr (chartComul I B) hdist
    (fun i => nativeTensorComparisonAdd I B Q rl rr i)
    (fun i z => (nativeTensorComparisonAdd_one_tmul I B Q rl rr i z).symm)
    (chartComulLift I B Q rl rr hbij)
    (fun a i => nativeTensorComparisonAdd_chartComulLift I B Q rl rr hbij a i)
    hcompat

/-- **Unique tensor effectivity from Milnor patching and overlap
compatibility.**  Over a finite exhaustive closed cover satisfying the
distributivity law of `n`-fold patching, a flat coordinate equalizer whose
chart evaluations are Milnor and whose chart comultiplication lifts agree on
the overlaps has a unique descended comultiplication. -/
theorem comulEffectivity_of_overlapCompatible [Module.Flat R 𝔈]
    (hbot : (⨅ i, I i) = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))
    (hbij : ∀ i, Function.Bijective (chartComparison I B Q rl rr i))
    (hcompat : ComulOverlapCompatible I B Q rl rr hbij) :
    ComulEffectivity I B Q rl rr (chartComul I B) :=
  comulEffectivity_of_inRange_of_milnor I B Q rl rr hbot hbij
    (comulInRange_of_overlapCompatible I B Q rl rr hdist hbij hcompat)

/-- **Overlap compatibility is necessary.**  If the range condition holds, the
canonical chart lifts are the chart family of a global tensor, hence agree on
every pairwise overlap.  No flatness and no distributivity are used. -/
theorem comulOverlapCompatible_of_comulInRange
    (hbij : ∀ i, Function.Bijective (chartComparison I B Q rl rr i))
    (hrange : ComulInRange I B Q rl rr (chartComul I B)) :
    ComulOverlapCompatible I B Q rl rr hbij := by
  intro a i j
  obtain ⟨z, hz⟩ := hrange a
  have key : ∀ k : ι,
      chartComulLift I B Q rl rr hbij a k = (1 : R ⧸ I k) ⊗ₜ[R] z := by
    intro k
    refine (nativeTensorEquiv I B Q rl rr hbij k).injective ?_
    rw [nativeTensorEquiv_apply, nativeTensorEquiv_apply,
      nativeTensorComparisonAdd_chartComulLift, nativeTensorComparisonAdd_one_tmul]
    exact (hz k).symm
  rw [key i, key j]
  rfl

/-- **The range condition of the `n`-chart equalizer is exactly overlap
compatibility.**  For a flat coordinate equalizer with Milnor chart
evaluations over a base satisfying the distributivity law of `n`-fold
patching, the existence half of tensor descent holds if and only if the
canonical chart comultiplication lifts agree on the pairwise overlaps. -/
theorem comulInRange_iff_overlapCompatible [Module.Flat R 𝔈]
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))
    (hbij : ∀ i, Function.Bijective (chartComparison I B Q rl rr i)) :
    ComulInRange I B Q rl rr (chartComul I B) ↔
      ComulOverlapCompatible I B Q rl rr hbij :=
  ⟨comulOverlapCompatible_of_comulInRange I B Q rl rr hbij,
    comulInRange_of_overlapCompatible I B Q rl rr hdist hbij⟩

/-- **Overlap compatibility from overlap comparisons.**  Suppose each pairwise
overlap carries a target `Tov i j` receiving the overlap base change of the
global tensor square injectively, and receiving the two chart tensor squares
compatibly with the overlap comparison.  If the two chart comultiplications of
every element of the equalizer agree in that target — which is what it means
for the chart restrictions to respect the comultiplication — then the
canonical chart lifts agree on the overlaps. -/
theorem comulOverlapCompatible_of_overlapComparison
    (hbij : ∀ i, Function.Bijective (chartComparison I B Q rl rr i))
    {Tov : ι → ι → Type uT} [∀ i j, AddCommGroup (Tov i j)]
    (oc : ∀ i j, ((R ⧸ (I i ⊔ I j)) ⊗[R] (𝔈 ⊗[R] 𝔈)) →+ Tov i j)
    (hocinj : ∀ i j, Function.Injective (oc i j))
    (restrLeft : ∀ i j, (B i ⊗[R ⧸ I i] B i) →+ Tov i j)
    (restrRight : ∀ i j, (B j ⊗[R ⧸ I j] B j) →+ Tov i j)
    (hnatLeft : ∀ (i j : ι) (x : (R ⧸ I i) ⊗[R] (𝔈 ⊗[R] 𝔈)),
      oc i j (FamilyBaseChangePatching.overlapLeft I (𝔈 ⊗[R] 𝔈) i j x) =
        restrLeft i j (nativeTensorComparisonAdd I B Q rl rr i x))
    (hnatRight : ∀ (i j : ι) (y : (R ⧸ I j) ⊗[R] (𝔈 ⊗[R] 𝔈)),
      oc i j (FamilyBaseChangePatching.overlapRight I (𝔈 ⊗[R] 𝔈) i j y) =
        restrRight i j (nativeTensorComparisonAdd I B Q rl rr j y))
    (hcomul : ∀ (a : 𝔈) (i j : ι),
      restrLeft i j (chartComul I B i (a.1 i)) =
        restrRight i j (chartComul I B j (a.1 j))) :
    ComulOverlapCompatible I B Q rl rr hbij := by
  intro a i j
  refine hocinj i j ?_
  rw [hnatLeft, hnatRight, nativeTensorComparisonAdd_chartComulLift,
    nativeTensorComparisonAdd_chartComulLift]
  exact hcomul a i j

/-- **The `n`-chart analogue of the two-chart range theorem.**  With overlap
comparisons available, the descended comultiplication of the `n`-chart
coordinate equalizer exists and is unique; the only input beyond the diagram
is the distributivity law of `n`-fold patching, which is automatic for two
charts. -/
theorem comulEffectivity_of_overlapComparison [Module.Flat R 𝔈]
    (hbot : (⨅ i, I i) = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))
    (hbij : ∀ i, Function.Bijective (chartComparison I B Q rl rr i))
    {Tov : ι → ι → Type uT} [∀ i j, AddCommGroup (Tov i j)]
    (oc : ∀ i j, ((R ⧸ (I i ⊔ I j)) ⊗[R] (𝔈 ⊗[R] 𝔈)) →+ Tov i j)
    (hocinj : ∀ i j, Function.Injective (oc i j))
    (restrLeft : ∀ i j, (B i ⊗[R ⧸ I i] B i) →+ Tov i j)
    (restrRight : ∀ i j, (B j ⊗[R ⧸ I j] B j) →+ Tov i j)
    (hnatLeft : ∀ (i j : ι) (x : (R ⧸ I i) ⊗[R] (𝔈 ⊗[R] 𝔈)),
      oc i j (FamilyBaseChangePatching.overlapLeft I (𝔈 ⊗[R] 𝔈) i j x) =
        restrLeft i j (nativeTensorComparisonAdd I B Q rl rr i x))
    (hnatRight : ∀ (i j : ι) (y : (R ⧸ I j) ⊗[R] (𝔈 ⊗[R] 𝔈)),
      oc i j (FamilyBaseChangePatching.overlapRight I (𝔈 ⊗[R] 𝔈) i j y) =
        restrRight i j (nativeTensorComparisonAdd I B Q rl rr j y))
    (hcomul : ∀ (a : 𝔈) (i j : ι),
      restrLeft i j (chartComul I B i (a.1 i)) =
        restrRight i j (chartComul I B j (a.1 j))) :
    ComulEffectivity I B Q rl rr (chartComul I B) :=
  comulEffectivity_of_overlapCompatible I B Q rl rr hbot hdist hbij
    (comulOverlapCompatible_of_overlapComparison I B Q rl rr hbij oc hocinj restrLeft
      restrRight hnatLeft hnatRight hcomul)

end FamilyChartEqualizer

end VasiuICM
