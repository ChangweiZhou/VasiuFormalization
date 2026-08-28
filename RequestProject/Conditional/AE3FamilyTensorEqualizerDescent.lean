import RequestProject.Conditional.AE3TensorEqualizerHopfDescent
import RequestProject.Verified.FamilyFlatJointInjectivity

/-!
# `n`-chart tensor descent for the coordinate equalizer

`AE3TensorEqualizerHopfDescent` states unique tensor effectivity for an
arbitrary index type, but derives its uniqueness half only for a **two**-chart
closed cover (`tensorEvaluationsJointlyInjective_of_twoIdeal_flat`).  This file
supplies the `n`-chart uniqueness half, for both the base-independent target
family (`TensorTargetDescent`) and the native cross-base chart tensor squares
(`CrossBaseTensorDescent`).

The input is exactly the same as in the two-chart case: flatness of the
coordinate algebra `E` over the global base, an exhaustive closed cover
`⨅ i, I i = ⊥`, and injective comparison maps from the ordinary quotient base
changes `(R ⧸ I i) ⊗[R] (E ⊗[R] E)` into the chart tensor targets.  No
distributivity hypothesis is needed for uniqueness: only the existence half of
patching requires it.
-/

namespace VasiuICM

universe uR uI uA

open scoped TensorProduct

namespace TensorTargetDescent

universe uE uJ uB uT

variable {R : Type uR} [CommRing R]
variable {J : Type uJ}
variable (B : J → Type uB) [∀ j, CommRing (B j)] [∀ j, Algebra R (B j)]
variable (T : J → Type uT) [∀ j, CommRing (T j)] [∀ j, Algebra R (T j)]
variable (E : Type uE) [CommRing E] [Algebra R E]
variable (ev : ∀ j, E →ₐ[R] B j)
variable (tensorEval : ∀ j, E ⊗[R] E →ₐ[R] T j)
variable (localComul : ∀ j, B j →ₐ[R] T j)

/-- **`n`-chart joint injectivity of the tensor evaluations.**  For a finite
exhaustive closed cover `⨅ i, I i = ⊥` of the global base and a flat
coordinate algebra `E`, the chart tensor evaluations are jointly injective as
soon as each of them factors injectively through the ordinary quotient base
change. -/
theorem tensorEvaluationsJointlyInjective_of_family_flat
    {ι : Type*} [Fintype ι] (I : ι → Ideal R) (hbot : (⨅ i, I i) = ⊥)
    (chart : ι → J) [Module.Flat R E]
    (comparison : ∀ i : ι, (R ⧸ I i) ⊗[R] (E ⊗[R] E) →+ T (chart i))
    (hinjective : ∀ i, Function.Injective (comparison i))
    (hfactor : ∀ (i : ι) (z : E ⊗[R] E),
      tensorEval (chart i) z = comparison i ((1 : R ⧸ I i) ⊗ₜ[R] z)) :
    TensorEvaluationsJointlyInjective T E tensorEval := by
  intro z w hzw
  refine FamilyFlatDescent.chartFamilyMap_injective (M := E ⊗[R] E) I hbot (funext fun i => ?_)
  simp only [FamilyFlatDescent.chartFamilyMap_apply]
  exact hinjective i ((hfactor i z).symm.trans ((hzw (chart i)).trans (hfactor i w)))

/-- The `n`-chart constructor for unique tensor effectivity: existence of the
comultiplication lift plus flatness over an exhaustive closed cover. -/
theorem effectivity_of_inRange_of_family_flat
    {ι : Type*} [Fintype ι] (I : ι → Ideal R) (hbot : (⨅ i, I i) = ⊥)
    (chart : ι → J) [Module.Flat R E]
    (comparison : ∀ i : ι, (R ⧸ I i) ⊗[R] (E ⊗[R] E) →+ T (chart i))
    (hinjective : ∀ i, Function.Injective (comparison i))
    (hfactor : ∀ (i : ι) (z : E ⊗[R] E),
      tensorEval (chart i) z = comparison i ((1 : R ⧸ I i) ⊗ₜ[R] z))
    (hrange : ComultiplicationInRange B T E ev tensorEval localComul) :
    Effectivity B T E ev tensorEval localComul :=
  effectivity_of_inRange_of_jointlyInjective B T E ev tensorEval localComul hrange
    (tensorEvaluationsJointlyInjective_of_family_flat T E tensorEval I hbot chart
      comparison hinjective hfactor)

end TensorTargetDescent

namespace CrossBaseTensorDescent

universe uE uJ uS uB

variable {R : Type uR} [CommRing R]
variable {J : Type uJ}
variable (S : J → Type uS) [∀ j, CommRing (S j)]
variable (B : J → Type uB) [∀ j, CommRing (B j)]
variable [∀ j, Algebra (S j) (B j)]
variable (E : Type uE) [CommRing E] [Algebra R E]
variable (baseMap : ∀ j, R →+* S j)
variable (ev : ∀ j, ScalarExtensionAlgHom R (S j) E (B j) (baseMap j))
variable (localComul : ∀ j, B j →ₐ[S j] B j ⊗[S j] B j)

/-- **`n`-chart joint injectivity for the native chart tensor squares.**  This
is the cross-base form: the chart tensor square `B j ⊗[S j] B j` is taken over
the chart base, not over the global base. -/
theorem tensorEvaluationsJointlyInjective_of_family_flat
    {ι : Type*} [Fintype ι] (I : ι → Ideal R) (hbot : (⨅ i, I i) = ⊥)
    (chart : ι → J) [Module.Flat R E]
    (comparison : ∀ i : ι,
      (R ⧸ I i) ⊗[R] (E ⊗[R] E) →+ B (chart i) ⊗[S (chart i)] B (chart i))
    (hinjective : ∀ i, Function.Injective (comparison i))
    (hfactor : ∀ (i : ι) (z : E ⊗[R] E),
      tensorEvaluation S B E baseMap ev (chart i) z =
        comparison i ((1 : R ⧸ I i) ⊗ₜ[R] z)) :
    TensorEvaluationsJointlyInjective S B E baseMap ev := by
  intro z w hzw
  refine FamilyFlatDescent.chartFamilyMap_injective (M := E ⊗[R] E) I hbot (funext fun i => ?_)
  simp only [FamilyFlatDescent.chartFamilyMap_apply]
  exact hinjective i ((hfactor i z).symm.trans ((hzw (chart i)).trans (hfactor i w)))

/-- The `n`-chart constructor for unique native-chart tensor effectivity. -/
theorem effectivity_of_inRange_of_family_flat
    {ι : Type*} [Fintype ι] (I : ι → Ideal R) (hbot : (⨅ i, I i) = ⊥)
    (chart : ι → J) [Module.Flat R E]
    (comparison : ∀ i : ι,
      (R ⧸ I i) ⊗[R] (E ⊗[R] E) →+ B (chart i) ⊗[S (chart i)] B (chart i))
    (hinjective : ∀ i, Function.Injective (comparison i))
    (hfactor : ∀ (i : ι) (z : E ⊗[R] E),
      tensorEvaluation S B E baseMap ev (chart i) z =
        comparison i ((1 : R ⧸ I i) ⊗ₜ[R] z))
    (hrange : ComultiplicationInRange S B E baseMap ev localComul) :
    Effectivity S B E baseMap ev localComul :=
  effectivity_of_inRange_of_jointlyInjective S B E baseMap ev localComul hrange
    (tensorEvaluationsJointlyInjective_of_family_flat S B E baseMap ev I hbot chart
      comparison hinjective hfactor)

end CrossBaseTensorDescent

end VasiuICM
