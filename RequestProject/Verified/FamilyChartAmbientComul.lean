import RequestProject.Verified.FamilyChartAmbientMilnor
import RequestProject.Verified.FamilyChartHopfLaws

/-!
# The comultiplication range condition from ambient data

Over a finite exhaustive closed cover, the uniqueness half of tensor descent
for the `n`-chart coordinate equalizer is automatic once the equalizer is flat
(`comulEffectivity_of_inRange_of_flat`), so the only remaining input for the
descended comultiplication is the *range* condition `ComulInRange`: every
chartwise comultiplication family is the chart evaluation of a global tensor.

This file reduces that condition to the ambient algebra of an
`AmbientMilnorData`.  Because the ambient coordinate map onto the equalizer is
surjective, it suffices to produce the global tensor for ambient elements
only (`comulInRange_of_ambient_lift`); and if the ambient algebra itself
carries a comultiplication inducing the chart comultiplications, the global
tensor is simply its image (`comulInRange_of_ambientComul`).
-/

open TensorProduct

namespace VasiuICM

namespace FamilyChartEqualizer

universe u v w

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 800000

variable {R : Type u} [CommRing R] {ι : Type v}
variable (I : ι → Ideal R)
variable (B : ι → Type w) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
variable [∀ i, HopfAlgebra (R ⧸ I i) (B i)]
variable [∀ i, IsScalarTower R (R ⧸ I i) (B i)]
variable (Q : ι → ι → Type w) [∀ i j, CommRing (Q i j)] [∀ i j, Algebra R (Q i j)]
variable (rl : ∀ i j, B i →ₐ[R] Q i j) (rr : ∀ i j, B j →ₐ[R] Q i j)

local notation "TEᵃ" =>
  CrossBaseTensorDescent.tensorEvaluation (fun i => R ⧸ I i) B (Equalizer B Q rl rr)
    (fun i => Ideal.Quotient.mk (I i)) (chartScalarEvaluation I B Q rl rr)

variable {A : Type w} [CommRing A] [Algebra R A]
variable [Fintype ι] [DecidableEq ι]

/-- **The range condition only has to be checked on the ambient algebra.**
The ambient coordinate map onto the equalizer is surjective, so a global tensor
realising the chart comultiplications of every *ambient* element already
realises them for every element of the equalizer. -/
theorem comulInRange_of_ambient_lift
    (D : AmbientMilnorData B Q rl rr I A)
    (hlift : ∀ a : A, ∃ z : Equalizer B Q rl rr ⊗[R] Equalizer B Q rl rr,
      ∀ i : ι, TEᵃ i z = chartComul I B i (D.chartMap i a)) :
    ComulInRange I B Q rl rr (chartComul I B) := by
  intro x
  obtain ⟨a, rfl⟩ := D.ambientMap_surjective x
  obtain ⟨z, hz⟩ := hlift a
  exact ⟨z, fun i => hz i⟩

/-- **The range condition from an ambient comultiplication.**  If the ambient
algebra carries an `R`-algebra comultiplication whose image in each chart
tensor square is the chart comultiplication, then the comultiplication range
condition holds, and hence — for a flat equalizer over an exhaustive closed
cover — the descended comultiplication exists. -/
theorem comulInRange_of_ambientComul
    (D : AmbientMilnorData B Q rl rr I A)
    (comulA : A →ₐ[R] A ⊗[R] A)
    (hcompat : ∀ (i : ι) (a : A),
      TEᵃ i (Algebra.TensorProduct.map D.ambientMap D.ambientMap (comulA a)) =
        chartComul I B i (D.chartMap i a)) :
    ComulInRange I B Q rl rr (chartComul I B) :=
  comulInRange_of_ambient_lift I B Q rl rr D
    (fun a => ⟨Algebra.TensorProduct.map D.ambientMap D.ambientMap (comulA a),
      fun i => hcompat i a⟩)

end FamilyChartEqualizer

end VasiuICM
