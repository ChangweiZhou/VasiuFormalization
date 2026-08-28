import RequestProject.Concrete.FamilyChartHopfNonVacuity
import RequestProject.Verified.FamilyChartComulRange

/-!
# Non-vacuity of the overlap-compatibility criterion

`FamilyChartEqualizer.ComulOverlapCompatible` replaces the comultiplication
range condition of `n`-chart tensor descent by a condition on the pairwise
overlaps of the diagram.  This file checks that the condition is satisfiable,
on the tautological diagram of `RequestProject/Concrete/FamilyChartHopfNonVacuity.lean`
— the chart algebras are the quotients `R ⧸ I i` themselves — and records a
completely concrete instance over `ℤ`.

Together with `FamilyChartEqualizer.comulInRange_iff_overlapCompatible` this
shows the criterion is exactly as strong as the range condition it replaces,
and not vacuous.
-/

open TensorProduct

namespace VasiuICM

namespace TautologicalChartDiagram

open FamilyIdealQuotientEqualizer FamilyChartEqualizer

universe u v

variable {R : Type u} [CommRing R] {ι : Type v} (I : ι → Ideal R)

/-- Milnor patching for the tautological diagram makes its chart comparisons
bijective. -/
theorem taut_chartComparison_bijective [Fintype ι] (hbot : (⨅ i, I i) = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a))
    (i : ι) :
    Function.Bijective
      (chartComparison I (fun i => R ⧸ I i) (fun i j => R ⧸ (I i ⊔ I j))
        (restrLeft I) (restrRight I) i) :=
  chartComparison_bijective I (fun i => R ⧸ I i) (fun i j => R ⧸ (I i ⊔ I j))
    (restrLeft I) (restrRight I) i (evaluate_tautEqualizer_surjective I i)
    (ker_evaluate_tautEqualizer I hbot hdist i)

/-- **Non-vacuity of overlap compatibility.**  The canonical chart
comultiplication lifts of the tautological diagram agree on all pairwise
overlaps. -/
theorem taut_comulOverlapCompatible [Fintype ι] (hbot : (⨅ i, I i) = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)) :
    ComulOverlapCompatible I (fun i => R ⧸ I i) (fun i j => R ⧸ (I i ⊔ I j))
      (restrLeft I) (restrRight I) (taut_chartComparison_bijective I hbot hdist) :=
  comulOverlapCompatible_of_comulInRange I (fun i => R ⧸ I i)
    (fun i j => R ⧸ (I i ⊔ I j)) (restrLeft I) (restrRight I)
    (taut_chartComparison_bijective I hbot hdist) (taut_comulInRange I)

/-- The overlap-compatibility route really produces the descended
comultiplication of the tautological diagram. -/
theorem taut_comulEffectivity_of_overlapCompatible [Fintype ι] (hbot : (⨅ i, I i) = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)) :
    ComulEffectivity I (fun i => R ⧸ I i) (fun i j => R ⧸ (I i ⊔ I j))
      (restrLeft I) (restrRight I) (chartComul I (fun i => R ⧸ I i)) :=
  letI : Module.Flat R (tautEqualizer I) := tautEqualizer_flat I hbot hdist
  comulEffectivity_of_overlapCompatible I (fun i => R ⧸ I i)
    (fun i j => R ⧸ (I i ⊔ I j)) (restrLeft I) (restrRight I) hbot hdist
    (taut_chartComparison_bijective I hbot hdist)
    (taut_comulOverlapCompatible I hbot hdist)

/-- A completely concrete instance of the overlap-compatibility criterion,
over `ℤ`. -/
theorem intComulOverlapCompatible :
    ComulOverlapCompatible (fun _ : Fin 1 => (⊥ : Ideal ℤ))
      (fun i => ℤ ⧸ (fun _ : Fin 1 => (⊥ : Ideal ℤ)) i)
      (fun i j => ℤ ⧸ ((fun _ : Fin 1 => (⊥ : Ideal ℤ)) i ⊔
        (fun _ : Fin 1 => (⊥ : Ideal ℤ)) j))
      (restrLeft (fun _ : Fin 1 => (⊥ : Ideal ℤ)))
      (restrRight (fun _ : Fin 1 => (⊥ : Ideal ℤ)))
      (taut_chartComparison_bijective (fun _ : Fin 1 => (⊥ : Ideal ℤ))
        iInf_bot_fin_one dist_fin_one) :=
  taut_comulOverlapCompatible (fun _ : Fin 1 => (⊥ : Ideal ℤ))
    iInf_bot_fin_one dist_fin_one

end TautologicalChartDiagram

end VasiuICM
