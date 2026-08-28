import RequestProject.Concrete.FamilyChartHopfNonVacuity
import RequestProject.Concrete.DisjointChartPatching
import RequestProject.Verified.FamilyChartClosedEmbedding

/-!
# Non-vacuity of the `n`-chart global closed embedding

`FamilyChartEqualizer.ambientHopfIdeal` turns componentwise closed embeddings
into a Hopf ideal of the ambient coordinate algebra, and
`FamilyChartEqualizer.ambientQuotientEquiv` identifies the coordinate
equalizer with the corresponding quotient.  This file checks that the
hypothesis bundle of that construction is satisfiable, on the tautological
diagram of a finite exhaustive closed cover: chart algebras `R ⧸ I i`, overlap
algebras `R ⧸ (I i ⊔ I j)`, ambient algebra `R` itself with the chart
reductions as chart quotient maps.

All four compatibilities and the surjectivity of the ambient coordinate map
are proved (`taut_ambientCompatibility`, `taut_ambientCounitCompatibility`,
`taut_ambientAntipodeCompatibility`, `taut_ambientComulCompatibility`,
`ambientMap_taut_surjective`), and the resulting Hopf ideal is the zero ideal
(`tautAmbientHopfIdeal_eq_bot`) — as it must be, since for this diagram the
descended group *is* the ambient group.
-/

open TensorProduct

namespace VasiuICM

open FamilyIdealQuotientEqualizer FamilyChartEqualizer

universe u v

namespace TautologicalChartDiagram

variable {R : Type u} [CommRing R] {ι : Type v} (I : ι → Ideal R)

/-- The chart reductions of the base ring, as the chart quotient maps of the
tautological ambient algebra `R`. -/
noncomputable def tautAmbientMaps (i : ι) : R →ₐ[R] R ⧸ I i :=
  Ideal.Quotient.mkₐ R (I i)

/-- The chart reductions agree on every overlap. -/
theorem taut_ambientCompatibility :
    AmbientCompatibility (fun i => R ⧸ I i) (fun i j => R ⧸ (I i ⊔ I j))
      (restrLeft I) (restrRight I) (tautAmbientMaps I) := by
  intro i j r
  show toOverlapLeft I i j (Ideal.Quotient.mk (I i) r) =
    toOverlapRight I i j (Ideal.Quotient.mk (I j) r)
  rw [toOverlapLeft_mk, toOverlapRight_mk]

/-- The chart reductions are compatible with the counits. -/
theorem taut_ambientCounitCompatibility :
    AmbientCounitCompatibility I (fun i => R ⧸ I i) (tautAmbientMaps I) := by
  intro i r
  rw [chartCounit_taut]
  show Ideal.Quotient.mk (I i) r = Ideal.Quotient.mk (I i) (Coalgebra.counit (R := R) r)
  simp

/-- The chart reductions are compatible with the antipodes. -/
theorem taut_ambientAntipodeCompatibility :
    AmbientAntipodeCompatibility I (fun i => R ⧸ I i) (tautAmbientMaps I) := by
  intro i r
  rw [chartAntipode_taut]
  show Ideal.Quotient.mk (I i) r =
    Ideal.Quotient.mk (I i) (HopfAlgebra.antipode R r)
  simp

/-- The chart reductions are compatible with the comultiplications. -/
theorem taut_ambientComulCompatibility :
    AmbientComulCompatibility I (taut_ambientCompatibility I) := by
  intro i r
  rw [chartComul_taut]
  have hcomul : Coalgebra.comul (R := R) r = (1 : R) ⊗ₜ[R] r := by
    simp [Coalgebra.comul]
  rw [hcomul, tensorEvaluation_map_ambientMap]
  rfl

/-- The ambient coordinate map of the tautological diagram is the canonical
map of the base ring into its coordinate equalizer. -/
theorem ambientMap_taut_apply (r : R) :
    ambientMap (taut_ambientCompatibility I) r = algebraMap R (tautEqualizer I) r :=
  Subtype.ext (funext fun _ => rfl)

/-- The ambient coordinate map is surjective: this is `n`-fold patching of the
base ring. -/
theorem ambientMap_taut_surjective [Fintype ι] (hbot : (⨅ i, I i) = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)) :
    Function.Surjective (ambientMap (taut_ambientCompatibility I)) := by
  intro x
  obtain ⟨r, hr⟩ := (algebraMap_tautEqualizer_bijective I hbot hdist).2 x
  exact ⟨r, (ambientMap_taut_apply I r).trans hr⟩

/-- Tensor effectivity for the tautological diagram. -/
theorem taut_comulEffectivity [Fintype ι] (hbot : (⨅ i, I i) = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)) :
    ComulEffectivity I (fun i => R ⧸ I i) (fun i j => R ⧸ (I i ⊔ I j))
      (restrLeft I) (restrRight I) (chartComul I (fun i => R ⧸ I i)) := by
  letI : Module.Flat R (tautEqualizer I) := tautEqualizer_flat I hbot hdist
  exact comulEffectivity_of_inRange_of_milnor I (fun i => R ⧸ I i)
    (fun i j => R ⧸ (I i ⊔ I j)) (restrLeft I) (restrRight I) hbot
    (fun i => chartComparison_bijective I (fun i => R ⧸ I i)
      (fun i j => R ⧸ (I i ⊔ I j)) (restrLeft I) (restrRight I) i
      (evaluate_tautEqualizer_surjective I i)
      (ker_evaluate_tautEqualizer I hbot hdist i))
    (taut_comulInRange I)

/-- **Non-vacuity of the global closed embedding.**  Every hypothesis of
`ambientHopfIdeal` is satisfied by the tautological diagram. -/
noncomputable def tautAmbientHopfIdeal [Fintype ι] (hbot : (⨅ i, I i) = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)) :
    HopfIdeal R R :=
  ambientHopfIdeal I (fun i => R ⧸ I i) (fun i j => R ⧸ (I i ⊔ I j))
    (restrLeft I) (restrRight I) (fun _ _ => id)
    (taut_hantipodeLeft I) (taut_hantipodeRight I) (fun _ _ => id)
    (taut_hcounitLeft I) (taut_hcounitRight I) hbot hdist
    (taut_comulEffectivity I hbot hdist) (taut_ambientCompatibility I)
    (taut_ambientCounitCompatibility I) (taut_ambientAntipodeCompatibility I)
    (taut_ambientComulCompatibility I) (ambientMap_taut_surjective I hbot hdist)

/-- For the tautological diagram the descended group is the whole ambient
group: the Hopf ideal cut out by the closed embedding is zero. -/
theorem tautAmbientHopfIdeal_eq_bot [Fintype ι] (hbot : (⨅ i, I i) = ⊥)
    (hdist : ∀ (a : ι) (s : Finset ι), (⨅ i ∈ s, I i) ⊔ I a = ⨅ i ∈ s, (I i ⊔ I a)) :
    (tautAmbientHopfIdeal I hbot hdist).toIdeal = ⊥ := by
  ext r
  constructor
  · intro hr
    have h0 : ambientMap (taut_ambientCompatibility I) r = 0 := hr
    have h1 : algebraMap R (tautEqualizer I) r = 0 := by
      rw [← ambientMap_taut_apply I r]; exact h0
    have h2 : algebraMap R (tautEqualizer I) r = algebraMap R (tautEqualizer I) 0 := by
      rw [map_zero]
      exact h1
    exact Ideal.mem_bot.mpr ((algebraMap_tautEqualizer_bijective I hbot hdist).1 h2)
  · intro hr
    rw [Ideal.mem_bot.mp hr]
    exact (ambientMap (taut_ambientCompatibility I)).toRingHom.map_zero

/-! ## Completely concrete instances -/

/-- The one-chart cover of `Spec ℤ`: the Hopf ideal cut out by the global
closed embedding, with no hypotheses left open. -/
noncomputable def intAmbientHopfIdeal : HopfIdeal ℤ ℤ :=
  tautAmbientHopfIdeal (fun _ : Fin 1 => (⊥ : Ideal ℤ)) iInf_bot_fin_one dist_fin_one

theorem intAmbientHopfIdeal_eq_bot : intAmbientHopfIdeal.toIdeal = ⊥ :=
  tautAmbientHopfIdeal_eq_bot (fun _ : Fin 1 => (⊥ : Ideal ℤ)) iInf_bot_fin_one
    dist_fin_one

end TautologicalChartDiagram

namespace DisjointChartPatching

/-- The disjoint three-chart cover of `Spec (ZMod 30)`: the global closed
embedding of the descended group into the ambient group, with no hypotheses
left open. -/
noncomputable def zmod30AmbientHopfIdeal : HopfIdeal (ZMod 30) (ZMod 30) :=
  TautologicalChartDiagram.tautAmbientHopfIdeal chartIdeals chartIdeals_iInf_eq_bot
    chartIdeals_distributive

theorem zmod30AmbientHopfIdeal_eq_bot : zmod30AmbientHopfIdeal.toIdeal = ⊥ :=
  TautologicalChartDiagram.tautAmbientHopfIdeal_eq_bot chartIdeals
    chartIdeals_iInf_eq_bot chartIdeals_distributive

end DisjointChartPatching

end VasiuICM
