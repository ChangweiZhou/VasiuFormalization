import RequestProject.Verified.FamilyIdealDistributivity
import RequestProject.Concrete.FamilyChartHopfNonVacuity

/-!
# A three-chart cover on which `n`-fold patching does hold

`RequestProject/Concrete/FamilyPatchingObstruction.lean` exhibits three ideals
of the square-zero extension `ℚ ⊕ ℚ²` with `⨅ i, I i = ⊥` for which chartwise
classes agreeing on all pairwise overlaps are *not* represented by a single
element of the base ring: for more than two charts, an exhaustive closed cover
is not enough.

This file is the positive counterpart.  Over `ZMod 30` the three ideals
`(2)`, `(3)`, `(5)` are pairwise comaximal with `(2) ⊓ (3) ⊓ (5) = ⊥`, so by
`FamilyIdealQuotientEqualizer.distributive_of_pairwise_isCoprime` they satisfy
the distributivity law of `n`-fold patching and

```
ZMod 30 ≃+* Compatible chartIdeals
```

is the Chinese remainder statement in equalizer form: `ZMod 30` is exactly the
ring of triples of chartwise classes agreeing on the pairwise overlaps.  So the
comaximality criterion is not vacuous, and it applies in a genuinely `n`-chart
situation which the two-chart criterion does not cover.
-/

namespace VasiuICM

namespace DisjointChartPatching

open FamilyIdealQuotientEqualizer

/-- The three chart ideals `(2)`, `(3)`, `(5)` of `ZMod 30`. -/
def chartIdeals : Fin 3 → Ideal (ZMod 30)
  | 0 => Ideal.span {2}
  | 1 => Ideal.span {3}
  | 2 => Ideal.span {5}

/-- A Bézout relation makes two principal ideals comaximal. -/
theorem isCoprime_span_singleton_of_bezout {a b u v : ZMod 30} (h : u * a + v * b = 1) :
    IsCoprime (Ideal.span {a}) (Ideal.span {b}) :=
  (Ideal.isCoprime_span_singleton_iff a b).2 ⟨u, v, h⟩

/-- The three chart ideals are pairwise comaximal. -/
theorem chartIdeals_isCoprime (i j : Fin 3) (hij : i ≠ j) :
    IsCoprime (chartIdeals i) (chartIdeals j) := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact isCoprime_span_singleton_of_bezout (u := -1) (v := 1) (by decide)
  · exact isCoprime_span_singleton_of_bezout (u := 3) (v := -1) (by decide)
  · exact isCoprime_span_singleton_of_bezout (u := 1) (v := -1) (by decide)
  · exact absurd rfl hij
  · exact isCoprime_span_singleton_of_bezout (u := 2) (v := -1) (by decide)
  · exact isCoprime_span_singleton_of_bezout (u := 1) (v := -2) (by decide)
  · exact isCoprime_span_singleton_of_bezout (u := -1) (v := 2) (by decide)
  · exact absurd rfl hij

/-- The three charts form an exhaustive closed cover: `(2) ⊓ (3) ⊓ (5) = ⊥`. -/
theorem chartIdeals_iInf_eq_bot : (⨅ i, chartIdeals i) = ⊥ := by
  have h23 : IsCoprime (Ideal.span {(2 : ZMod 30)}) (Ideal.span {(3 : ZMod 30)}) :=
    isCoprime_span_singleton_of_bezout (u := -1) (v := 1) (by decide)
  have h65 : IsCoprime (Ideal.span {(6 : ZMod 30)}) (Ideal.span {(5 : ZMod 30)}) :=
    isCoprime_span_singleton_of_bezout (u := 1) (v := -1) (by decide)
  have hinf : (⨅ i, chartIdeals i) = chartIdeals 0 ⊓ chartIdeals 1 ⊓ chartIdeals 2 := by
    refine le_antisymm (le_inf (le_inf (iInf_le _ 0) (iInf_le _ 1)) (iInf_le _ 2)) ?_
    refine le_iInf fun i => ?_
    fin_cases i
    · exact inf_le_of_left_le inf_le_left
    · exact inf_le_of_left_le inf_le_right
    · exact inf_le_right
  rw [hinf]
  show (Ideal.span {(2 : ZMod 30)}) ⊓ (Ideal.span {(3 : ZMod 30)})
      ⊓ (Ideal.span {(5 : ZMod 30)}) = ⊥
  have e1 : (Ideal.span {(2 : ZMod 30)}) ⊓ (Ideal.span {(3 : ZMod 30)})
      = Ideal.span {(6 : ZMod 30)} := by
    rw [← Ideal.mul_eq_inf_of_isCoprime h23, Ideal.span_singleton_mul_span_singleton]
    norm_num
  rw [e1, ← Ideal.mul_eq_inf_of_isCoprime h65, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_eq_bot]
  decide

/-- The three chart ideals satisfy the distributivity law of `n`-fold
patching. -/
theorem chartIdeals_distributive (a : Fin 3) (s : Finset (Fin 3)) :
    (⨅ i ∈ s, chartIdeals i) ⊔ chartIdeals a = ⨅ i ∈ s, (chartIdeals i ⊔ chartIdeals a) :=
  distributive_of_pairwise_isCoprime chartIdeals chartIdeals_isCoprime a s

/-- **Three-chart patching holds over `ZMod 30`.**  Every triple of chartwise
classes agreeing on the pairwise overlaps comes from a unique element of
`ZMod 30`. -/
theorem fromBase_chartIdeals_bijective : Function.Bijective (fromBase chartIdeals) :=
  ⟨fromBase_injective chartIdeals chartIdeals_iInf_eq_bot,
    fromBase_surjective_of_distributive chartIdeals chartIdeals_distributive⟩

/-- `ZMod 30` is the equalizer of its three chart quotients. -/
noncomputable def zmod30EquivCompatible : ZMod 30 ≃+* Compatible chartIdeals :=
  baseEquivCompatibleOfPairwiseCoprime chartIdeals chartIdeals_iInf_eq_bot chartIdeals_isCoprime

/-- The charts being pairwise disjoint, the equalizer is the whole product, and
the statement is the Chinese remainder decomposition of `ZMod 30`. -/
noncomputable def zmod30EquivPi : ZMod 30 ≃+* (∀ i, ZMod 30 ⧸ chartIdeals i) :=
  baseEquivPiOfPairwiseCoprime chartIdeals chartIdeals_iInf_eq_bot chartIdeals_isCoprime

/-- **A three-chart descended Hopf algebra with no open hypotheses.**  The
`n`-chart Hopf descent applied to the tautological diagram of the disjoint
three-chart cover of `Spec (ZMod 30)`. -/
noncomputable def zmod30HopfAlgebra :
    HopfAlgebra (ZMod 30) (TautologicalChartDiagram.tautEqualizer chartIdeals) :=
  TautologicalChartDiagram.tautHopfAlgebra chartIdeals chartIdeals_iInf_eq_bot
    chartIdeals_distributive

end DisjointChartPatching

end VasiuICM
