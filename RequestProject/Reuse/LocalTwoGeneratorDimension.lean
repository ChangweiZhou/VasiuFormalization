import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

namespace VasiuICM
open IsLocalRing

theorem localTwoGenerator_dimension_le_two (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (x y : A) (hm : maximalIdeal A = Ideal.span {x,y}) :
    ringKrullDim A ≤ 2 := by
  have hs : (maximalIdeal A).spanFinrank ≤ 2 := by
    rw [hm]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite
      ((Set.finite_singleton y).insert x)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
  have hh := Ideal.height_le_spanFinrank (maximalIdeal A) (maximalIdeal.isMaximal A).ne_top
  have hheight : (maximalIdeal A).height ≤ 2 := hh.trans (by exact_mod_cast hs)
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_le_coe.mpr hheight

end VasiuICM
