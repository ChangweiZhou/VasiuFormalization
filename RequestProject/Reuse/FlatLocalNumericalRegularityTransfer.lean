import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Numerical regularity transfer along a flat local map with extended
maximal ideal. All rings and ideals remain the supplied actual rings. -/
noncomputable section
open IsLocalRing
namespace VasiuICM
universe u
variable (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
  [IsNoetherianRing A] [IsNoetherianRing B]

theorem flatLocal_maximalIdeal_height
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) :
    (maximalIdeal B).height = (maximalIdeal A).height := by
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (maximalIdeal A) (maximalIdeal B)
  rw [hm, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h
  exact h

theorem flatLocal_generator_height_eq
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hA : ((maximalIdeal A).spanFinrank : ℕ∞) = (maximalIdeal A).height) :
    ((maximalIdeal B).spanFinrank : ℕ∞) = (maximalIdeal B).height := by
  have hraw := Ideal.spanFinrank_map_le_of_fg (algebraMap A B)
    (maximalIdeal A).fg_of_isNoetherianRing
  have hnum : ((maximalIdeal A).map (algebraMap A B)).spanFinrank =
      (maximalIdeal B).spanFinrank :=
    congrArg (fun J : Ideal B => J.spanFinrank) hm
  have hgen : (maximalIdeal B).spanFinrank ≤ (maximalIdeal A).spanFinrank :=
    hnum ▸ hraw
  apply le_antisymm
  · calc
      ((maximalIdeal B).spanFinrank : ℕ∞) ≤ ((maximalIdeal A).spanFinrank : ℕ∞) :=
        Nat.cast_le.mpr hgen
      _ = (maximalIdeal A).height := hA
      _ = (maximalIdeal B).height := (flatLocal_maximalIdeal_height A B hm).symm
  · exact Ideal.height_le_spanFinrank _ (maximalIdeal.isMaximal _).ne_top

end VasiuICM
#print axioms VasiuICM.flatLocal_maximalIdeal_height
#print axioms VasiuICM.flatLocal_generator_height_eq
