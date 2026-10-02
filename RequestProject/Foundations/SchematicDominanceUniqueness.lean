import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Uniqueness along a schematically dominant morphism

For the all-level component in the Va3 transfer, uniqueness must not require
finite presentation or smoothness. Scheme-theoretic density, unlike mere
topological density, also makes a reducedness hypothesis unnecessary.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM.SchematicDominance

universe u

/-- Morphisms into a separated relative scheme are determined after a
schematically dominant source change, with no reducedness assumption. -/
theorem hom_ext_of_isSeparated {X Y Z W : Scheme.{u}} {f g : X ⟶ Y}
    (s : Y ⟶ Z) [IsSeparated s] (h : f ≫ s = g ≫ s)
    (ι : W ⟶ X) [IsSchemeTheoreticallyDominant ι]
    (hι : ι ≫ f = ι ≫ g) : f = g := by
  let X' : Over Z := Over.mk (f ≫ s)
  let Y' : Over Z := Over.mk s
  let W' : Over Z := Over.mk (ι ≫ f ≫ s)
  let f' : X' ⟶ Y' := Over.homMk f
  let g' : X' ⟶ Y' := Over.homMk g
  let ι' : W' ⟶ X' := Over.homMk ι
  have : IsSeparated Y'.hom := ‹_›
  have heq : ι' ≫ f' = ι' ≫ g' := by ext1; exact hι
  let l := (equalizer.lift ι' heq).left
  let e := (equalizer.ι f' g').left
  have hle : l ≫ e = ι := by
    change (equalizer.lift ι' heq).left ≫ (equalizer.ι f' g').left = ι'.left
    rw [← Over.comp_left, equalizer.lift_ι]
  have hker : e.ker = ⊥ := by
    apply le_antisymm _ bot_le
    calc
      e.ker ≤ (l ≫ e).ker := Scheme.Hom.le_ker_comp l e
      _ = ⊥ := by rw [hle, ι.ker_eq_bot]
  have : IsIso e := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hker
  rw [← cancel_epi e]
  exact congr($(equalizer.condition f' g').left)

end VasiuICM.SchematicDominance
