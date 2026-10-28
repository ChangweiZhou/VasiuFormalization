import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! Equality into a separated target follows from actual kernel-zero
schematic density. No reducedness or mere topological density is substituted. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {U X Y S : Scheme.{u}}

theorem hom_ext_of_ker_eq_bot_of_isSeparated
    {f g : X ⟶ Y} (s : Y ⟶ S) [IsSeparated s]
    (hover : f ≫ s = g ≫ s) (ι : U ⟶ X) (hι : ι.ker = ⊥)
    (heq : ι ≫ f = ι ≫ g) : f = g := by
  let X' : Over S := Over.mk (f ≫ s)
  let Y' : Over S := Over.mk s
  let U' : Over S := Over.mk (ι ≫ f ≫ s)
  let f' : X' ⟶ Y' := Over.homMk f
  let g' : X' ⟶ Y' := Over.homMk g
  let ι' : U' ⟶ X' := Over.homMk ι
  haveI : IsSeparated Y'.hom := ‹IsSeparated s›
  have hOver : ι' ≫ f' = ι' ≫ g' := by
    ext1
    exact heq
  let l := equalizer.lift ι' hOver
  let i := (equalizer.ι f' g').left
  have hfac : l.left ≫ i = ι := by
    change (l ≫ equalizer.ι f' g').left = ι
    rw [equalizer.lift_ι]
    rfl
  have hi : i.ker = ⊥ := by
    apply le_antisymm _ bot_le
    have hh := l.left.le_ker_comp i
    rw [hfac,hι] at hh
    exact hh
  haveI : IsClosedImmersion i := inferInstanceAs
    (IsClosedImmersion (equalizer.ι f' g').left)
  haveI : IsIso i := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hi
  apply (cancel_epi i).mp
  exact congrArg (fun z : equalizer f' g' ⟶ Y' => z.left) (equalizer.condition f' g')

theorem hom_ext_of_schemeTheoreticallyDominant_of_isSeparated
    {f g : X ⟶ Y} (s : Y ⟶ S) [IsSeparated s]
    (hover : f ≫ s = g ≫ s) (ι : U ⟶ X) [IsSchemeTheoreticallyDominant ι]
    (heq : ι ≫ f = ι ≫ g) : f = g :=
  hom_ext_of_ker_eq_bot_of_isSeparated s hover ι ι.ker_eq_bot heq

end VasiuICM
#print axioms VasiuICM.hom_ext_of_ker_eq_bot_of_isSeparated
#print axioms VasiuICM.hom_ext_of_schemeTheoreticallyDominant_of_isSeparated
