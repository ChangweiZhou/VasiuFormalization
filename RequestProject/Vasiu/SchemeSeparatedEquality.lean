import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Equality through a scheme-theoretically dominant restriction

Two morphisms over a separated target agree if they agree after a
scheme-theoretically dominant restriction. The proof uses the closed
equalizer and its zero kernel; neither reducedness nor quasi-compactness
of the restriction is needed for this equality criterion.
-/

noncomputable section

namespace VasiuICM

open AlgebraicGeometry CategoryTheory Limits

universe u

/-- Equality of scheme morphisms can be tested after a scheme-theoretically
dominant restriction when the target is separated over the common base. -/
theorem schemeMorphisms_eq_of_schemeTheoreticallyDominant
    {X Y Z U : Scheme.{u}} {f g : X ⟶ Y}
    (s : Y ⟶ Z) [IsSeparated s] (h : f ≫ s = g ≫ s)
    (i : U ⟶ X) [IsSchemeTheoreticallyDominant i]
    (hi : i ≫ f = i ≫ g) : f = g := by
  let X' : Over Z := Over.mk (f ≫ s)
  let Y' : Over Z := Over.mk s
  let U' : Over Z := Over.mk (i ≫ f ≫ s)
  let f' : X' ⟶ Y' := Over.homMk f
  let g' : X' ⟶ Y' := Over.homMk g (by exact h.symm)
  let i' : U' ⟶ X' := Over.homMk i
  letI : IsSeparated Y'.hom := inferInstanceAs (IsSeparated s)
  have hi' : i' ≫ f' = i' ≫ g' := by
    ext1
    exact hi
  let e := (equalizer.lift i' hi').left
  let j := (equalizer.ι f' g').left
  have he : e ≫ j = i := by
    change (equalizer.lift i' hi' ≫ equalizer.ι f' g').left = i
    rw [equalizer.lift_ι]
    rfl
  have hk : j.ker = ⊥ := by
    apply le_bot_iff.mp
    calc
      j.ker ≤ (e ≫ j).ker := Scheme.Hom.le_ker_comp e j
      _ = i.ker := congrArg Scheme.Hom.ker he
      _ = ⊥ := i.ker_eq_bot
  haveI : IsIso j := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hk
  rw [← cancel_epi j]
  exact congrArg (fun k : equalizer f' g' ⟶ Y' => k.left) (equalizer.condition f' g')

end VasiuICM
