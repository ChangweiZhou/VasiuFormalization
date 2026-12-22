import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! # Base change of a fibre from a cartesian forgetting square -/
set_option autoImplicit false
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u

/-- A cartesian comparison of the forgetting morphisms induces a cartesian
comparison of their fibres over compatible classifying sections. -/
theorem coefficientFibre_isPullback
    {X' Y' T' X Y T : Scheme.{u}}
    (f' : X' ⟶ Y') (s' : T' ⟶ Y') (f : X ⟶ Y) (s : T ⟶ Y)
    (a : X' ⟶ X) (c : T' ⟶ T) (b : Y' ⟶ Y)
    (hf : f' ≫ b = a ≫ f) (hs : s' ≫ b = c ≫ s)
    (h : IsPullback f' a b f) :
    IsPullback (pullback.map f' s' f s a c b hf hs)
      (pullback.snd f' s') (pullback.snd f s) c := by
  apply IsPullback.of_right (h₁₂ := pullback.fst f s) (h₂₂ := s) (v₁₃ := f)
  · have hout := (IsPullback.of_hasPullback f' s').paste_horiz h.flip
    simpa only [pullback.map, pullback.lift_fst, hs] using! hout
  · simp only [pullback.map, pullback.lift_snd]
  · exact IsPullback.of_hasPullback f s

end VasiuICM.WeierstrassCubic
