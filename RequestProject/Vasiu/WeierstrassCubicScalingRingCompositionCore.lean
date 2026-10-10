import Mathlib.Algebra.Ring.Hom.Defs

/-! # Ring-homomorphism composition formulas before specializing chart maps -/

namespace VasiuICM.WeierstrassCubic.ScalingRingCompositionCore

universe u v w z
variable {R : Type u} {S : Type v} {T : Type w} {U : Type z}
variable [CommRing R] [CommRing S] [CommRing T] [CommRing U]

theorem comp_three_apply (f : R →+* S) (g : S →+* T) (h : T →+* U) (a : R) :
    ((h.comp g).comp f) a = h (g (f a)) := rfl

theorem comp_three_cancel (i : S →+* R) (f : R →+* S)
    (g : S →+* T) (h : T →+* U) (hi : ∀ a, f (i a) = a) :
    (((h.comp g).comp f).comp i) = h.comp g := by
  apply RingHom.ext
  intro a
  change h (g (f (i a))) = h (g a)
  rw [hi]

end VasiuICM.WeierstrassCubic.ScalingRingCompositionCore

#print axioms VasiuICM.WeierstrassCubic.ScalingRingCompositionCore.comp_three_apply
#print axioms VasiuICM.WeierstrassCubic.ScalingRingCompositionCore.comp_three_cancel
