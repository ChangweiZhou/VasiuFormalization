import RequestProject.Vasiu.WeierstrassCubicBothInfinityOverlapAlgebra

/-! # Reversing the inputs in the two-infinity line comparison

The actual line and third-intersection data remain unchanged. Only the two
input roots are exchanged, so all comparison results follow from the proved
symmetric coefficient identities. No equality of addition maps is assumed.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.BothInfinityOverlapAlgebra
variable {R : Type*} [CommRing R]

theorem LineData.swap (W : WeierstrassCurve R) (u v s t l m r z : R)
    (h : LineData W u v s t l m r z) : LineData W s t u v l m r z where
  first := h.second
  second := h.first
  third := h.third
  quadratic := by rw [h.quadratic]; ring
  linear := by rw [h.linear]; ring
  constant := by rw [h.constant]; ring

/-- The same output triple agrees with the reversed mixed-input formula. -/
theorem reversed_mixed_coordinates_cross (W : WeierstrassCurve R)
    (u v s t l m r z iv : R) (h : LineData W u v s t l m r z) (hvi : v*iv = 1)
    (i j : Fin 3) :
    (![r,-1-W.a₁*r-W.a₃*z,z] i)*InputInfinityAlgebra.coordinates W s t (u*iv) iv j =
      (![r,-1-W.a₁*r-W.a₃*z,z] j)*InputInfinityAlgebra.coordinates W s t (u*iv) iv i :=
  mixed_coordinates_cross W s t u v l m r z iv (LineData.swap W u v s t l m r z h) hvi i j

/-- Reversed affine secant and tangent data use the same proved third point. -/
theorem reversed_affine_coordinates_cross (W : WeierstrassCurve R)
    (u v s t l m r z iv it d q : R)
    (h : LineData W u v s t l m r z) (hvi : v*iv = 1) (hti : t*it = 1)
    (hline : m*q+l*d = 0) (i j : Fin 3) :
    (![r,-1-W.a₁*r-W.a₃*z,z] i)*
        clearedAdditionPolynomialTriple W.a₁ W.a₂ W.a₃ (s*it) (u*iv) it d q j =
      (![r,-1-W.a₁*r-W.a₃*z,z] j)*
        clearedAdditionPolynomialTriple W.a₁ W.a₂ W.a₃ (s*it) (u*iv) it d q i :=
  affine_coordinates_cross W s t u v l m r z it iv d q
    (LineData.swap W u v s t l m r z h) hti hvi hline i j

end VasiuICM.WeierstrassCubic.BothInfinityOverlapAlgebra
