import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Ideal.Maps

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (hf : Function.Surjective f)
  (hk : ∀ x y : A, f x = 0 → f y = 0 → x*y = 0)

include hf hk

theorem squareZeroSurjection_unit_reflect (a : A) (ha : IsUnit (f a)) : IsUnit a := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨b,hb⟩ := hf (↑(u⁻¹) : B)
  have he : f (a*b-1) = 0 := by rw [map_sub,map_mul,map_one,hb,← hu,Units.mul_inv,sub_self]
  have hn : IsNilpotent (a*b-1) := ⟨2,by simpa only [pow_two] using! hk _ _ he he⟩
  have hab : IsUnit (a*b) := by simpa only [sub_add_cancel] using! hn.isUnit_add_one
  exact isUnit_of_mul_isUnit_left hab

theorem squareZeroSurjection_matrix_lift (ι : Type*) [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι B) (hM : IsUnit M) :
    ∃ L : Matrix ι ι A, L.map f = M ∧ IsUnit L := by
  choose l hl using fun i j => hf (M i j)
  let L : Matrix ι ι A := l
  have hL : L.map f = M := by ext i j; exact hl i j
  have hd : IsUnit L.det := by
    apply squareZeroSurjection_unit_reflect A B f hf hk
    rw [RingHom.map_det]
    change IsUnit (L.map f).det
    rw [hL]
    exact (Matrix.isUnit_iff_isUnit_det M).mp hM
  exact ⟨L,hL,(Matrix.isUnit_iff_isUnit_det L).mpr hd⟩

end VasiuICM
