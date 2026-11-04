import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Ideal.Maps

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (hf : Function.Surjective f)
  (hk : RingHom.ker f ≤ Ring.jacobson A)

include hf hk

theorem jacobsonSurjection_unit_reflect (a : A) (ha : IsUnit (f a)) : IsUnit a := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨b,hb⟩ := hf (↑(u⁻¹) : B)
  have he : f (a*b-1) = 0 := by rw [map_sub,map_mul,map_one,hb,← hu,Units.mul_inv,sub_self]
  have hj : a*b-1 ∈ Ideal.jacobson (⊥ : Ideal A) := by
    rw [Ideal.jacobson_bot]
    exact hk he
  have hab : IsUnit (a*b) := Ideal.isUnit_of_sub_one_mem_jacobson_bot (a*b) hj
  exact isUnit_of_mul_isUnit_left hab

theorem jacobsonSurjection_matrix_lift (ι : Type*) [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι B) (hM : IsUnit M) :
    ∃ L : Matrix ι ι A, L.map f = M ∧ IsUnit L := by
  choose l hl using fun i j => hf (M i j)
  let L : Matrix ι ι A := l
  have hL : L.map f = M := by ext i j; exact hl i j
  have hd : IsUnit L.det := by
    apply jacobsonSurjection_unit_reflect A B f hf hk
    rw [RingHom.map_det]
    change IsUnit (L.map f).det
    rw [hL]
    exact (Matrix.isUnit_iff_isUnit_det M).mp hM
  exact ⟨L,hL,(Matrix.isUnit_iff_isUnit_det L).mpr hd⟩

end VasiuICM
