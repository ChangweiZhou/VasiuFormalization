import RequestProject.Reuse.SquareZeroSurjectionMatrixLift
import Mathlib.RingTheory.LocalRing.RingHom.Basic

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A] [Nontrivial B]
    (f : A →+* B) (hf : Function.Surjective f)
include hf

theorem localSurjection_matrix_lift (ι : Type*) [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι B) (hM : IsUnit M) :
    ∃ L : Matrix ι ι A, L.map f = M ∧ IsUnit L := by
  letI : IsLocalHom f := IsLocalHom.of_surjective f hf
  choose l hl using fun i j => hf (M i j)
  let L : Matrix ι ι A := l
  have hL : L.map f = M := by ext i j; exact hl i j
  have hd : IsUnit L.det := by
    apply isUnit_of_map_unit f
    rw [RingHom.map_det]
    change IsUnit (L.map f).det
    rw [hL]
    exact (Matrix.isUnit_iff_isUnit_det M).mp hM
  exact ⟨L,hL,(Matrix.isUnit_iff_isUnit_det L).mpr hd⟩
end VasiuICM
