import RequestProject.Vasiu.RegularFrameHomCancellation
import Mathlib.LinearAlgebra.BilinearMap

noncomputable section
universe u v w z
namespace VasiuICM

/-- Two genuine bilinear maps into a framed rank-one module are equal if
they agree on regular multiples of the two source frames. Neither regular
multiple is asserted to generate its source module. -/
theorem bilinearMap_eq_of_regular_frame_value
    {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    {N : Type w} [AddCommGroup N] [Module R N]
    {P : Type z} [AddCommGroup P] [Module R P]
    (eM : R ≃ₗ[R] M) (eN : R ≃ₗ[R] N) (eP : R ≃ₗ[R] P)
    (t u : R) (ht : t ∈ nonZeroDivisors R) (hu : u ∈ nonZeroDivisors R)
    (f g : M →ₗ[R] N →ₗ[R] P)
    (h : f (t • eM 1) (u • eN 1) = g (t • eM 1) (u • eN 1)) : f = g := by
  have hN : f (t • eM 1) = g (t • eM 1) :=
    linearMap_eq_of_regular_frame_value eN eP u hu
      (f (t • eM 1)) (g (t • eM 1)) h
  have hM (y : N) : f.flip y = g.flip y := by
    apply linearMap_eq_of_regular_frame_value eM eP t ht
    exact LinearMap.congr_fun hN y
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  exact LinearMap.congr_fun (hM y) x

end VasiuICM
#print axioms VasiuICM.bilinearMap_eq_of_regular_frame_value
