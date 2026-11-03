import RequestProject.Reuse.SquareZeroSurjectionMatrixLift
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (M N : Type*) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  (ι : Type*) [Fintype ι] (b : Module.Basis ι A M) (c : Module.Basis ι B N)
  (r : M →ₛₗ[f] N)

theorem squareZeroBasisAutomorphism_exists_lift
    (hf : Function.Surjective f)
    (hk : ∀ x y : A, f x = 0 → f y = 0 → x*y = 0)
    (hr : ∀ i, r (b i) = c i) (V : N ≃ₗ[B] N) :
    ∃ U : M ≃ₗ[A] M, ∀ v, r (U v) = V (r v) := by
  classical
  let C := LinearMap.toMatrixAlgEquiv c V.toLinearMap
  have hC : IsUnit C := by
    apply (isUnit_map_iff (LinearMap.toMatrixAlgEquiv c) V.toLinearMap).mpr
    exact (Module.End.isUnit_iff _).mpr V.bijective
  obtain ⟨L, hL, hu⟩ := squareZeroSurjection_matrix_lift A B f hf hk ι C hC
  let u := Matrix.toLinAlgEquiv b L
  have hu' : IsUnit u := hu.map (Matrix.toLinAlgEquiv b).toMonoidHom
  let U := LinearEquiv.ofBijective u ((Module.End.isUnit_iff _).mp hu')
  refine ⟨U, ?_⟩
  have hs : r.comp U.toLinearMap = V.toLinearMap.comp r := by
    apply b.ext
    intro i
    change r (Matrix.toLinAlgEquiv b L (b i)) = V (r (b i))
    rw [Matrix.toLinAlgEquiv_self, map_sum, hr]
    simp_rw [map_smulₛₗ, hr]
    have hh : ∑ j, f (L j i) • c j = ∑ j, C j i • c j := by
      apply Finset.sum_congr rfl
      intro j hj
      exact congrArg (fun a => a • c j) (congrArg (fun X => X j i) hL)
    rw [hh]
    exact (Matrix.toLinAlgEquiv_self c C i).symm.trans
      (congrArg (fun z => z (c i)) (Matrix.toLinAlgEquiv_toMatrixAlgEquiv c V.toLinearMap))
  exact fun v => LinearMap.congr_fun hs v

end VasiuICM
