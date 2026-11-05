import RequestProject.Reuse.RootsOfUnityCoordinateBasisAnyBase
noncomputable section
universe u
open Polynomial VasiuICM
namespace OriginalAnyBaseConsumer
variable (R : Type u) [CommRing R] (n : ℕ) [NeZero n]
def consume_basis : Module.Basis (Fin n) R (rootsUnityAlgebra R n) :=
  VasiuICM.rootsUnityCoordinateBasisAnyBase R n
theorem consume_eq [Nontrivial R] :
    rootsUnityCoordinateBasisAnyBase R n = rootsUnityCoordinateBasis R n := by
  exact VasiuICM.rootsUnityCoordinateBasisAnyBase_eq R n
theorem consume_apply (i : Fin n) :
    rootsUnityCoordinateBasisAnyBase R n i =
      AdjoinRoot.root ((X : R[X]) ^ n - 1) ^ (i : ℕ) := by
  exact VasiuICM.rootsUnityCoordinateBasisAnyBase_apply R n i
def consume_equiv : rootsUnityAlgebra R n ≃ₗ[R] (Fin n → R) :=
  VasiuICM.rootsUnityCoordinateEquivAnyBase R n
theorem consume_symm_apply (c : Fin n → R) :
    (rootsUnityCoordinateEquivAnyBase R n).symm c =
      ∑ i : Fin n, c i • AdjoinRoot.root ((X : R[X]) ^ n - 1) ^ (i : ℕ) := by
  exact VasiuICM.rootsUnityCoordinateEquivAnyBase_symm_apply R n c
end OriginalAnyBaseConsumer
