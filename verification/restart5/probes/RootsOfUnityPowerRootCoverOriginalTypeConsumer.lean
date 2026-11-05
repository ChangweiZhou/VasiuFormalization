import RequestProject.Reuse.RootsOfUnityPowerRootCover
noncomputable section
universe uConsumer
open Polynomial VasiuICM
variable (R : Type uConsumer) [CommRing R] (m n : ℕ)
example : rootsUnityAlgebra R n →ₐ[R] rootsUnityAlgebra R (m*n) := rootsUnityPowerAlgHom R m n
example : rootsUnityPowerAlgHom R m n (AdjoinRoot.root ((X : R[X]) ^ n - 1)) =
    AdjoinRoot.root ((X : R[X]) ^ (m*n) - 1) ^ m := rootsUnityPowerAlgHom_root R m n
example : rootsUnityPowerRootCover R m n := rootsUnityPowerRootCoverRoot R m n
example : rootsUnityPowerRootCoverRoot R m n ^ m =
    algebraMap (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n)
      (AdjoinRoot.root ((X : R[X]) ^ n - 1)) := rootsUnityPowerRootCoverRoot_pow R m n
example : rootsUnityPowerRootCoverRoot R m n ^ (m*n) = 1 := rootsUnityPowerRootCoverRoot_order R m n
example : rootsUnityAlgebra R (m*n) →ₐ[R] rootsUnityPowerRootCover R m n := rootsUnityPowerRootCoverLift R m n
example : rootsUnityPowerRootCoverLift R m n (AdjoinRoot.root ((X : R[X]) ^ (m*n) - 1)) =
    rootsUnityPowerRootCoverRoot R m n := rootsUnityPowerRootCoverLift_root R m n
example : (rootsUnityPowerRootCoverLift R m n).comp (rootsUnityPowerAlgHom R m n) =
    Algebra.algHom R (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n) := rootsUnityPowerRootCoverLift_comp R m n
example (hm : m ≠ 0) :
    Module.Free (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n) ∧
    Module.Finite (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n) ∧
    Module.Flat (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n) ∧
    Algebra.FinitePresentation (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n) :=
  rootsUnityPowerRootCover_finite_free_flat_fp R m n hm
