import RequestProject.Reuse.RootsOfUnityPowerRootEquiv
noncomputable section
universe uConsumer
open Polynomial VasiuICM
variable (R : Type uConsumer) [CommRing R] (m n : ℕ)
example : rootsUnityPowerRootCover R m n →ₐ[R] rootsUnityAlgebra R (m*n) := rootsUnityPowerRootDesc R m n
example : rootsUnityPowerRootDesc R m n (rootsUnityPowerRootCoverRoot R m n) =
    AdjoinRoot.root ((X : R[X]) ^ (m*n) - 1) := rootsUnityPowerRootDesc_root R m n
example (b : rootsUnityAlgebra R n) : rootsUnityPowerRootDesc R m n
    (algebraMap (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n) b) =
      rootsUnityPowerAlgHom R m n b := rootsUnityPowerRootDesc_algebraMap R m n b
example : (rootsUnityPowerRootDesc R m n).comp (rootsUnityPowerRootCoverLift R m n) =
    AlgHom.id R (rootsUnityAlgebra R (m*n)) := rootsUnityPowerRootDesc_comp_lift R m n
example : (rootsUnityPowerRootCoverLift R m n).comp (rootsUnityPowerRootDesc R m n) =
    AlgHom.id R (rootsUnityPowerRootCover R m n) := rootsUnityPowerRootLift_comp_desc R m n
example : rootsUnityPowerRootCover R m n ≃ₐ[R] rootsUnityAlgebra R (m*n) := rootsUnityPowerRootEquiv R m n
example : rootsUnityPowerRootEquiv R m n (rootsUnityPowerRootCoverRoot R m n) =
    AdjoinRoot.root ((X : R[X]) ^ (m*n) - 1) := rootsUnityPowerRootEquiv_root R m n
example : (rootsUnityPowerRootEquiv R m n).symm (AdjoinRoot.root ((X : R[X]) ^ (m*n) - 1)) =
    rootsUnityPowerRootCoverRoot R m n := rootsUnityPowerRootEquiv_symm_root R m n
example : Algebra (rootsUnityAlgebra R n) (rootsUnityAlgebra R (m*n)) := rootsUnityPowerAlgebra R m n
example :
    letI := rootsUnityPowerAlgebra R m n
    rootsUnityPowerRootCover R m n ≃ₐ[rootsUnityAlgebra R n] rootsUnityAlgebra R (m*n) :=
  rootsUnityPowerRootRelativeEquiv R m n
example :
    letI := rootsUnityPowerAlgebra R m n
    (rootsUnityPowerRootRelativeEquiv R m n).toRingEquiv =
      (rootsUnityPowerRootEquiv R m n).toRingEquiv := rootsUnityPowerRootRelativeEquiv_underlying R m n
example :
    letI := rootsUnityPowerAlgebra R m n
    rootsUnityPowerRootRelativeEquiv R m n (rootsUnityPowerRootCoverRoot R m n) =
      AdjoinRoot.root ((X : R[X]) ^ (m*n) - 1) := rootsUnityPowerRootRelativeEquiv_root R m n
