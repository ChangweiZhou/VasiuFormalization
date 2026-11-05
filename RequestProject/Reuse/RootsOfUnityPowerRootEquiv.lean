import RequestProject.Reuse.RootsOfUnityPowerRootCover

/-! The explicit relative algebra equivalence for the roots-of-unity power map. -/
noncomputable section
universe u
open Polynomial
namespace VasiuICM
variable (R : Type u) [CommRing R] (m n : ℕ)

/-- Substitute the literal (mn)th root for the relative root, and x=z^m on coefficients. -/
def rootsUnityPowerRootDesc :
    rootsUnityPowerRootCover R m n →ₐ[R] rootsUnityAlgebra R (m * n) :=
  AdjoinRoot.liftAlgHom
    ((X : (rootsUnityAlgebra R n)[X]) ^ m - C (AdjoinRoot.root ((X : R[X]) ^ n - 1)))
    (rootsUnityPowerAlgHom R m n)
    (AdjoinRoot.root ((X : R[X]) ^ (m * n) - 1)) (by
      simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
      change AdjoinRoot.root ((X : R[X]) ^ (m * n) - 1) ^ m -
        rootsUnityPowerAlgHom R m n (AdjoinRoot.root ((X : R[X]) ^ n - 1)) = 0
      rw [rootsUnityPowerAlgHom_root, sub_self])

@[simp] theorem rootsUnityPowerRootDesc_root :
    rootsUnityPowerRootDesc R m n (rootsUnityPowerRootCoverRoot R m n) =
      AdjoinRoot.root ((X : R[X]) ^ (m * n) - 1) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

@[simp] theorem rootsUnityPowerRootDesc_algebraMap (b : rootsUnityAlgebra R n) :
    rootsUnityPowerRootDesc R m n
      (algebraMap (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n) b) =
        rootsUnityPowerAlgHom R m n b :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ b

/-- One inverse law is checked on the original absolute coordinate. -/
theorem rootsUnityPowerRootDesc_comp_lift :
    (rootsUnityPowerRootDesc R m n).comp (rootsUnityPowerRootCoverLift R m n) =
      AlgHom.id R (rootsUnityAlgebra R (m * n)) := by
  apply AdjoinRoot.algHom_ext
  simp only [AlgHom.comp_apply, rootsUnityPowerRootCoverLift_root,
    rootsUnityPowerRootDesc_root, AlgHom.id_apply]

/-- The other inverse law is checked separately on coefficients and the relative coordinate. -/
theorem rootsUnityPowerRootLift_comp_desc :
    (rootsUnityPowerRootCoverLift R m n).comp (rootsUnityPowerRootDesc R m n) =
      AlgHom.id R (rootsUnityPowerRootCover R m n) := by
  apply AdjoinRoot.algHom_ext'
  · apply AlgHom.ext
    intro b
    change rootsUnityPowerRootCoverLift R m n
      (rootsUnityPowerRootDesc R m n
        (algebraMap (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n) b)) =
      algebraMap (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n) b
    rw [rootsUnityPowerRootDesc_algebraMap]
    exact DFunLike.congr_fun (rootsUnityPowerRootCoverLift_comp R m n) b
  · change rootsUnityPowerRootCoverLift R m n
      (rootsUnityPowerRootDesc R m n (rootsUnityPowerRootCoverRoot R m n)) =
        rootsUnityPowerRootCoverRoot R m n
    rw [rootsUnityPowerRootDesc_root, rootsUnityPowerRootCoverLift_root]

/-- The literal maps are inverse over the original base ring. -/
def rootsUnityPowerRootEquiv :
    rootsUnityPowerRootCover R m n ≃ₐ[R] rootsUnityAlgebra R (m * n) :=
  AlgEquiv.ofAlgHom (rootsUnityPowerRootDesc R m n) (rootsUnityPowerRootCoverLift R m n)
    (rootsUnityPowerRootDesc_comp_lift R m n) (rootsUnityPowerRootLift_comp_desc R m n)

@[simp] theorem rootsUnityPowerRootEquiv_root :
    rootsUnityPowerRootEquiv R m n (rootsUnityPowerRootCoverRoot R m n) =
      AdjoinRoot.root ((X : R[X]) ^ (m * n) - 1) := rootsUnityPowerRootDesc_root R m n

@[simp] theorem rootsUnityPowerRootEquiv_symm_root :
    (rootsUnityPowerRootEquiv R m n).symm (AdjoinRoot.root ((X : R[X]) ^ (m * n) - 1)) =
      rootsUnityPowerRootCoverRoot R m n := rootsUnityPowerRootCoverLift_root R m n

/-- The relative target action is induced by the actual power-coordinate map. -/
def rootsUnityPowerAlgebra : Algebra (rootsUnityAlgebra R n) (rootsUnityAlgebra R (m * n)) :=
  (rootsUnityPowerAlgHom R m n).toRingHom.toAlgebra

/-- Upgrade the same explicit equivalence to the canonical relative scalar action. -/
def rootsUnityPowerRootRelativeEquiv :
    letI := rootsUnityPowerAlgebra R m n
    rootsUnityPowerRootCover R m n ≃ₐ[rootsUnityAlgebra R n] rootsUnityAlgebra R (m * n) := by
  letI := rootsUnityPowerAlgebra R m n
  exact AlgEquiv.ofRingEquiv (f := (rootsUnityPowerRootEquiv R m n).toRingEquiv)
    (fun b => rootsUnityPowerRootDesc_algebraMap R m n b)

/-- The relative upgrade does not replace either underlying map. -/
theorem rootsUnityPowerRootRelativeEquiv_underlying :
    letI := rootsUnityPowerAlgebra R m n
    (rootsUnityPowerRootRelativeEquiv R m n).toRingEquiv =
      (rootsUnityPowerRootEquiv R m n).toRingEquiv := rfl

/-- Literal generator readback with the canonical relative target action. -/
theorem rootsUnityPowerRootRelativeEquiv_root :
    letI := rootsUnityPowerAlgebra R m n
    rootsUnityPowerRootRelativeEquiv R m n (rootsUnityPowerRootCoverRoot R m n) =
      AdjoinRoot.root ((X : R[X]) ^ (m * n) - 1) := rootsUnityPowerRootDesc_root R m n
end VasiuICM
