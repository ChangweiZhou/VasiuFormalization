import RequestProject.Reuse.RootsOfUnityAffineGeometry

/-! A literal power-coordinate map and its relative monic root-adjoining lift. -/
noncomputable section
universe u
open Polynomial
namespace VasiuICM
variable (R : Type u) [CommRing R] (m n : ℕ)

/-- The power map on coordinates sends x to z^m. -/
def rootsUnityPowerAlgHom : rootsUnityAlgebra R n →ₐ[R] rootsUnityAlgebra R (m * n) :=
  AdjoinRoot.liftAlgHom ((X : R[X]) ^ n - 1)
    (Algebra.ofId R (rootsUnityAlgebra R (m * n)))
    (AdjoinRoot.root ((X : R[X]) ^ (m * n) - 1) ^ m) (by
      have h : (AdjoinRoot.root ((X : R[X]) ^ (m * n) - 1) ^ m) ^ n = 1 := by
        rw [← pow_mul, rootsUnityAlgebra_root_pow]
      simpa using! sub_eq_zero.mpr h)

@[simp] theorem rootsUnityPowerAlgHom_root :
    rootsUnityPowerAlgHom R m n (AdjoinRoot.root ((X : R[X]) ^ n - 1)) =
      AdjoinRoot.root ((X : R[X]) ^ (m * n) - 1) ^ m :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Adjoin an mth root of the universal nth root, over its actual coordinate algebra. -/
abbrev rootsUnityPowerRootCover :=
  AdjoinRoot ((X : (rootsUnityAlgebra R n)[X]) ^ m -
    C (AdjoinRoot.root ((X : R[X]) ^ n - 1)))

def rootsUnityPowerRootCoverRoot : rootsUnityPowerRootCover R m n :=
  AdjoinRoot.root ((X : (rootsUnityAlgebra R n)[X]) ^ m -
    C (AdjoinRoot.root ((X : R[X]) ^ n - 1)))

/-- The new root lifts the original universal point under the mth-power map. -/
theorem rootsUnityPowerRootCoverRoot_pow :
    rootsUnityPowerRootCoverRoot R m n ^ m =
      algebraMap (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n)
        (AdjoinRoot.root ((X : R[X]) ^ n - 1)) := by
  have h := AdjoinRoot.aeval_algHom_eq_zero
    ((X : (rootsUnityAlgebra R n)[X]) ^ m - C (AdjoinRoot.root ((X : R[X]) ^ n - 1)))
    (AlgHom.id (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n))
  simpa [rootsUnityPowerRootCoverRoot, sub_eq_zero] using! h

/-- The lifted point is an actual (mn)th root of unity. -/
theorem rootsUnityPowerRootCoverRoot_order :
    rootsUnityPowerRootCoverRoot R m n ^ (m * n) = 1 := by
  rw [pow_mul, rootsUnityPowerRootCoverRoot_pow, ← map_pow, rootsUnityAlgebra_root_pow, map_one]

/-- The literal lifted point gives a map from the (mn)th-root coordinate algebra. -/
def rootsUnityPowerRootCoverLift :
    rootsUnityAlgebra R (m * n) →ₐ[R] rootsUnityPowerRootCover R m n :=
  AdjoinRoot.liftAlgHom ((X : R[X]) ^ (m * n) - 1)
    (Algebra.ofId R (rootsUnityPowerRootCover R m n))
    (rootsUnityPowerRootCoverRoot R m n) (by
      simpa using! sub_eq_zero.mpr (rootsUnityPowerRootCoverRoot_order R m n))

@[simp] theorem rootsUnityPowerRootCoverLift_root :
    rootsUnityPowerRootCoverLift R m n (AdjoinRoot.root ((X : R[X]) ^ (m * n) - 1)) =
      rootsUnityPowerRootCoverRoot R m n := AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The lift is compatible with the actual power-coordinate map and native tower action. -/
theorem rootsUnityPowerRootCoverLift_comp :
    (rootsUnityPowerRootCoverLift R m n).comp (rootsUnityPowerAlgHom R m n) =
      Algebra.algHom R (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n) := by
  apply AdjoinRoot.algHom_ext
  simp only [AlgHom.comp_apply, rootsUnityPowerAlgHom_root, map_pow,
    rootsUnityPowerRootCoverLift_root]
  exact rootsUnityPowerRootCoverRoot_pow R m n

/-- The actual relative root-adjoining algebra is finite free, flat and finitely presented. -/
theorem rootsUnityPowerRootCover_finite_free_flat_fp (hm : m ≠ 0) :
    Module.Free (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n) ∧
    Module.Finite (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n) ∧
    Module.Flat (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n) ∧
    Algebra.FinitePresentation (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n) := by
  have hmonic : ((X : (rootsUnityAlgebra R n)[X]) ^ m -
      C (AdjoinRoot.root ((X : R[X]) ^ n - 1))).Monic :=
    monic_X_pow_sub_C _ hm
  letI : Module.Free (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n) := hmonic.free_adjoinRoot
  letI : Module.Finite (rootsUnityAlgebra R n) (rootsUnityPowerRootCover R m n) := hmonic.finite_adjoinRoot
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
end VasiuICM
