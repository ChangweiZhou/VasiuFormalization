import RequestProject.Reuse.RootsOfUnityCoordinateBasis

/-! Literal root-power coordinates over every commutative base ring, including the zero ring. -/
noncomputable section
universe u
open Polynomial
namespace VasiuICM
variable (R : Type u) [CommRing R] (n : ℕ) [NeZero n]

/-- A Fin n basis is meaningful even over the zero ring; numerical finrank is not used. -/
def rootsUnityCoordinateBasisAnyBase : Module.Basis (Fin n) R (rootsUnityAlgebra R n) := by
  classical
  exact if h : Nontrivial R then
    letI : Nontrivial R := h
    rootsUnityCoordinateBasis R n
  else
    letI : Subsingleton R := not_nontrivial_iff_subsingleton.mp h
    Module.Basis.ofRepr (Module.subsingletonEquiv R (rootsUnityAlgebra R n) (Fin n))

/-- Over a nonzero base this is the original accepted basis, not a coordinate change. -/
theorem rootsUnityCoordinateBasisAnyBase_eq [Nontrivial R] :
    rootsUnityCoordinateBasisAnyBase R n = rootsUnityCoordinateBasis R n := by
  classical
  simp only [rootsUnityCoordinateBasisAnyBase, dif_pos (inferInstance : Nontrivial R)]

/-- Every basis vector is the literal root power, also in the zero-ring case. -/
theorem rootsUnityCoordinateBasisAnyBase_apply (i : Fin n) :
    rootsUnityCoordinateBasisAnyBase R n i =
      AdjoinRoot.root ((X : R[X]) ^ n - 1) ^ (i : ℕ) := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
      letI : Subsingleton R := h
      letI : Subsingleton (rootsUnityAlgebra R n) := Module.subsingleton R (rootsUnityAlgebra R n)
      exact Subsingleton.elim _ _
  | inr h =>
      letI : Nontrivial R := h
      rw [rootsUnityCoordinateBasisAnyBase_eq, rootsUnityCoordinateBasis_apply]

/-- The actual coordinate algebra has a free presentation by n coefficients over any base. -/
def rootsUnityCoordinateEquivAnyBase : rootsUnityAlgebra R n ≃ₗ[R] (Fin n → R) :=
  (rootsUnityCoordinateBasisAnyBase R n).equivFun

/-- The inverse coordinate map evaluates the original root-power polynomial. -/
theorem rootsUnityCoordinateEquivAnyBase_symm_apply (c : Fin n → R) :
    (rootsUnityCoordinateEquivAnyBase R n).symm c =
      ∑ i : Fin n, c i • AdjoinRoot.root ((X : R[X]) ^ n - 1) ^ (i : ℕ) := by
  change (rootsUnityCoordinateBasisAnyBase R n).equivFun.symm c = _
  rw [Module.Basis.equivFun_symm_apply]
  simp only [rootsUnityCoordinateBasisAnyBase_apply]
end VasiuICM
