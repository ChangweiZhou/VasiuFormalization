import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

noncomputable section
universe u
open AlgebraicGeometry TopologicalSpace
namespace VasiuICM

/-- Native ideal-sheaf locality with genuine affine ideal equalities at every
point. It does not manufacture a quasi-coherent ideal from arbitrary ideals. -/
theorem idealSheaf_eq_of_local_affine_equalities {X : Scheme.{u}}
    (I J : X.IdealSheafData)
    (h : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ I.ideal U = J.ideal U) : I = J := by
  classical
  choose U hx hIJ using h
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U
  · apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x,hx x⟩
  · exact hIJ

end VasiuICM
#print axioms VasiuICM.idealSheaf_eq_of_local_affine_equalities
