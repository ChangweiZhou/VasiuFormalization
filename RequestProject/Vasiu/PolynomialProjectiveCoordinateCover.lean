import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The actual finite standard coordinate cover, over every commutative base. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

theorem polynomialProjectiveSpace_coordinate_cover (N : ℕ) (R : Type u) [CommRing R] :
    (⨆ j : Fin N, Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin N) R)
      (MvPolynomial.X j)) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top'
  · intro i
    exact ⟨1,MvPolynomial.isHomogeneous_X R i⟩
  · let B := Algebra.adjoin (MvPolynomial.homogeneousSubmodule (Fin N) R 0)
      (Set.range (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R))
    apply top_unique
    intro p hp
    clear hp
    change p ∈ B
    induction p using MvPolynomial.induction_on with
    | C r =>
      have h := B.algebraMap_mem
        (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin N) R 0) r)
      simpa only [SetLike.GradeZero.algebraMap_apply,SetLike.GradeZero.coe_algebraMap,
        MvPolynomial.algebraMap_eq] using h
    | add p q hp hq => exact B.add_mem hp hq
    | mul_X p i hp => exact B.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

end VasiuICM
#print axioms VasiuICM.polynomialProjectiveSpace_coordinate_cover
