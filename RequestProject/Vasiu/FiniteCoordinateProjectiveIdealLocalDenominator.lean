import RequestProject.Vasiu.FiniteCoordinateHomogeneousPolynomialChartFractions

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM.FiniteCoordinate
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] {ι : Type}

abbrev polynomialProjectiveIdealChart
    (I : (Proj (MvPolynomial.homogeneousSubmodule ι R)).IdealSheafData) (i : ι) :=
  projectiveIdealChart (MvPolynomial.homogeneousSubmodule ι R) I (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X R i) (by decide : 0 < (1 : ℕ))

theorem polynomialProjectiveIdealChart_overlap
    (I : (Proj (MvPolynomial.homogeneousSubmodule ι R)).IdealSheafData) (i j : ι) :
    (polynomialProjectiveIdealChart I i).map (polynomialChartOverlapLeft i j) =
      (polynomialProjectiveIdealChart I j).map (polynomialChartOverlapRight i j) := by
  have hL := projectiveIdealChart_map_awayMap
    (MvPolynomial.homogeneousSubmodule ι R) I
    (MvPolynomial.isHomogeneous_X R i) (MvPolynomial.isHomogeneous_X R j)
    (by decide : 0 < (1 : ℕ)) (by decide : 0 < (1 : ℕ))
    (rfl : (MvPolynomial.X i : MvPolynomial ι R) * MvPolynomial.X j = _)
  have hR := projectiveIdealChart_map_awayMap
    (MvPolynomial.homogeneousSubmodule ι R) I
    (MvPolynomial.isHomogeneous_X R j) (MvPolynomial.isHomogeneous_X R i)
    (by decide : 0 < (1 : ℕ)) (by decide : 0 < (1 : ℕ))
    (mul_comm (MvPolynomial.X i : MvPolynomial ι R) (MvPolynomial.X j))
  exact hL.trans hR.symm

/-- A section in the actual ideal on chart i acquires membership in the
actual chart-j ideal after multiplying its homogeneous numerator by a power
of Xi. The sole compatibility premise is derived from the SAME ideal sheaf. -/
theorem projectiveIdeal_exists_coordinate_power_mem_chart
    (I : (Proj (MvPolynomial.homogeneousSubmodule ι R)).IdealSheafData)
    (n : ℕ) (F : MvPolynomial ι R) (hF : F.IsHomogeneous n) (i j : ι)
    (hi : homogeneousPolynomialChartElement n F hF i ∈ polynomialProjectiveIdealChart I i) :
    ∃ N : ℕ, homogeneousPolynomialChartElement (N+n) ((MvPolynomial.X i)^N * F)
      ((MvPolynomial.isHomogeneous_X_pow i N).mul hF) j ∈ polynomialProjectiveIdealChart I j := by
  let Ji := polynomialProjectiveIdealChart I i
  let Jj := polynomialProjectiveIdealChart I j
  let L := polynomialChartOverlapLeft (R := R) i j
  let M := polynomialChartOverlapRight (R := R) i j
  let t := polynomialChartRatio (R := R) j i
  have hcompat : Ji.map L = Jj.map M := polynomialProjectiveIdealChart_overlap I i j
  have hm : M (homogeneousPolynomialChartElement n F hF j) ∈ Jj.map M := by
    apply (Ideal.unit_mul_mem_iff_mem _
      ((polynomialChartOverlapRatio_isUnit (R := R) i j).pow n)).mp
    rw [← homogeneousPolynomialChartElement_overlap n F hF i j]
    rw [← hcompat]
    exact Ideal.mem_map_of_mem L hi
  letI := M.toAlgebra
  letI : IsLocalization.Away t
      (Away (MvPolynomial.homogeneousSubmodule ι R)
        ((MvPolynomial.X i : MvPolynomial ι R) * MvPolynomial.X j)) :=
    Away.isLocalization_mul (MvPolynomial.isHomogeneous_X R j)
      (MvPolynomial.isHomogeneous_X R i) (mul_comm (MvPolynomial.X i) (MvPolynomial.X j))
      (by decide : (1 : ℕ) ≠ 0)
  have hloc : algebraMap (Away (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.X j))
      (Away (MvPolynomial.homogeneousSubmodule ι R)
        ((MvPolynomial.X i : MvPolynomial ι R) * MvPolynomial.X j))
      (homogeneousPolynomialChartElement n F hF j) ∈ Jj.map (algebraMap _ _) := hm
  obtain ⟨s,hs,hsmem⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers t) _ Jj (homogeneousPolynomialChartElement n F hF j)).mp hloc
  obtain ⟨N,rfl⟩ := hs
  refine ⟨N,?_⟩
  rw [homogeneousPolynomialChartElement_coordinate_mul]
  exact hsmem

end VasiuICM.FiniteCoordinate
#print axioms VasiuICM.FiniteCoordinate.polynomialProjectiveIdealChart_overlap
#print axioms VasiuICM.FiniteCoordinate.projectiveIdeal_exists_coordinate_power_mem_chart
