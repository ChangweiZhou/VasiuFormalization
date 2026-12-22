import RequestProject.Vasiu.FiniteCoordinateProjectiveIdealLocalDenominator

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM.FiniteCoordinate
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] {ι : Type}

theorem polynomialChartRatio_self (i : ι) : polynomialChartRatio (R := R) i i = 1 := by
  apply HomogeneousLocalization.val_injective _
  simp only [polynomialChartRatio,Away.isLocalizationElem,Away.val_mk,pow_one,val_one]
  exact Localization.mk_self (⟨MvPolynomial.X i,1,by simp⟩ :
    Submonoid.powers (MvPolynomial.X i : MvPolynomial ι R))

/-- A finite coordinate cover permits ONE actual numerator power to clear
all chart ideal-membership conditions simultaneously. -/
theorem projectiveIdeal_exists_coordinate_power_mem_all_charts [Fintype ι]
    (I : (Proj (MvPolynomial.homogeneousSubmodule ι R)).IdealSheafData)
    (n : ℕ) (F : MvPolynomial ι R) (hF : F.IsHomogeneous n) (i : ι)
    (hi : homogeneousPolynomialChartElement n F hF i ∈ polynomialProjectiveIdealChart I i) :
    ∃ N : ℕ, (∀ j, homogeneousPolynomialChartElement (N+n) ((MvPolynomial.X i)^N * F)
      ((MvPolynomial.isHomogeneous_X_pow i N).mul hF) j ∈ polynomialProjectiveIdealChart I j) ∧
      homogeneousPolynomialChartElement (N+n) ((MvPolynomial.X i)^N * F)
        ((MvPolynomial.isHomogeneous_X_pow i N).mul hF) i =
        homogeneousPolynomialChartElement n F hF i := by
  classical
  choose N hN using fun j => projectiveIdeal_exists_coordinate_power_mem_chart I n F hF i j hi
  let M := ∑ j, N j
  refine ⟨M,?_,?_⟩
  · intro j
    rw [homogeneousPolynomialChartElement_coordinate_mul n M F hF i j]
    have hj := hN j
    rw [homogeneousPolynomialChartElement_coordinate_mul n (N j) F hF i j] at hj
    have hle : N j ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hle
    rw [ha,pow_add,mul_assoc]
    simpa only [mul_left_comm,mul_assoc] using!
      (polynomialProjectiveIdealChart I j).mul_mem_left ((polynomialChartRatio (R := R) j i)^a) hj
  · rw [homogeneousPolynomialChartElement_coordinate_mul n M F hF i i,polynomialChartRatio_self,one_pow,one_mul]

/-- Reverse presentation at one ACTUAL chart: every element of its ideal
is represented by an all-chart-admissible homogeneous numerator. No supplied
homogeneous presentation, radicalization, or global-section finiteness enters. -/
theorem projectiveIdeal_chart_element_has_global_homogeneous_numerator [Fintype ι]
    (I : (Proj (MvPolynomial.homogeneousSubmodule ι R)).IdealSheafData) (i : ι)
    (z : Away (MvPolynomial.homogeneousSubmodule ι R) (MvPolynomial.X i))
    (hz : z ∈ polynomialProjectiveIdealChart I i) :
    ∃ (n : ℕ) (F : MvPolynomial ι R) (hF : F.IsHomogeneous n),
      (∀ j, homogeneousPolynomialChartElement n F hF j ∈ polynomialProjectiveIdealChart I j) ∧
      homogeneousPolynomialChartElement n F hF i = z := by
  obtain ⟨n,F,hF,hzF⟩ := Away.mk_surjective (MvPolynomial.homogeneousSubmodule ι R)
    (MvPolynomial.isHomogeneous_X R i) z
  have hhom : F.IsHomogeneous n := by simpa using! hF
  have heq : homogeneousPolynomialChartElement n F hhom i = z := hzF
  have hi : homogeneousPolynomialChartElement n F hhom i ∈ polynomialProjectiveIdealChart I i :=
    heq.symm ▸ hz
  obtain ⟨N,hall,hread⟩ := projectiveIdeal_exists_coordinate_power_mem_all_charts I n F hhom i hi
  exact ⟨N+n,(MvPolynomial.X i)^N*F,
    (MvPolynomial.isHomogeneous_X_pow i N).mul hhom,hall,hread.trans heq⟩

end VasiuICM.FiniteCoordinate
#print axioms VasiuICM.FiniteCoordinate.projectiveIdeal_exists_coordinate_power_mem_all_charts
#print axioms VasiuICM.FiniteCoordinate.projectiveIdeal_chart_element_has_global_homogeneous_numerator
