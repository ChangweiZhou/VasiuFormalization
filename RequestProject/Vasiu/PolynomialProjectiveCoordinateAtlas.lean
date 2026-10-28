import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import RequestProject.Vasiu.PolynomialCoordinateAwayGeneration

/-! The actual standard coordinate cover, over every commutative base. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

theorem polynomialProjectiveSpace_coordinate_cover_general (σ : Type v) (R : Type u) [CommRing R] :
    (⨆ j : σ, Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R)
      (MvPolynomial.X j)) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top'
  · intro i
    exact ⟨1,MvPolynomial.isHomogeneous_X R i⟩
  · let B := Algebra.adjoin (MvPolynomial.homogeneousSubmodule σ R 0)
      (Set.range (MvPolynomial.X : σ → MvPolynomial σ R))
    apply top_unique
    intro p hp
    clear hp
    change p ∈ B
    induction p using MvPolynomial.induction_on with
    | C r =>
      have h := B.algebraMap_mem
        (algebraMap R (MvPolynomial.homogeneousSubmodule σ R 0) r)
      simpa only [SetLike.GradeZero.algebraMap_apply,SetLike.GradeZero.coe_algebraMap,
        MvPolynomial.algebraMap_eq] using h
    | add p q hp hq => exact B.add_mem hp hq
    | mul_X p i hp => exact B.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))


abbrev polynomialCoordinateChartRing (σ : Type v) (R : Type u) [CommRing R] (j : σ) :=
  HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule σ R) (MvPolynomial.X j)

def polynomialProjectiveCoordinateAffineCover (σ : Type v) (R : Type u) [CommRing R] :
    (Proj (MvPolynomial.homogeneousSubmodule σ R)).AffineOpenCover where
  I₀ := σ
  X j := .of (polynomialCoordinateChartRing σ R j)
  f j := Proj.awayι _ _ (MvPolynomial.isHomogeneous_X R j) (by decide : 0 < (1:ℕ))
  idx x := (TopologicalSpace.Opens.mem_iSup.mp ((polynomialProjectiveSpace_coordinate_cover_general σ R).ge
    (Set.mem_univ x))).choose
  covers x := by
    change x ∈ (Proj.awayι _ _ _ _).opensRange
    rw [Proj.opensRange_awayι]
    exact (TopologicalSpace.Opens.mem_iSup.mp ((polynomialProjectiveSpace_coordinate_cover_general σ R).ge
      (Set.mem_univ x))).choose_spec

def polynomialCoordinateChartConstants (σ : Type v) (R : Type u) [CommRing R] (j : σ) :
    R →+* Γ(Spec (.of (polynomialCoordinateChartRing σ R j)),⊤) :=
  (Scheme.ΓSpecIso (.of (polynomialCoordinateChartRing σ R j))).inv.hom.comp
    (polynomialCoordinateAwayConstants j)

def polynomialCoordinateChartRatio (σ : Type v) (R : Type u) [CommRing R] (j k : σ) :
    Γ(Spec (.of (polynomialCoordinateChartRing σ R j)),⊤) :=
  (Scheme.ΓSpecIso (.of (polynomialCoordinateChartRing σ R j))).inv.hom
    (polynomialCoordinateAwayRatio j k)

theorem polynomialCoordinateChartRatio_self (σ : Type v) (R : Type u) [CommRing R] (j : σ) :
    polynomialCoordinateChartRatio σ R j j = 1 := by
  rw [polynomialCoordinateChartRatio,polynomialCoordinateAwayRatio_self,map_one]

end VasiuICM
#print axioms VasiuICM.polynomialProjectiveCoordinateAffineCover
#print axioms VasiuICM.polynomialCoordinateChartRatio_self
