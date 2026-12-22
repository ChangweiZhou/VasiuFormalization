import RequestProject.Vasiu.ProjectiveIdealOrderedGlobalLinear
import RequestProject.Vasiu.ProjectiveIdealOrderedQuotientMap
import RequestProject.Vasiu.OrderedLaurentWeightCochainComplex

/-! Native cochain complex of the SAME actual ordered quotient charts.
Square-zero follows from the produced degreewise quotient surjections and
the exact Laurent restriction differential, not an assumed complex. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)

local instance complexQuotientCommRing (J : Finset (Fin N)) (hJ : J.Nonempty) :
    CommRing (ProjectiveIdealLaurentQuotient N R I J hJ) :=
  Ideal.Quotient.commRing (projectiveIdealLaurentOverlap N J R I hJ)

local instance complexQuotientAlgebra (J : Finset (Fin N)) (hJ : J.Nonempty) :
    Algebra R (ProjectiveIdealLaurentQuotient N R I J hJ) :=
  Ideal.Quotient.algebra R

local instance complexQuotientModule (J : Finset (Fin N)) (hJ : J.Nonempty) :
    Module R (ProjectiveIdealLaurentQuotient N R I J hJ) :=
  (complexQuotientAlgebra N R I J hJ).toModule

local instance complexQuotientTermModule (q : ℕ) :
    Module R (ProjectiveIdealQuotientCechTerm N R I q) :=
  Pi.module (OrderedLaurentIndex N (q+1))
    (fun S => ProjectiveIdealLaurentQuotient N R I (orderedLaurentCoordinateSet S)
      (orderedLaurentCoordinateSet_nonempty S)) R


theorem projectiveIdealQuotientCechDifferentialLinear_sq (q : ℕ)
    (s : ProjectiveIdealQuotientCechTerm N R I q) :
    projectiveIdealQuotientCechDifferentialLinear N R I (q+1)
      (projectiveIdealQuotientCechDifferentialLinear N R I q s) =
      (projectiveIdealOrderedQuotientMap N R I (q+2)) 0 := by
  obtain ⟨a,rfl⟩ := projectiveIdealOrderedQuotientMap_surjective N R I q s
  change projectiveIdealQuotientCechDifferential N R I
    (projectiveIdealQuotientCechDifferential N R I
      (projectiveIdealOrderedQuotientMap N R I q a)) = _
  rw [← projectiveIdealOrderedQuotientMap_differential,
    ← projectiveIdealOrderedQuotientMap_differential,
    orderedLaurentWeightDifferential_sq]

def projectiveIdealQuotientCechComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of
    (fun q => ModuleCat.of R (ProjectiveIdealQuotientCechTerm N R I q))
    (fun q => ModuleCat.ofHom (projectiveIdealQuotientCechDifferentialLinear N R I q))
    (by
      intro q
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      exact (projectiveIdealQuotientCechDifferentialLinear_sq N R I q s).trans
        (LinearMap.map_zero (projectiveIdealOrderedQuotientMap N R I (q+2))))

theorem projectiveIdealQuotientCechComplex_d (q : ℕ) :
    ((projectiveIdealQuotientCechComplex N R I).d q (q+1)).hom =
      projectiveIdealQuotientCechDifferentialLinear N R I q := by
  unfold projectiveIdealQuotientCechComplex
  simp only [CochainComplex.of_d]
  rfl

end VasiuICM
#print axioms VasiuICM.projectiveIdealQuotientCechComplex
#print axioms VasiuICM.projectiveIdealQuotientCechComplex_d
