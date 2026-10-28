import RequestProject.Vasiu.ProjectiveIdealPowerLaurentModuleComparisonMk
import RequestProject.Vasiu.ProjectiveIdealQuotientCochainTransition
import RequestProject.Vasiu.CoefficientAdicCochainFunctor
import Mathlib.LinearAlgebra.Quotient.Pi

/-! The actual coefficient-adic quotient of the original projective
quotient-Cech complex is the complex of the PRODUCED thickening kernel ideal.
Local equivalences are produced from the original affine pullback charts;
the term and cochain maps have canonical quotient-factor readbacks. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] globalQuotientCommRing globalQuotientAlgebra
  globalQuotientModule globalQuotientTermModule

private theorem projectiveFinitePi_ideal_smul_top_eq
    {R : Type*} [CommRing R] {α : Type*} [Fintype α]
    (M : α → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (a : Ideal R) :
    a • (⊤ : Submodule R (∀ i, M i)) =
      Submodule.pi Set.univ (fun i => a • (⊤ : Submodule R (M i))) := by
  ext x
  rw [finitePi_mem_ideal_smul_top_iff]
  simp only [Submodule.mem_pi,Set.mem_univ,true_implies]

variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

def projectiveIdealPowerChartModuleEquiv (n : ℕ) (S : Finset (Fin N)) (hS : S.Nonempty) :
    (ProjectiveIdealLaurentQuotient N R I S hS ⧸
      ((a ^ (n+1)) • (⊤ : Submodule R (ProjectiveIdealLaurentQuotient N R I S hS)))) ≃ₗ[R]
        ProjectiveIdealLaurentQuotient N R (projectiveIdealPowerKernel N R I a n) S hS :=
  (exists_projectiveIdealPowerLaurentModuleEquiv_mk N R I a n S hS).choose

theorem projectiveIdealPowerChartModuleEquiv_mk (n : ℕ) (S : Finset (Fin N)) (hS : S.Nonempty)
    (x : ProjectiveIdealLaurentQuotient N R I S hS) :
    projectiveIdealPowerChartModuleEquiv N R I a n S hS (Submodule.Quotient.mk x) =
      projectiveIdealLaurentInclusionQuotient N R (projectiveIdeal_le_powerKernel N R I a n) S hS x :=
  (exists_projectiveIdealPowerLaurentModuleEquiv_mk N R I a n S hS).choose_spec x

def projectiveIdealPowerQuotientTermEquiv (n q : ℕ) :
    (ProjectiveIdealQuotientCechTerm N R I q ⧸
      ((a ^ (n+1)) • (⊤ : Submodule R (ProjectiveIdealQuotientCechTerm N R I q)))) ≃ₗ[R]
        ProjectiveIdealQuotientCechTerm N R (projectiveIdealPowerKernel N R I a n) q := by
  classical
  let M : OrderedLaurentIndex N (q+1) → Type u := fun S =>
    ProjectiveIdealLaurentQuotient N R I (orderedLaurentCoordinateSet S)
      (orderedLaurentCoordinateSet_nonempty S)
  have h : (a ^ (n+1)) • (⊤ : Submodule R (∀ S, M S)) =
      Submodule.pi Set.univ (fun S => (a ^ (n+1)) • (⊤ : Submodule R (M S))) :=
    projectiveFinitePi_ideal_smul_top_eq M (a ^ (n+1))
  exact (Submodule.quotEquivOfEq _ _ h).trans
    ((Submodule.quotientPi (fun S => (a ^ (n+1)) • (⊤ : Submodule R (M S)))).trans
      (LinearEquiv.piCongrRight fun S => projectiveIdealPowerChartModuleEquiv N R I a n
        (orderedLaurentCoordinateSet S) (orderedLaurentCoordinateSet_nonempty S)))

theorem projectiveIdealPowerQuotientTermEquiv_mk (n q : ℕ)
    (s : ProjectiveIdealQuotientCechTerm N R I q) :
    projectiveIdealPowerQuotientTermEquiv N R I a n q (Submodule.Quotient.mk s) =
      projectiveIdealQuotientTransitionLinear N R (projectiveIdeal_le_powerKernel N R I a n) q s := by
  funext S
  change projectiveIdealPowerChartModuleEquiv N R I a n _ _ (Submodule.Quotient.mk (s S)) = _
  exact projectiveIdealPowerChartModuleEquiv_mk N R I a n _ _ (s S)

def projectiveIdealPowerQuotientCochainIso (n : ℕ) :
    coefficientAdicCochainQuotient R a (projectiveIdealQuotientCechComplex N R I) (n+1) ≅
      projectiveIdealQuotientCechComplex N R (projectiveIdealPowerKernel N R I a n) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (projectiveIdealPowerQuotientTermEquiv N R I a n q).toModuleIso)
    (by
      intro q k hqk
      change q+1=k at hqk
      subst k
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      refine Submodule.Quotient.induction_on _ x ?_
      intro s
      change (projectiveIdealQuotientCechComplex N R (projectiveIdealPowerKernel N R I a n)).d q (q+1)
        (projectiveIdealPowerQuotientTermEquiv N R I a n q (Submodule.Quotient.mk s)) =
        projectiveIdealPowerQuotientTermEquiv N R I a n (q+1)
          (Submodule.Quotient.mk ((projectiveIdealQuotientCechComplex N R I).d q (q+1) s))
      rw [projectiveIdealPowerQuotientTermEquiv_mk,projectiveIdealPowerQuotientTermEquiv_mk]
      change ((projectiveIdealQuotientCechComplex N R
          (projectiveIdealPowerKernel N R I a n)).d q (q+1)).hom
          (projectiveIdealQuotientTransitionLinear N R (projectiveIdeal_le_powerKernel N R I a n) q s) =
        projectiveIdealQuotientTransitionLinear N R (projectiveIdeal_le_powerKernel N R I a n) (q+1)
          (((projectiveIdealQuotientCechComplex N R I).d q (q+1)).hom s)
      rw [projectiveIdealQuotientCechComplex_d,projectiveIdealQuotientCechComplex_d]
      exact (projectiveIdealQuotientTransitionLinear_differential N R
        (projectiveIdeal_le_powerKernel N R I a n) q s).symm)

@[simp] theorem projectiveIdealPowerQuotientCochainIso_hom_mk (n q : ℕ)
    (s : ProjectiveIdealQuotientCechTerm N R I q) :
    (projectiveIdealPowerQuotientCochainIso N R I a n).hom.f q (Submodule.Quotient.mk s) =
      projectiveIdealQuotientTransitionLinear N R (projectiveIdeal_le_powerKernel N R I a n) q s :=
  projectiveIdealPowerQuotientTermEquiv_mk N R I a n q s

end VasiuICM
#print axioms VasiuICM.projectiveIdealPowerQuotientTermEquiv
#print axioms VasiuICM.projectiveIdealPowerQuotientCochainIso
#print axioms VasiuICM.projectiveIdealPowerQuotientCochainIso_hom_mk
