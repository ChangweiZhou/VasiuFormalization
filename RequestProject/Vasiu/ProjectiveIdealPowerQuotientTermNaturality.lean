import RequestProject.Vasiu.ProjectiveIdealQuotientTransitionLinearComp
import RequestProject.Vasiu.ProjectiveIdealPowerQuotientCochainComparison

/-! The actual projective coefficient-thickening cochain comparisons
commute with the ORIGINAL ideal-power transitions. No inverse-limit or
completion operation is introduced. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] globalQuotientCommRing globalQuotientAlgebra
  globalQuotientModule globalQuotientTermModule
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

local instance powerWeightZeroSelfModule (S : Finset (Fin N)) :
    Module (partialLaurentWeightComponent N S R 0)
      (partialLaurentWeightComponent N S R 0) := Semiring.toModule
local instance powerOrderedWeightZeroSelfModules (m : ℕ) :
    ∀ S : OrderedLaurentIndex N m,
      Module (partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R 0)
        (partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R 0) :=
  fun S => powerWeightZeroSelfModule N R (orderedLaurentCoordinateSet S)

theorem projectiveIdealPowerQuotientTermEquiv_transition {m n : ℕ} (h : m ≤ n)
    (q : ℕ) (x : ProjectiveIdealQuotientCechTerm N R I q ⧸
      (a^(n+1) • (⊤ : Submodule R (ProjectiveIdealQuotientCechTerm N R I q)))) :
    projectiveIdealPowerQuotientTermEquiv N R I a m q
      (Submodule.factorPow a (ProjectiveIdealQuotientCechTerm N R I q)
        (Nat.add_le_add_right h 1) x) =
    projectiveIdealQuotientTransitionLinear N R (projectiveIdealPowerKernel_antitone N R I a h) q
      (projectiveIdealPowerQuotientTermEquiv N R I a n q x) := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro s
  change projectiveIdealPowerQuotientTermEquiv N R I a m q (Submodule.Quotient.mk s) = _
  rw [projectiveIdealPowerQuotientTermEquiv_mk,projectiveIdealPowerQuotientTermEquiv_mk]
  exact (projectiveIdealQuotientTransitionLinear_comp_apply N R
    (projectiveIdeal_le_powerKernel N R I a n)
    (projectiveIdealPowerKernel_antitone N R I a h) q s).symm


end VasiuICM
#print axioms VasiuICM.projectiveIdealPowerQuotientTermEquiv_transition
