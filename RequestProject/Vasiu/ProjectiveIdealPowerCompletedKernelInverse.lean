import RequestProject.Vasiu.ProjectiveIdealPowerCompletedKernelSections
import RequestProject.Vasiu.CoefficientCompletedKernelEvaluation

/-! Inverse to the actual original section-tower comparison: evaluate a
completed zero-cocycle and use the produced original global-section inverses.
No algebraization is claimed. -/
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

def projectiveIdealPowerCompletedKernelSections
    (y : LinearMap.ker ((coefficientCompletedUnderlyingCochainComplex R a
      (projectiveIdealQuotientCechComplex N R I)).d 0 1).hom) (n : ℕ) :
    Γ(idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) n,⊤) :=
  (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a n).symm
    (coefficientCompletedKernelEvaluation R a (projectiveIdealQuotientCechComplex N R I) n y)

theorem projectiveIdealPowerCompletedKernelSections_readback
    (y : LinearMap.ker ((coefficientCompletedUnderlyingCochainComplex R a
      (projectiveIdealQuotientCechComplex N R I)).d 0 1).hom) (n : ℕ) :
    projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a n
      (projectiveIdealPowerCompletedKernelSections N R I a y n) =
    coefficientCompletedKernelEvaluation R a (projectiveIdealQuotientCechComplex N R I) n y :=
  (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a n).apply_symm_apply _

theorem projectiveIdealPowerCompletedKernelSections_compatible
    (y : LinearMap.ker ((coefficientCompletedUnderlyingCochainComplex R a
      (projectiveIdealQuotientCechComplex N R I)).d 0 1).hom)
    {m n : ℕ} (h : m ≤ n) :
    (idealPowerFamilyInclusion a (I.subschemeι ≫ polynomialProjectiveStructure N R) h).appTop.hom
      (projectiveIdealPowerCompletedKernelSections N R I a y n) =
        projectiveIdealPowerCompletedKernelSections N R I a y m := by
  apply (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a m).injective
  apply Subtype.ext
  rw [projectiveIdealPowerCompletedKernelSections_readback]
  have ht := projectiveIdealPowerAdicGlobalSectionsKernelEquiv_transition N R I a h
    (projectiveIdealPowerCompletedKernelSections N R I a y n)
  rw [projectiveIdealPowerCompletedKernelSections_readback] at ht
  refine ht.symm.trans ?_
  change ((coefficientAdicCochainTransition R a (projectiveIdealQuotientCechComplex N R I)
    (Nat.add_le_add_right h 1)).f 0).hom _ = _
  rw [coefficientAdicCochainTransition_component]
  exact coefficientCompletedKernelEvaluation_transition R a
    (projectiveIdealQuotientCechComplex N R I) h y

end VasiuICM
#print axioms VasiuICM.projectiveIdealPowerCompletedKernelSections_compatible
