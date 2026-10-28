import RequestProject.Vasiu.ProjectiveIdealPowerQuotientTermNaturality
import RequestProject.Vasiu.ProjectiveIdealPowerQuotientComponentReadback
import RequestProject.Vasiu.ProjectiveIdealPowerAdicGlobalSectionsKernel

/-! Literal original coefficient-thickening restrictions correspond to native
coefficient quotient transitions on degree-zero cocycles. Finite-level only. -/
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

theorem projectiveIdealPowerAdicGlobalSectionsKernelEquiv_term_readback (n : ℕ)
    (z : Γ(idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) n,⊤)) :
    projectiveIdealPowerQuotientTermEquiv N R I a n 0
      (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a n z).val =
        (projectiveIdealPowerGlobalSectionsKernelEquiv N R I a n z).val :=
  congrArg Subtype.val
    (projectiveIdealPowerAdicGlobalSectionsKernelEquiv_readback N R I a n z)

theorem projectiveIdealPowerAdicGlobalSectionsKernelEquiv_transition {m n : ℕ} (h : m ≤ n)
    (z : Γ(idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) n,⊤)) :
    (coefficientAdicCochainTransition R a (projectiveIdealQuotientCechComplex N R I)
      (Nat.add_le_add_right h 1)).f 0
        (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a n z).val =
      (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a m
        ((idealPowerFamilyInclusion a (I.subschemeι ≫ polynomialProjectiveStructure N R) h).appTop.hom z)).val := by
  change ((coefficientAdicCochainTransition R a (projectiveIdealQuotientCechComplex N R I)
      (Nat.add_le_add_right h 1)).f 0).hom _ = _
  rw [coefficientAdicCochainTransition_component]
  apply (projectiveIdealPowerQuotientTermEquiv N R I a m 0).injective
  have ht := projectiveIdealPowerQuotientTermEquiv_transition N R I a h 0
    (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a n z).val
  refine ht.trans ?_
  rw [projectiveIdealPowerAdicGlobalSectionsKernelEquiv_term_readback,
    projectiveIdealPowerAdicGlobalSectionsKernelEquiv_term_readback,
    projectiveIdealQuotientTransitionLinear_apply]
  exact (congrArg Subtype.val
    (projectiveIdealPowerGlobalSectionsKernelEquiv_transition N R I a h z)).symm

end VasiuICM
#print axioms VasiuICM.projectiveIdealPowerAdicGlobalSectionsKernelEquiv_transition
