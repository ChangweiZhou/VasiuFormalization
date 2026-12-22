import RequestProject.Vasiu.ProjectiveIdealCompletedSectionsTowerReadback

/-! The actual finite-thickening restriction of an original section is the
canonical coefficient quotient of its original Cech cocycle. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] globalQuotientCommRing globalQuotientAlgebra
  globalQuotientModule globalQuotientTermModule projectiveIdealPowerSectionsAlgebra
  projectiveIdealOriginalSectionsAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

theorem projectiveIdealPowerGlobalSectionsKernelEquiv_original (n : ℕ) (b : Γ(I.subscheme,⊤)) :
    (projectiveIdealPowerGlobalSectionsKernelEquiv N R I a n
      ((pullback.fst (I.subschemeι ≫ polynomialProjectiveStructure N R)
        (idealPowerCoefficientStructure a n)).appTop.hom b)).val =
    projectiveIdealQuotientTransitionLinear N R (projectiveIdeal_le_powerKernel N R I a n) 0
      (projectiveIdealOriginalSectionsCocycleLinear N R I b) := by
  rw [projectiveIdealPowerGlobalSectionsKernelEquiv_apply,
    projectiveIdealQuotientTransitionLinear_apply]
  change projectiveIdealGlobalToQuotient N R (projectiveIdealPowerKernel N R I a n)
    ((projectiveIdealPowerImageIso N R I a n).inv.appTop.hom
      ((pullback.fst (I.subschemeι ≫ polynomialProjectiveStructure N R)
        (idealPowerCoefficientStructure a n)).appTop.hom b)) =
      projectiveIdealQuotientCechInclusionMap N R (projectiveIdeal_le_powerKernel N R I a n) 0
        (projectiveIdealGlobalToQuotient N R I b)
  rw [projectiveIdealGlobalToQuotient_inclusion]
  apply congrArg (projectiveIdealGlobalToQuotient N R (projectiveIdealPowerKernel N R I a n))
  have he : (projectiveIdealPowerImageIso N R I a n).inv ≫
      pullback.fst (I.subschemeι ≫ polynomialProjectiveStructure N R)
        (idealPowerCoefficientStructure a n) =
      Scheme.IdealSheafData.inclusion (projectiveIdeal_le_powerKernel N R I a n) := by
    rw [← projectiveIdealPowerImageIso_original_readback,
      (projectiveIdealPowerImageIso N R I a n).inv_hom_id_assoc]
  have ha := congrArg (fun f => f.appTop) he
  try dsimp only at ha
  rw [Scheme.Hom.comp_appTop] at ha
  exact ConcreteCategory.congr_hom ha b

theorem projectiveIdealPowerAdicGlobalSectionsKernelEquiv_original_mk
    (n : ℕ) (b : Γ(I.subscheme,⊤)) :
    (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a n
      ((pullback.fst (I.subschemeι ≫ polynomialProjectiveStructure N R)
        (idealPowerCoefficientStructure a n)).appTop.hom b)).val =
      Submodule.Quotient.mk (projectiveIdealOriginalSectionsCocycleLinear N R I b) := by
  apply (projectiveIdealPowerQuotientTermEquiv N R I a n 0).injective
  rw [projectiveIdealPowerAdicGlobalSectionsKernelEquiv_term_readback,
    projectiveIdealPowerQuotientTermEquiv_mk]
  exact projectiveIdealPowerGlobalSectionsKernelEquiv_original N R I a n b

end VasiuICM
#print axioms VasiuICM.projectiveIdealPowerGlobalSectionsKernelEquiv_original
#print axioms VasiuICM.projectiveIdealPowerAdicGlobalSectionsKernelEquiv_original_mk
