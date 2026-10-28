import RequestProject.Vasiu.ProjectiveIdealPowerCompletedKernelEquiv

/-! The compatible original section towers use POINTWISE structural R-actions,
not an action transported from the completed kernel. -/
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

def projectiveIdealPowerSectionsAlgebra (n : ℕ) :
    Algebra R Γ(idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) n,⊤) :=
  (projectiveIdealPowerOriginalStructure N R I a n).sectionsAlgebra ⊤
attribute [local instance] projectiveIdealPowerSectionsAlgebra

theorem projectiveIdealPowerSectionsRestriction_smul {m n : ℕ} (h : m ≤ n) (r : R)
    (z : Γ(idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) n,⊤)) :
    (idealPowerFamilyInclusion a (I.subschemeι ≫ polynomialProjectiveStructure N R) h).appTop.hom
      (r • z) = r •
    (idealPowerFamilyInclusion a (I.subschemeι ≫ polynomialProjectiveStructure N R) h).appTop.hom z := by
  apply (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a m).injective
  apply Subtype.ext
  have ht := projectiveIdealPowerAdicGlobalSectionsKernelEquiv_transition N R I a h z
  have htr := projectiveIdealPowerAdicGlobalSectionsKernelEquiv_transition N R I a h (r • z)
  rw [map_smul (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a n) r z] at htr
  rw [map_smul (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a m) r
    ((idealPowerFamilyInclusion a (I.subschemeι ≫ polynomialProjectiveStructure N R) h).appTop.hom z)]
  refine htr.symm.trans ?_
  change ((coefficientAdicCochainTransition R a (projectiveIdealQuotientCechComplex N R I)
    (Nat.add_le_add_right h 1)).f 0).hom (r • _) = r • _
  rw [map_smul]
  exact congrArg (fun x => r • x) ht

def projectiveIdealPowerCompatibleSectionsSubmodule :
    Submodule R (∀ n : ℕ, Γ(idealPowerFamily a
      (I.subschemeι ≫ polynomialProjectiveStructure N R) n,⊤)) where
  carrier := {z | ∀ {m n : ℕ} (h : m ≤ n),
    (idealPowerFamilyInclusion a (I.subschemeι ≫ polynomialProjectiveStructure N R) h).appTop.hom
      (z n) = z m}
  zero_mem' := by intro m n h; exact map_zero _
  add_mem' := by
    intro z w hz hw m n h
    change (idealPowerFamilyInclusion a
      (I.subschemeι ≫ polynomialProjectiveStructure N R) h).appTop.hom
      (z n + w n) = z m + w m
    rw [map_add,hz h,hw h]
  smul_mem' := by
    intro r z hz m n h
    change (idealPowerFamilyInclusion a
      (I.subschemeι ≫ polynomialProjectiveStructure N R) h).appTop.hom
      (r • z n) = r • z m
    rw [projectiveIdealPowerSectionsRestriction_smul,hz h]

end VasiuICM
#print axioms VasiuICM.projectiveIdealPowerSectionsRestriction_smul
#print axioms VasiuICM.projectiveIdealPowerCompatibleSectionsSubmodule
