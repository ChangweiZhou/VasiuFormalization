import RequestProject.Vasiu.ProjectiveIdealPowerCompatibleSectionsModule

/-! Literal compatible ORIGINAL section families form a pointwise subring.
No structure is transported through a Cech or completion equivalence. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

def projectiveIdealPowerCompatibleSectionsSubring :
    Subring (∀ n : ℕ, Γ(idealPowerFamily a
      (I.subschemeι ≫ polynomialProjectiveStructure N R) n,⊤)) where
  carrier := {z | ∀ {m n : ℕ} (h : m ≤ n),
    (idealPowerFamilyInclusion a (I.subschemeι ≫ polynomialProjectiveStructure N R) h).appTop.hom
      (z n) = z m}
  zero_mem' := by intro m n h; exact map_zero _
  one_mem' := by intro m n h; exact map_one _
  neg_mem' := by
    intro z hz m n h
    change (idealPowerFamilyInclusion a (I.subschemeι ≫ polynomialProjectiveStructure N R) h).appTop.hom
      (-z n) = -z m
    rw [map_neg,hz h]
  add_mem' := by
    intro z w hz hw m n h
    change (idealPowerFamilyInclusion a (I.subschemeι ≫ polynomialProjectiveStructure N R) h).appTop.hom
      (z n + w n) = z m + w m
    rw [map_add,hz h,hw h]
  mul_mem' := by
    intro z w hz hw m n h
    change (idealPowerFamilyInclusion a (I.subschemeι ≫ polynomialProjectiveStructure N R) h).appTop.hom
      (z n * w n) = z m * w m
    rw [map_mul,hz h,hw h]

end VasiuICM
#print axioms VasiuICM.projectiveIdealPowerCompatibleSectionsSubring
