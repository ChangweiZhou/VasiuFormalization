import RequestProject.Vasiu.ProjectiveIdealCompletedRingSectionsHom
import RequestProject.Vasiu.CoefficientTensorNativeCompletionRingEquiv
import RequestProject.Vasiu.CoefficientPowerFamilyScalarConstants
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] projectiveIdealOriginalSectionsAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

theorem projectiveIdealCompletedRingSectionsHom_tmul (n : ℕ)
    (r : AdicCompletion a R) (b : Γ(I.subscheme,⊤)) :
    (projectiveIdealCompletedRingSectionsHom N R I a
      (coefficientTensorNativeCompletionMap R Γ(I.subscheme,⊤) a (r ⊗ₜ[R] b))).val n =
      (pullback.snd (I.subschemeι ≫ polynomialProjectiveStructure N R)
        (idealPowerCoefficientStructure a n)).appTop.hom
        ((Scheme.ΓSpecIso (.of (R ⧸ a^(n+1)))).inv.hom
          (AdicCompletion.evalₐ a (n+1) r)) *
      (pullback.fst (I.subschemeι ≫ polynomialProjectiveStructure N R)
        (idealPowerCoefficientStructure a n)).appTop.hom b := by
  obtain ⟨c,hc⟩ := Ideal.Quotient.mk_surjective (r.val (n+1))
  have hcoord := coefficientTensorNativeCompletionMap_tmul_coordinate R Γ(I.subscheme,⊤) a
    r b (n+1) c hc.symm
  change (projectiveIdealCompletedRingSectionsMap N R I a
    (coefficientTensorNativeCompletionMap R Γ(I.subscheme,⊤) a (r ⊗ₜ[R] b))).val n = _
  rw [projectiveIdealCompletedRingSectionsMap_representative N R I a _ n
    (algebraMap R Γ(I.subscheme,⊤) c * b) hcoord]
  rw [map_mul,coefficientPowerFamily_original_scalar,
    adicCompletion_eval_eq_of_coordinate a (n+1) r c hc.symm]

end VasiuICM
#print axioms VasiuICM.projectiveIdealCompletedRingSectionsHom_tmul
