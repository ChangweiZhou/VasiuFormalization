import RequestProject.Vasiu.ProjectiveIdealPowerAdicGlobalSectionsNaturality
import RequestProject.Vasiu.CoefficientCompletedKernelFamilies

/-! A compatible tower of ORIGINAL global sections of actual projective
coefficient thickenings gives a unique zero-cocycle in the native completed
original quotient Cech complex. No algebraization/effectivity is asserted. -/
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

theorem existsUnique_projectiveIdealPowerCompletedKernel_of_sectionsTower
    (z : ∀ n : ℕ, Γ(idealPowerFamily a
      (I.subschemeι ≫ polynomialProjectiveStructure N R) n,⊤))
    (h : ∀ {m n : ℕ} (hmn : m ≤ n),
      (idealPowerFamilyInclusion a (I.subschemeι ≫ polynomialProjectiveStructure N R) hmn).appTop.hom
        (z n) = z m) :
    ∃! y : LinearMap.ker ((coefficientCompletedUnderlyingCochainComplex R a
        (projectiveIdealQuotientCechComplex N R I)).d 0 1).hom,
      ∀ n : ℕ, y.val.val (n+1) =
        (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a n (z n)).val := by
  apply existsUnique_coefficientCompletedKernel_of_successorFamily R a
    (projectiveIdealQuotientCechComplex N R I)
    (fun n => projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a n (z n))
  intro m n hmn
  have ht := projectiveIdealPowerAdicGlobalSectionsKernelEquiv_transition N R I a hmn (z n)
  rw [h hmn] at ht
  change ((coefficientAdicCochainTransition R a (projectiveIdealQuotientCechComplex N R I)
      (Nat.add_le_add_right hmn 1)).f 0).hom _ = _ at ht
  rw [coefficientAdicCochainTransition_component] at ht
  exact ht

end VasiuICM
#print axioms VasiuICM.existsUnique_projectiveIdealPowerCompletedKernel_of_sectionsTower
