import RequestProject.Vasiu.ProjectiveIdealCompletedBaseSectionsRingEquiv
import RequestProject.Vasiu.ProjectiveIdealFormalSectionsTensorReadback
import RequestProject.Vasiu.CoefficientCompletedFamilyPowerScalarReadback
import RequestProject.Vasiu.TensorRingRestrictionReceiver

/-! The actual completed-base section-ring equivalence intertwines ALL
literal finite-thickening restrictions with the actual formal-section tower.
The proof checks full pure tensors, not only original sections. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] projectiveIdealOriginalSectionsAlgebra
variable (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

theorem projectiveIdealCompletedBaseSections_formalRestriction (hN : 0 < N) :
    let p := I.subschemeι ≫ polynomialProjectiveStructure N R
    ∃ E : Γ(coefficientCompletedFamily a p,⊤) ≃+*
        AdicCompletion (a.map (algebraMap R Γ(I.subscheme,⊤))) Γ(I.subscheme,⊤),
      ∀ n s, (projectiveIdealCompletedRingSectionsHom N R I a (E s)).val n =
        (coefficientCompletedFamilyPowerRestriction a p n).appTop.hom s := by
  dsimp only
  let p := I.subschemeι ≫ polynomialProjectiveStructure N R
  letI : Module.Finite R Γ(I.subscheme,⊤) := projectiveIdealGlobalSections_finite N R I hN
  obtain ⟨E,hE,horiginal⟩ := projectiveIdealCompletedBaseSections_ringEquiv N R I a hN
  refine ⟨E,?_⟩
  intro n
  apply tensorRingRestriction_receiver E
    (coefficientTensorNativeCompletionRingEquiv R Γ(I.subscheme,⊤) a)
    ((projectiveIdealPowerCompatibleSectionsRingEvaluation N R I a n).comp
      (projectiveIdealCompletedRingSectionsHom N R I a))
    (coefficientCompletedFamilyPowerRestriction a p n).appTop.hom
    (fun r b => (pullback.snd p (coefficientCompletedBaseStructure a)).appTop
      ((Scheme.ΓSpecIso (.of (AdicCompletion a R))).inv r) *
      (pullback.fst p (coefficientCompletedBaseStructure a)).appTop b)
    hE
  intro r b
  exact (projectiveIdealCompletedRingSectionsHom_tmul N R I a n r b).trans
    (coefficientCompletedFamilyPowerRestriction_scalar_product a p n r b).symm

end VasiuICM
#print axioms VasiuICM.projectiveIdealCompletedBaseSections_formalRestriction
