import RequestProject.Vasiu.StructureSheafLiteralFlatH0RingEquiv
import RequestProject.Vasiu.TensorRingComparisonReceiver
import RequestProject.Vasiu.CoefficientTensorNativeCompletionRingEquiv
import RequestProject.Vasiu.ProjectiveIdealFormalSectionsRingEquiv
import RequestProject.Vasiu.ProjectiveIdealGlobalSectionsFinite
import RequestProject.Vasiu.FiniteCoordinatePolynomialProjectiveSpaceProper

/-! The actual completed-base projective family has the native completed
original section ring. Only the original coefficient ring is assumed
noetherian. No locality, noetherianity, or completeness instance for the
completed coefficient ring is assumed. -/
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

theorem projectiveIdealCompletedBaseSections_ringEquiv (hN : 0 < N) :
    let p := I.subschemeι ≫ polynomialProjectiveStructure N R
    let g := Spec.map (CommRingCat.ofHom (algebraMap R (AdicCompletion a R)))
    ∃ E : Γ(pullback p g,⊤) ≃+*
        AdicCompletion (a.map (algebraMap R Γ(I.subscheme,⊤))) Γ(I.subscheme,⊤),
      (∀ r b, E ((pullback.snd p g).appTop ((Scheme.ΓSpecIso (.of (AdicCompletion a R))).inv r) *
          (pullback.fst p g).appTop b) =
        coefficientTensorNativeCompletionMap R Γ(I.subscheme,⊤) a (r ⊗ₜ[R] b)) ∧
      ∀ b, E ((pullback.fst p g).appTop b) =
        AdicCompletion.of (a.map (algebraMap R Γ(I.subscheme,⊤))) Γ(I.subscheme,⊤) b := by
  dsimp only
  let p := I.subschemeι ≫ polynomialProjectiveStructure N R
  let g := Spec.map (CommRingCat.ofHom (algebraMap R (AdicCompletion a R)))
  letI : IsProper p := by
    change IsProper (I.subschemeι ≫
      FiniteCoordinate.polynomialProjectiveSpaceToSpec (Fin N) R)
    infer_instance
  letI : Module.Flat R (AdicCompletion a R) := AdicCompletion.flat_of_isNoetherian a
  letI : Module.Finite R Γ(I.subscheme,⊤) := projectiveIdealGlobalSections_finite N R I hN
  obtain ⟨A,hA⟩ := structureSheaf_literal_flat_H0_ringEquiv
    (D := AdicCompletion a R) p
  exact tensorRingComparison_receiver A
    (coefficientTensorNativeCompletionRingEquiv R Γ(I.subscheme,⊤) a)
    ((pullback.snd p g).appTop.hom.comp
      (Scheme.ΓSpecIso (.of (AdicCompletion a R))).inv.hom)
    (pullback.fst p g).appTop.hom
    (AdicCompletion.of (a.map (algebraMap R Γ(I.subscheme,⊤))) Γ(I.subscheme,⊤))
    hA (coefficientTensorNativeCompletionRingEquiv_one_tmul R Γ(I.subscheme,⊤) a)

end VasiuICM
#print axioms VasiuICM.projectiveIdealCompletedBaseSections_ringEquiv
