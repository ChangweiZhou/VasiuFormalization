import RequestProject.Vasiu.ProjectiveIdealPowerOriginalSectionKernelReadback
import RequestProject.Vasiu.ProjectiveIdealPowerCompatibleSectionsRing
import RequestProject.Vasiu.CoefficientCompletionExtendedIdeal

/-! Canonical map from the NATIVE extended-ideal ring completion of original
Γ into the actual pointwise section tower. Representative readback is proved
before any ring-hom packaging; no bijectivity/effectivity claim. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

private theorem coefficientExtendedIdealQuotientEquiv_symm_mk
    (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    (a : Ideal R) (n : ℕ) (b : B) :
    (coefficientExtendedIdealQuotientEquiv R B a n).symm (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk b := by
  apply (coefficientExtendedIdealQuotientEquiv R B a n).injective
  rw [LinearEquiv.apply_symm_apply,coefficientExtendedIdealQuotientEquiv_mk]

private theorem coefficientExtendedIdeal_reduce_representative
    (R B M : Type u) [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup M] [Module R M] (a : Ideal R) (n : ℕ)
    (f : B →ₗ[R] M)
    (x : B ⧸ ((a.map (algebraMap R B))^n • (⊤ : Submodule B B)))
    (b : B) (hb : x = Submodule.Quotient.mk b) :
    f.reduceModIdeal (a^n) ((coefficientExtendedIdealQuotientEquiv R B a n).symm x) =
      Submodule.Quotient.mk (f b) := by
  rw [hb,coefficientExtendedIdealQuotientEquiv_symm_mk]
  rfl

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] globalQuotientCommRing globalQuotientAlgebra
  globalQuotientModule globalQuotientTermModule projectiveIdealPowerSectionsAlgebra
  projectiveIdealOriginalSectionsAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

def projectiveIdealCompletedRingSectionsMap
    (x : AdicCompletion (a.map (algebraMap R Γ(I.subscheme,⊤))) Γ(I.subscheme,⊤)) :
    projectiveIdealPowerCompatibleSectionsSubring N R I a :=
  let z := projectiveIdealCompletedSectionsToTower N R I a
    ((coefficientCompletionExtendedIdealEquiv R Γ(I.subscheme,⊤) a).symm x)
  ⟨z.val,z.property⟩

theorem projectiveIdealCompletedRingSectionsMap_representative
    (x : AdicCompletion (a.map (algebraMap R Γ(I.subscheme,⊤))) Γ(I.subscheme,⊤))
    (n : ℕ) (b : Γ(I.subscheme,⊤)) (hb : x.val (n+1) = Submodule.Quotient.mk b) :
    (projectiveIdealCompletedRingSectionsMap N R I a x).val n =
      (pullback.fst (I.subschemeι ≫ polynomialProjectiveStructure N R)
        (idealPowerCoefficientStructure a n)).appTop.hom b := by
  apply (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a n).injective
  apply Subtype.ext
  change (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a n
    ((projectiveIdealCompletedSectionsToTower N R I a
      ((coefficientCompletionExtendedIdealEquiv R Γ(I.subscheme,⊤) a).symm x)).val n)).val = _
  rw [projectiveIdealCompletedSectionsToTower_coordinate,
    projectiveIdealPowerAdicGlobalSectionsKernelEquiv_original_mk]
  change (projectiveIdealOriginalSectionsCocycleLinear N R I).reduceModIdeal (a^(n+1))
    ((coefficientExtendedIdealQuotientEquiv R Γ(I.subscheme,⊤) a (n+1)).symm
      (x.val (n+1))) = _
  exact coefficientExtendedIdeal_reduce_representative R Γ(I.subscheme,⊤)
    ((projectiveIdealQuotientCechComplex N R I).X 0) a (n+1)
    (projectiveIdealOriginalSectionsCocycleLinear N R I) (x.val (n+1)) b hb

end VasiuICM
#print axioms VasiuICM.projectiveIdealCompletedRingSectionsMap_representative
