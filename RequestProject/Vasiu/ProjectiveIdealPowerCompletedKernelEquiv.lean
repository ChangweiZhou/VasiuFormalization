import RequestProject.Vasiu.ProjectiveIdealPowerCompletedKernelInverse

/-! Actual compatible ORIGINAL global-section towers are in bijection with
the zero-kernel of the native completed original projective quotient complex.
This is not completion of Γ, nor an effectivity/algebraization theorem. -/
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

def ProjectiveIdealPowerCompatibleSections :=
  { z : ∀ n : ℕ, Γ(idealPowerFamily a
      (I.subschemeι ≫ polynomialProjectiveStructure N R) n,⊤) //
    ∀ {m n : ℕ} (h : m ≤ n),
      (idealPowerFamilyInclusion a (I.subschemeι ≫ polynomialProjectiveStructure N R) h).appTop.hom
        (z n) = z m }

def projectiveIdealPowerSectionsTowerToCompletedKernel
    (z : ProjectiveIdealPowerCompatibleSections N R I a) :
    LinearMap.ker ((coefficientCompletedUnderlyingCochainComplex R a
      (projectiveIdealQuotientCechComplex N R I)).d 0 1).hom :=
  (existsUnique_projectiveIdealPowerCompletedKernel_of_sectionsTower N R I a z.val z.property).exists.choose

theorem projectiveIdealPowerSectionsTowerToCompletedKernel_readback
    (z : ProjectiveIdealPowerCompatibleSections N R I a) (n : ℕ) :
    (projectiveIdealPowerSectionsTowerToCompletedKernel N R I a z).val.val (n+1) =
      (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a n (z.val n)).val :=
  (existsUnique_projectiveIdealPowerCompletedKernel_of_sectionsTower N R I a z.val z.property).exists.choose_spec n

def projectiveIdealPowerCompletedKernelToSectionsTower
    (y : LinearMap.ker ((coefficientCompletedUnderlyingCochainComplex R a
      (projectiveIdealQuotientCechComplex N R I)).d 0 1).hom) :
    ProjectiveIdealPowerCompatibleSections N R I a :=
  ⟨projectiveIdealPowerCompletedKernelSections N R I a y,
    fun h => projectiveIdealPowerCompletedKernelSections_compatible N R I a y h⟩

def projectiveIdealPowerCompatibleSectionsCompletedKernelEquiv :
    ProjectiveIdealPowerCompatibleSections N R I a ≃
      LinearMap.ker ((coefficientCompletedUnderlyingCochainComplex R a
        (projectiveIdealQuotientCechComplex N R I)).d 0 1).hom where
  toFun := projectiveIdealPowerSectionsTowerToCompletedKernel N R I a
  invFun := projectiveIdealPowerCompletedKernelToSectionsTower N R I a
  left_inv z := by
    apply Subtype.ext
    funext n
    apply (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a n).injective
    apply Subtype.ext
    change (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a n
      (projectiveIdealPowerCompletedKernelSections N R I a
        (projectiveIdealPowerSectionsTowerToCompletedKernel N R I a z) n)).val = _
    rw [projectiveIdealPowerCompletedKernelSections_readback]
    exact projectiveIdealPowerSectionsTowerToCompletedKernel_readback N R I a z n
  right_inv y := by
    apply Subtype.ext
    apply coefficientCompletion_ext_successor R a
      ((projectiveIdealQuotientCechComplex N R I).X 0)
    intro n
    rw [projectiveIdealPowerSectionsTowerToCompletedKernel_readback]
    change (projectiveIdealPowerAdicGlobalSectionsKernelEquiv N R I a n
      (projectiveIdealPowerCompletedKernelSections N R I a y n)).val = _
    rw [projectiveIdealPowerCompletedKernelSections_readback]
    rfl

end VasiuICM
#print axioms VasiuICM.projectiveIdealPowerCompatibleSectionsCompletedKernelEquiv
