import RequestProject.Vasiu.IdealPowerGeometricThickening
import RequestProject.Vasiu.PolynomialProjectiveSpaceStructure
import RequestProject.Vasiu.PolynomialProjectiveGlobalCechKernel
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The ACTUAL coefficient thickening, not a supplied sum-ideal model:
its closed composite into the original polynomial Proj defines the kernel
ideal, and native scheme-theoretic image produces its exact subscheme iso.
No formula equating this kernel with a sum of ideals is assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

instance idealPowerCoefficientStructure_isClosedImmersion (n : ℕ) :
    IsClosedImmersion (idealPowerCoefficientStructure a n) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

def projectiveIdealPowerClosedMap (n : ℕ) :
    idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) n ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin N) R) :=
  pullback.fst (I.subschemeι ≫ polynomialProjectiveStructure N R)
    (idealPowerCoefficientStructure a n) ≫ I.subschemeι

instance projectiveIdealPowerClosedMap_isClosedImmersion (n : ℕ) :
    IsClosedImmersion (projectiveIdealPowerClosedMap N R I a n) := by
  dsimp only [projectiveIdealPowerClosedMap]
  infer_instance

def projectiveIdealPowerKernel (n : ℕ) :
    (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData :=
  (projectiveIdealPowerClosedMap N R I a n).ker

def projectiveIdealPowerImageIso (n : ℕ) :
    idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) n ≅
      (projectiveIdealPowerKernel N R I a n).subscheme :=
  asIso (projectiveIdealPowerClosedMap N R I a n).toImage

@[reassoc] theorem projectiveIdealPowerImageIso_hom_subschemeι (n : ℕ) :
    (projectiveIdealPowerImageIso N R I a n).hom ≫
        (projectiveIdealPowerKernel N R I a n).subschemeι =
      projectiveIdealPowerClosedMap N R I a n :=
  (projectiveIdealPowerClosedMap N R I a n).toImage_imageι

theorem projectiveIdeal_le_powerKernel (n : ℕ) :
    I ≤ projectiveIdealPowerKernel N R I a n := by
  change I ≤ (pullback.fst (I.subschemeι ≫ polynomialProjectiveStructure N R)
    (idealPowerCoefficientStructure a n) ≫ I.subschemeι).ker
  calc
    I = I.subschemeι.ker := I.ker_subschemeι.symm
    _ ≤ _ := Scheme.Hom.le_ker_comp _ _

@[reassoc] theorem projectiveIdealPowerInclusion_closedMap {m n : ℕ} (h : m ≤ n) :
    idealPowerFamilyInclusion a (I.subschemeι ≫ polynomialProjectiveStructure N R) h ≫
        projectiveIdealPowerClosedMap N R I a n = projectiveIdealPowerClosedMap N R I a m := by
  dsimp only [projectiveIdealPowerClosedMap]
  rw [← Category.assoc,idealPowerFamilyInclusion_fst]

theorem projectiveIdealPowerKernel_antitone {m n : ℕ} (h : m ≤ n) :
    projectiveIdealPowerKernel N R I a n ≤ projectiveIdealPowerKernel N R I a m := by
  have hh := (idealPowerFamilyInclusion a (I.subschemeι ≫ polynomialProjectiveStructure N R) h).le_ker_comp (projectiveIdealPowerClosedMap N R I a n)
  rw [projectiveIdealPowerInclusion_closedMap] at hh
  exact hh

@[reassoc] theorem projectiveIdealPowerImageIso_original_readback (n : ℕ) :
    (projectiveIdealPowerImageIso N R I a n).hom ≫
        Scheme.IdealSheafData.inclusion (projectiveIdeal_le_powerKernel N R I a n) =
      pullback.fst (I.subschemeι ≫ polynomialProjectiveStructure N R)
        (idealPowerCoefficientStructure a n) := by
  rw [← cancel_mono I.subschemeι,Category.assoc,
    Scheme.IdealSheafData.inclusion_subschemeι,projectiveIdealPowerImageIso_hom_subschemeι]
  rfl

@[reassoc] theorem projectiveIdealPowerImageIso_transition_readback {m n : ℕ} (h : m ≤ n) :
    (projectiveIdealPowerImageIso N R I a m).hom ≫
        Scheme.IdealSheafData.inclusion (projectiveIdealPowerKernel_antitone N R I a h) =
      idealPowerFamilyInclusion a (I.subschemeι ≫ polynomialProjectiveStructure N R) h ≫
        (projectiveIdealPowerImageIso N R I a n).hom := by
  rw [← cancel_mono (projectiveIdealPowerKernel N R I a n).subschemeι]
  rw [Category.assoc,Scheme.IdealSheafData.inclusion_subschemeι,
    projectiveIdealPowerImageIso_hom_subschemeι,Category.assoc,
    projectiveIdealPowerImageIso_hom_subschemeι,projectiveIdealPowerInclusion_closedMap]

end VasiuICM
#print axioms VasiuICM.projectiveIdealPowerImageIso
#print axioms VasiuICM.projectiveIdealPowerKernel_antitone
#print axioms VasiuICM.projectiveIdealPowerImageIso_transition_readback
