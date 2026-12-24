import RequestProject.Vasiu.ProjectiveIdealPowerImageChartSections
import RequestProject.Vasiu.ProjectiveIdealPowerGlobalSectionsKernel
import RequestProject.Vasiu.ProjectiveThickeningChartsOriginalScalar

/-! The produced image chart comparison retains ORIGINAL structural R-scalars,
not scalars transported by a chosen chart equivalence. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

def projectiveIdealPowerImageChartSectionsAlgEquiv (n : ℕ)
    (U : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).Opens) :
    letI := ((projectiveIdealPowerKernel N R I a n).subschemeι ≫
      polynomialProjectiveStructure N R).sectionsAlgebra
        ((projectiveIdealPowerKernel N R I a n).subschemeι ⁻¹ᵁ U)
    letI := (projectiveIdealPowerOriginalStructure N R I a n).sectionsAlgebra
      (projectiveIdealPowerClosedMap N R I a n ⁻¹ᵁ U)
    Γ((projectiveIdealPowerKernel N R I a n).subscheme,
      (projectiveIdealPowerKernel N R I a n).subschemeι ⁻¹ᵁ U) ≃ₐ[R]
    Γ(idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) n,
      projectiveIdealPowerClosedMap N R I a n ⁻¹ᵁ U) := by
  let pK := (projectiveIdealPowerKernel N R I a n).subschemeι ≫ polynomialProjectiveStructure N R
  let pX := projectiveIdealPowerOriginalStructure N R I a n
  let V := (projectiveIdealPowerKernel N R I a n).subschemeι ⁻¹ᵁ U
  let W := projectiveIdealPowerClosedMap N R I a n ⁻¹ᵁ U
  let e := projectiveIdealPowerImageIso N R I a n
  letI := pK.sectionsAlgebra V
  letI := pX.sectionsAlgebra W
  have hb : e.hom ≫ pK = pX := by
    change (projectiveIdealPowerImageIso N R I a n).hom ≫
      ((projectiveIdealPowerKernel N R I a n).subschemeι ≫ polynomialProjectiveStructure N R) = _
    rw [← Category.assoc,projectiveIdealPowerImageIso_hom_subschemeι]
    rfl
  refine (AlgEquiv.ofCommutes (projectiveIdealPowerImageChartSectionsEquiv N R I a n U) (?_))
  intro r
  change (e.hom.appLE V W (projectiveIdealPowerImageChart_open N R I a n U).le).hom
      (algebraMap R Γ((projectiveIdealPowerKernel N R I a n).subscheme,V) r) = _
  have hs := structuralAppLE_constants pK e.hom V W
    (projectiveIdealPowerImageChart_open N R I a n U).le r
  -- Mathlib v4.31: `simp` no longer rewrites the instance argument, so use `rw`.
  rw [hb] at hs
  exact hs

end VasiuICM
#print axioms VasiuICM.projectiveIdealPowerImageChartSectionsAlgEquiv
