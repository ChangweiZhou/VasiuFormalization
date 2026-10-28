import RequestProject.Vasiu.ProjectiveIdealPowerImageChartSections
import RequestProject.Vasiu.ProjectiveIdealLaurentInclusionQuotient

/-! Exact section square identifying the original coefficient projection
with the produced image chart followed by the original ideal inclusion. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

theorem scheme_appLE_eq_of_hom_eq {X Y : Scheme.{u}} (f g : X ⟶ Y)
    (he : f = g) (U : Y.Opens) (V : X.Opens)
    (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

theorem projectiveIdealPowerInclusion_chart_le (n : ℕ)
    (U : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).Opens) :
    (projectiveIdealPowerKernel N R I a n).subschemeι ⁻¹ᵁ U ≤
      Scheme.IdealSheafData.inclusion (projectiveIdeal_le_powerKernel N R I a n) ⁻¹ᵁ
        (I.subschemeι ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage,Scheme.IdealSheafData.inclusion_subschemeι]

theorem projectiveIdealPowerImageChartSectionsEquiv_original_restriction (n : ℕ)
    (U : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).Opens)
    (s : Γ(I.subscheme,I.subschemeι ⁻¹ᵁ U)) :
    projectiveIdealPowerImageChartSectionsEquiv N R I a n U
      ((Scheme.IdealSheafData.inclusion (projectiveIdeal_le_powerKernel N R I a n)).appLE
        (I.subschemeι ⁻¹ᵁ U) ((projectiveIdealPowerKernel N R I a n).subschemeι ⁻¹ᵁ U)
        (projectiveIdealPowerInclusion_chart_le N R I a n U) s) =
      (pullback.fst (I.subschemeι ≫ polynomialProjectiveStructure N R)
        (idealPowerCoefficientStructure a n)).appLE
          (I.subschemeι ⁻¹ᵁ U) (projectiveIdealPowerClosedMap N R I a n ⁻¹ᵁ U) le_rfl s := by
  let e := projectiveIdealPowerImageIso N R I a n
  let j := Scheme.IdealSheafData.inclusion (projectiveIdeal_le_powerKernel N R I a n)
  let f := pullback.fst (I.subschemeι ≫ polynomialProjectiveStructure N R)
    (idealPowerCoefficientStructure a n)
  have hh : j.appLE (I.subschemeι ⁻¹ᵁ U)
        ((projectiveIdealPowerKernel N R I a n).subschemeι ⁻¹ᵁ U)
        (projectiveIdealPowerInclusion_chart_le N R I a n U) ≫
      e.hom.appLE ((projectiveIdealPowerKernel N R I a n).subschemeι ⁻¹ᵁ U)
        (projectiveIdealPowerClosedMap N R I a n ⁻¹ᵁ U)
        (projectiveIdealPowerImageChart_open N R I a n U).le =
      f.appLE (I.subschemeι ⁻¹ᵁ U) (projectiveIdealPowerClosedMap N R I a n ⁻¹ᵁ U) le_rfl := by
    rw [Scheme.Hom.appLE_comp_appLE]
    exact scheme_appLE_eq_of_hom_eq _ _
      (projectiveIdealPowerImageIso_original_readback N R I a n) _ _ _ _
  exact ConcreteCategory.congr_hom hh s

end VasiuICM
#print axioms VasiuICM.projectiveIdealPowerImageChartSectionsEquiv_original_restriction
