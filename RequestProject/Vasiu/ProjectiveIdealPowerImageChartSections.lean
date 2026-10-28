import RequestProject.Vasiu.ProjectiveIdealPowerKernelModel

/-! Literal chart-section transport through the produced image isomorphism
of the actual coefficient thickening. Exact original chart opens and
restriction maps are retained. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

def schemeIsoSectionsOfOpenEq {X Y : Scheme.{u}} (e : X ≅ Y)
    (U : Y.Opens) (V : X.Opens) (h : V = e.hom ⁻¹ᵁ U) : Γ(Y,U) ≃+* Γ(X,V) := by
  letI : IsIso (e.hom.appLE U V h.le) :=
    inferInstanceAs (IsIso (e.hom.app U ≫ X.presheaf.map (eqToHom h).op))
  exact (asIso (e.hom.appLE U V h.le)).commRingCatIsoToRingEquiv

@[simp] theorem schemeIsoSectionsOfOpenEq_apply {X Y : Scheme.{u}} (e : X ≅ Y)
    (U : Y.Opens) (V : X.Opens) (h : V = e.hom ⁻¹ᵁ U) (s : Γ(Y,U)) :
    schemeIsoSectionsOfOpenEq e U V h s = (e.hom.appLE U V h.le).hom s := rfl

theorem scheme_appLE_restriction_square {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U₁ U₂ : Y.Opens} {V₁ V₂ : X.Opens} (hU : U₂ ≤ U₁) (hV : V₂ ≤ V₁)
    (h₁ : V₁ ≤ f ⁻¹ᵁ U₁) (h₂ : V₂ ≤ f ⁻¹ᵁ U₂) (s : Γ(Y,U₁)) :
    (f.appLE U₂ V₂ h₂).hom ((Y.presheaf.map (homOfLE hU).op).hom s) =
      (X.presheaf.map (homOfLE hV).op).hom ((f.appLE U₁ V₁ h₁).hom s) := by
  have hh : Y.presheaf.map (homOfLE hU).op ≫ f.appLE U₂ V₂ h₂ =
      f.appLE U₁ V₁ h₁ ≫ X.presheaf.map (homOfLE hV).op := by
    rw [Scheme.Hom.map_appLE,Scheme.Hom.appLE_map]
  exact ConcreteCategory.congr_hom hh s

variable (N : ℕ) (R : Type u) [CommRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

theorem projectiveIdealPowerImageChart_open (n : ℕ)
    (U : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).Opens) :
    projectiveIdealPowerClosedMap N R I a n ⁻¹ᵁ U =
      (projectiveIdealPowerImageIso N R I a n).hom ⁻¹ᵁ
        ((projectiveIdealPowerKernel N R I a n).subschemeι ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage,projectiveIdealPowerImageIso_hom_subschemeι]

def projectiveIdealPowerImageChartSectionsEquiv (n : ℕ)
    (U : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).Opens) :
    Γ((projectiveIdealPowerKernel N R I a n).subscheme,
      (projectiveIdealPowerKernel N R I a n).subschemeι ⁻¹ᵁ U) ≃+*
    Γ(idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) n,
      projectiveIdealPowerClosedMap N R I a n ⁻¹ᵁ U) :=
  schemeIsoSectionsOfOpenEq (projectiveIdealPowerImageIso N R I a n) _ _
    (projectiveIdealPowerImageChart_open N R I a n U)

@[simp] theorem projectiveIdealPowerImageChartSectionsEquiv_apply (n : ℕ)
    (U : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).Opens)
    (s : Γ((projectiveIdealPowerKernel N R I a n).subscheme,
      (projectiveIdealPowerKernel N R I a n).subschemeι ⁻¹ᵁ U)) :
    projectiveIdealPowerImageChartSectionsEquiv N R I a n U s =
      ((projectiveIdealPowerImageIso N R I a n).hom.appLE _ _
        (projectiveIdealPowerImageChart_open N R I a n U).le).hom s := rfl

theorem projectiveIdealPowerImageChartSectionsEquiv_restrict (n : ℕ)
    {U V : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).Opens} (h : V ≤ U)
    (s : Γ((projectiveIdealPowerKernel N R I a n).subscheme,
      (projectiveIdealPowerKernel N R I a n).subschemeι ⁻¹ᵁ U)) :
    projectiveIdealPowerImageChartSectionsEquiv N R I a n V
      (((projectiveIdealPowerKernel N R I a n).subscheme.presheaf.map
        (homOfLE ((projectiveIdealPowerKernel N R I a n).subschemeι.preimage_mono h)).op).hom s) =
      ((idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) n).presheaf.map
        (homOfLE ((projectiveIdealPowerClosedMap N R I a n).preimage_mono h)).op).hom
          (projectiveIdealPowerImageChartSectionsEquiv N R I a n U s) :=
  scheme_appLE_restriction_square (projectiveIdealPowerImageIso N R I a n).hom
    _ _ _ _ s

end VasiuICM
#print axioms VasiuICM.projectiveIdealPowerImageChartSectionsEquiv
#print axioms VasiuICM.projectiveIdealPowerImageChartSectionsEquiv_restrict
