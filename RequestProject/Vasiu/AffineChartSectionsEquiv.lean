import RequestProject.Vasiu.AffineModuleHomOfSections
import Mathlib.AlgebraicGeometry.AffineScheme

/-! Exact original affine-chart global-section normalization for ANY module.
The canonical fromSpec image equality and appIso give the original Γ(U) action;
no replacement differential sheaf or transported scalar premise is used. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
namespace VasiuICM

private theorem affineChart_scalar_normalization {Y : Scheme.{u}}
    (U : Y.Opens) (hU : IsAffineOpen U)
    (hi : hU.fromSpec ''ᵁ ⊤ = U) :
    (Scheme.ΓSpecIso Γ(Y,U)).inv ≫ (hU.fromSpec.appIso ⊤).inv ≫
      Y.presheaf.map (eqToHom hi.symm).op = 𝟙 Γ(Y,U) := by
  let f := hU.fromSpec
  have hmaps : (Spec Γ(Y,U)).presheaf.map
      (homOfLE (show f ⁻¹ᵁ (f ''ᵁ ⊤) ≤ ⊤ from le_top)).op ≫
      (Spec Γ(Y,U)).presheaf.map (eqToHom (f.preimage_image_eq ⊤).symm).op =
        𝟙 Γ(Spec Γ(Y,U),⊤) := by
    rw [← CategoryTheory.Functor.map_comp]
    have he : (homOfLE (show f ⁻¹ᵁ (f ''ᵁ ⊤) ≤ ⊤ from le_top)).op ≫
        (eqToHom (f.preimage_image_eq ⊤).symm).op = 𝟙 (op ⊤) :=
      Subsingleton.elim _ _
    rw [he, CategoryTheory.Functor.map_id]
  have hc : Y.presheaf.map (eqToHom hi.symm).op ≫
      (Scheme.ΓSpecIso Γ(Y,U)).inv = (f.appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom, hU.fromSpec_app_of_le _ hi.ge]
    simp only [Category.assoc]
    rw [hmaps, Category.comp_id] <;> congr 2
  apply (cancel_mono (Scheme.ΓSpecIso Γ(Y,U)).inv).mp
  calc
    ((Scheme.ΓSpecIso Γ(Y,U)).inv ≫ (f.appIso ⊤).inv ≫
        Y.presheaf.map (eqToHom hi.symm).op) ≫ (Scheme.ΓSpecIso Γ(Y,U)).inv =
      (Scheme.ΓSpecIso Γ(Y,U)).inv ≫ (f.appIso ⊤).inv ≫
        (Y.presheaf.map (eqToHom hi.symm).op ≫ (Scheme.ΓSpecIso Γ(Y,U)).inv) := by
      simp only [Category.assoc]
    _ = (Scheme.ΓSpecIso Γ(Y,U)).inv := by
      rw [hc, Iso.inv_hom_id, Category.comp_id]
    _ = 𝟙 Γ(Y,U) ≫ (Scheme.ΓSpecIso Γ(Y,U)).inv := (Category.id_comp _).symm

/-- Global sections of the literal affine-chart restriction, with the native
Spec scalar action, are the original Γ(U)-module of sections. -/
def affineChartSectionsEquiv {Y : Scheme.{u}} (M : Y.Modules)
    (U : Y.Opens) (hU : IsAffineOpen U) :
    moduleSpecΓFunctor.obj (M.restrict hU.fromSpec) ≃ₗ[Γ(Y,U)] Γ(M,U) := by
  let hi : hU.fromSpec ''ᵁ ⊤ = U := by
    rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]
  let L : moduleSpecΓFunctor.obj (M.restrict hU.fromSpec) →ₗ[Γ(Y,U)] Γ(M,U) :=
    { toFun := M.presheaf.map (eqToHom hi.symm).op
      map_add' := fun x y => map_add _ x y
      map_smul' := by
        intro r x
        change Γ(M,hU.fromSpec ''ᵁ ⊤) at x
        change M.presheaf.map (eqToHom hi.symm).op
          ((hU.fromSpec.appIso ⊤).inv ((Scheme.ΓSpecIso Γ(Y,U)).inv r) • x) =
            r • M.presheaf.map (eqToHom hi.symm).op x
        rw [M.map_smul]
        have hc := ConcreteCategory.congr_hom (affineChart_scalar_normalization U hU hi) r
        change Y.presheaf.map (eqToHom hi.symm).op
          ((hU.fromSpec.appIso ⊤).inv ((Scheme.ΓSpecIso Γ(Y,U)).inv r)) = r at hc
        rw [hc] }
  exact LinearEquiv.ofBijective L
    (ConcreteCategory.bijective_of_isIso (M.presheaf.map (eqToHom hi.symm).op))

theorem affineChartSectionsEquiv_apply {Y : Scheme.{u}} (M : Y.Modules)
    (U : Y.Opens) (hU : IsAffineOpen U)
    (x : moduleSpecΓFunctor.obj (M.restrict hU.fromSpec)) :
    affineChartSectionsEquiv M U hU x =
      M.presheaf.map (eqToHom (show U = hU.fromSpec ''ᵁ ⊤ by
        rw [Scheme.Hom.image_top_eq_opensRange,hU.opensRange_fromSpec])).op x := rfl

end VasiuICM
#print axioms VasiuICM.affineChartSectionsEquiv
#print axioms VasiuICM.affineChartSectionsEquiv_apply
