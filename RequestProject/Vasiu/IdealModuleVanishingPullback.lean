import RequestProject.Vasiu.IdealSheafModuleSections

/-! # Actual ideal-module sections vanish after the original factored pullback -/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}} (I : X.IdealSheafData)

/-- Inclusion of the actual kernel sheaf is injective on every open. -/
theorem toModulesι_app_injective (U : X.Opens) :
    Function.Injective (Scheme.Modules.Hom.app I.toModulesι U) := by
  let E : Γ(I.toModules, U) ≃ₗ[Γ(X, U)]
      LinearMap.ker (I.toSubschemeModules.val.app (op U)).hom :=
    (I.toModulesSectionsKernelIso U).toLinearEquiv
  have hE (s : Γ(I.toModules, U)) :
      (E s).val = Scheme.Modules.Hom.app I.toModulesι U s := by
    have h := ConcreteCategory.congr_hom (I.toModulesSectionsKernelIso_hom_subtype U) s
    simpa [E] using! h
  intro a b hab
  apply E.injective
  apply Subtype.ext
  rw [hE, hE]
  exact hab

/-- A morphism whose actual kernel contains I kills global ideal sections. -/
theorem appTop_toModulesι_eq_zero (f : Y ⟶ X) (hI : I ≤ f.ker)
    (s : Γ(I.toModules, ⊤)) :
    f.appTop (Scheme.Modules.Hom.app I.toModulesι ⊤ s) = 0 := by
  let j : Y ⟶ I.subscheme := f.toImage ≫ Scheme.IdealSheafData.inclusion hI
  have hj : j ≫ I.subschemeι = f := by
    simp only [j, Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι,
      Scheme.Hom.toImage_imageι]
  rw [← hj, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hz : I.subschemeι.appTop (Scheme.Modules.Hom.app I.toModulesι ⊤ s) = 0 :=
    I.subschemeι_app_toModulesι ⊤ s
  rw [hz, map_zero]

end AlgebraicGeometry.Scheme.IdealSheafData

#print axioms AlgebraicGeometry.Scheme.IdealSheafData.toModulesι_app_injective
#print axioms AlgebraicGeometry.Scheme.IdealSheafData.appTop_toModulesι_eq_zero
