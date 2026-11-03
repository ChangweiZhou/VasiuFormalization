import RequestProject.Reuse.NativeGlobalSpecMorphism
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
universe u

theorem nativeGlobalSpecMorphism_id (D : Scheme.{u}) :
    nativeGlobalSpecMorphism (𝟙 D) = 𝟙 (Spec Γ(D,⊤)) := by
  apply nativeAffinization_hom_ext
  rw [nativeGlobalSpecMorphism_restriction, Category.id_comp, Category.comp_id]

theorem nativeGlobalSpecMorphism_comp {D₁ D₂ D₃ : Scheme.{u}}
    (f : D₁ ⟶ D₂) (g : D₂ ⟶ D₃) :
    nativeGlobalSpecMorphism (f ≫ g) =
      nativeGlobalSpecMorphism f ≫ nativeGlobalSpecMorphism g := by
  apply nativeAffinization_hom_ext
  calc
    D₁.toSpecΓ ≫ nativeGlobalSpecMorphism (f ≫ g) = (f ≫ g) ≫ D₃.toSpecΓ :=
      nativeGlobalSpecMorphism_restriction (f ≫ g)
    _ = f ≫ g ≫ D₃.toSpecΓ := Category.assoc _ _ _
    _ = f ≫ D₂.toSpecΓ ≫ nativeGlobalSpecMorphism g := by
      rw [nativeGlobalSpecMorphism_restriction]
    _ = (f ≫ D₂.toSpecΓ) ≫ nativeGlobalSpecMorphism g := (Category.assoc _ _ _).symm
    _ = (D₁.toSpecΓ ≫ nativeGlobalSpecMorphism f) ≫ nativeGlobalSpecMorphism g := by
      rw [nativeGlobalSpecMorphism_restriction]
    _ = D₁.toSpecΓ ≫ nativeGlobalSpecMorphism f ≫ nativeGlobalSpecMorphism g := Category.assoc _ _ _

end VasiuICM
#print axioms VasiuICM.nativeGlobalSpecMorphism_id
#print axioms VasiuICM.nativeGlobalSpecMorphism_comp
