import RequestProject.Reuse.NativeAffinizationUniqueness
import RequestProject.Reuse.NativeGlobalSpecModel
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
/-- The canonical extension of an existing morphism to native global Spec models. -/
def nativeGlobalSpecMorphism {D₁ D₂ : Scheme.{u}} (f : D₁ ⟶ D₂) :
    Spec Γ(D₁,⊤) ⟶ Spec Γ(D₂,⊤) := Spec.map f.appTop

theorem nativeGlobalSpecMorphism_restriction {D₁ D₂ : Scheme.{u}} (f : D₁ ⟶ D₂) :
    D₁.toSpecΓ ≫ nativeGlobalSpecMorphism f = f ≫ D₂.toSpecΓ :=
  (Scheme.toSpecΓ_naturality f).symm

theorem nativeGlobalSpecMorphism_ring_readback {D₁ D₂ : Scheme.{u}} (f : D₁ ⟶ D₂) :
    Spec.preimage (nativeGlobalSpecMorphism f) = f.appTop := Spec.preimage_map _

theorem nativeGlobalSpecMorphism_over (A : CommRingCat.{u})
    {D₁ D₂ : Scheme.{u}} (p₁ : D₁ ⟶ Spec A) (p₂ : D₂ ⟶ Spec A)
    (f : D₁ ⟶ D₂) (hf : f ≫ p₂ = p₁) :
    nativeGlobalSpecMorphism f ≫ nativeGlobalSpecMap A p₂ = nativeGlobalSpecMap A p₁ := by
  apply nativeAffinization_hom_ext
  calc
    D₁.toSpecΓ ≫ (nativeGlobalSpecMorphism f ≫ nativeGlobalSpecMap A p₂) =
        (f ≫ D₂.toSpecΓ) ≫ nativeGlobalSpecMap A p₂ := by
          rw [← Category.assoc, nativeGlobalSpecMorphism_restriction]
    _ = f ≫ p₂ := by rw [Category.assoc, nativeGlobalToSpec_over]
    _ = p₁ := hf
    _ = D₁.toSpecΓ ≫ nativeGlobalSpecMap A p₁ := (nativeGlobalToSpec_over A p₁).symm

theorem nativeGlobalSpecMorphism_unique {D₁ D₂ : Scheme.{u}} (f : D₁ ⟶ D₂)
    (F : Spec Γ(D₁,⊤) ⟶ Spec Γ(D₂,⊤))
    (hF : D₁.toSpecΓ ≫ F = f ≫ D₂.toSpecΓ) : F = nativeGlobalSpecMorphism f :=
  nativeAffinization_hom_ext (hF.trans (nativeGlobalSpecMorphism_restriction f).symm)
end VasiuICM
#print axioms VasiuICM.nativeGlobalSpecMorphism
#print axioms VasiuICM.nativeGlobalSpecMorphism_restriction
#print axioms VasiuICM.nativeGlobalSpecMorphism_ring_readback
#print axioms VasiuICM.nativeGlobalSpecMorphism_over
#print axioms VasiuICM.nativeGlobalSpecMorphism_unique
