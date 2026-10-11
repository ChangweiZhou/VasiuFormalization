import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.RingTheory.Finiteness.Basic

/-! # Finite generation on an actual restricted affine chart

The module is the global-section object of the original restricted sheaf.
Its coefficient action is the one installed by `moduleSpecΓFunctor`.
The comparison is the identity on sections and is semilinear for the actual
structure-sheaf isomorphism of the open immersion followed by `ΓSpecIso`.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {B : CommRingCat.{u}} {Y : Scheme.{u}}

/-- The `B`-action on affine global sections is the original sheaf action
through the inverse of the canonical global-section isomorphism. -/
theorem moduleSpecΓ_smul_eq (N : (Spec B).Modules) (b : B)
    (x : (moduleSpecΓFunctor (R := B)).obj N) :
    b • x = HSMul.hSMul (α := Γ(Spec B, ⊤)) (β := Γ(N, ⊤))
      ((Scheme.ΓSpecIso B).inv b) x := by
  change HSMul.hSMul (α := Γ(Spec B, ⊤)) (β := Γ(N, ⊤))
    ((Spec B).presheaf.map (𝟙 (Opposite.op (⊤ : (Spec B).Opens)))
      ((Scheme.ΓSpecIso B).inv b)) x = _
  rw [(Spec B).presheaf.map_id]
  rfl

variable (j : Spec B ⟶ Y) [IsOpenImmersion j] (M : Y.Modules)

/-- The actual coefficient isomorphism from the image open to the affine ring. -/
def affineRestrictionScalarIso : Γ(Y, j ''ᵁ ⊤) ≅ B :=
  (j.appIso ⊤) ≪≫ Scheme.ΓSpecIso B

/-- Literal identity on the underlying original sections, retaining both
original scalar actions and recording their actual semilinear comparison. -/
def affineRestrictionSectionsSemilinear :
    Γ(M, j ''ᵁ ⊤) →ₛₗ[(affineRestrictionScalarIso j).hom.hom]
      (moduleSpecΓFunctor (R := B)).obj (M.restrict j) where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' r x := by
    rw [moduleSpecΓ_smul_eq (M.restrict j)]
    change HSMul.hSMul (α := Γ(Y, j ''ᵁ ⊤)) (β := Γ(M, j ''ᵁ ⊤)) r x =
      HSMul.hSMul (α := Γ(Y, j ''ᵁ ⊤)) (β := Γ(M, j ''ᵁ ⊤))
        ((j.appIso ⊤).inv ((Scheme.ΓSpecIso B).inv
          ((Scheme.ΓSpecIso B).hom ((j.appIso ⊤).hom r)))) x
    simp only [Iso.hom_inv_id_apply]

@[simp]
theorem affineRestrictionSectionsSemilinear_apply (x : Γ(M, j ''ᵁ ⊤)) :
    affineRestrictionSectionsSemilinear j M x = x := rfl

/-- Finite generation passes to the actual affine global-section functor,
without replacing the sheaf or altering its scalar action. -/
theorem moduleSpecΓ_restrict_finite
    [Module.Finite Γ(Y, j ''ᵁ ⊤) Γ(M, j ''ᵁ ⊤)] :
    Module.Finite B ((moduleSpecΓFunctor (R := B)).obj (M.restrict j)) := by
  letI : RingHomSurjective (affineRestrictionScalarIso j).hom.hom :=
    ⟨(ConcreteCategory.bijective_of_isIso (affineRestrictionScalarIso j).hom).surjective⟩
  exact Module.Finite.of_surjective (affineRestrictionSectionsSemilinear j M)
    (fun x => ⟨x, rfl⟩)

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.moduleSpecΓ_smul_eq
#print axioms AlgebraicGeometry.Scheme.Modules.affineRestrictionSectionsSemilinear
#print axioms AlgebraicGeometry.Scheme.Modules.moduleSpecΓ_restrict_finite
