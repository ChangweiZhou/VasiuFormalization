import RequestProject.Vasiu.AugmentedCechNoetherianDevissage
import Mathlib.AlgebraicGeometry.AffineScheme

/-! Exact coefficient scalar transport for a map from Spec D to an affine S.
This retains the actual appLE algebra and does not identify ΓSpec with D by fiat. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

theorem affine_isoSpec_inv_appTop (S : Scheme.{u}) [IsAffine S] :
    S.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(S,⊤)).inv := by
  apply (cancel_mono S.isoSpec.hom.appTop).mp
  rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
  change 𝟙 _ = (Scheme.ΓSpecIso Γ(S,⊤)).inv ≫ S.toSpecΓ.appTop
  rw [Scheme.toSpecΓ_appTop,Iso.inv_hom_id]

def affineCoefficientSpecMap (S : Scheme.{u}) [IsAffine S]
    {D : CommRingCat.{u}} (φ : Γ(S,⊤) ⟶ D) : Spec D ⟶ S :=
  Spec.map φ ≫ S.isoSpec.inv

theorem affineCoefficientSpecMap_appLE (S : Scheme.{u}) [IsAffine S]
    {D : CommRingCat.{u}} (φ : Γ(S,⊤) ⟶ D) :
    (affineCoefficientSpecMap S φ).appLE ⊤ ⊤ (by simp) =
      φ ≫ (Scheme.ΓSpecIso D).inv := by
  have h : (affineCoefficientSpecMap S φ).appLE ⊤ ⊤ (by simp) =
      (affineCoefficientSpecMap S φ).appTop := (affineCoefficientSpecMap S φ).appLE_eq_app
  rw [h,affineCoefficientSpecMap,Scheme.Hom.comp_appTop,
    affine_isoSpec_inv_appTop, ← Scheme.ΓSpecIso_inv_naturality]

/-- The literal coefficient ring and its actual Spec sections are R-linearly
identified for the structural algebra of the produced scheme map. -/
def affineCoefficientSpecSectionsEquiv (S : Scheme.{u}) [IsAffine S]
    {D : CommRingCat.{u}} (φ : Γ(S,⊤) ⟶ D) :
    letI : Algebra Γ(S,⊤) D := φ.hom.toAlgebra
    letI : Algebra Γ(S,⊤) Γ(Spec D,⊤) :=
      ((affineCoefficientSpecMap S φ).appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    D ≃ₗ[Γ(S,⊤)] Γ(Spec D,⊤) := by
  letI : Algebra Γ(S,⊤) D := φ.hom.toAlgebra
  letI : Algebra Γ(S,⊤) Γ(Spec D,⊤) :=
    ((affineCoefficientSpecMap S φ).appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  exact
    { toFun := (Scheme.ΓSpecIso D).inv
      invFun := (Scheme.ΓSpecIso D).hom
      left_inv := Iso.inv_hom_id_apply (Scheme.ΓSpecIso D)
      right_inv := Iso.hom_inv_id_apply (Scheme.ΓSpecIso D)
      map_add' := fun a b => map_add _ a b
      map_smul' := by
        intro r d
        change (Scheme.ΓSpecIso D).inv (φ r * d) =
          ((affineCoefficientSpecMap S φ).appLE ⊤ ⊤ (by simp)).hom r *
            (Scheme.ΓSpecIso D).inv d
        rw [map_mul,affineCoefficientSpecMap_appLE]
        rfl }

end VasiuICM
#print axioms VasiuICM.affine_isoSpec_inv_appTop
#print axioms VasiuICM.affineCoefficientSpecMap_appLE

#print axioms VasiuICM.affineCoefficientSpecSectionsEquiv
