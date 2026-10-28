import RequestProject.Vasiu.CoefficientCompletedFamilyPowerRestriction
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {R : Type u} [CommRing R] (a : Ideal R)

theorem coefficientCompletedPowerBaseRestriction_scalar (n : ℕ) (r : AdicCompletion a R) :
    (coefficientCompletedPowerBaseRestriction a n).appTop.hom
      ((Scheme.ΓSpecIso (.of (AdicCompletion a R))).inv.hom r) =
      (Scheme.ΓSpecIso (.of (R ⧸ a^(n+1)))).inv.hom ((AdicCompletion.evalₐ a (n+1)) r) := by
  exact (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (AdicCompletion.evalₐ a (n+1)).toRingHom)) r).symm

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of R))

theorem coefficientCompletedFamilyPowerRestriction_scalar_product
    (n : ℕ) (r : AdicCompletion a R) (b : Γ(X,⊤)) :
    (coefficientCompletedFamilyPowerRestriction a p n).appTop.hom
      ((pullback.snd p (coefficientCompletedBaseStructure a)).appTop.hom
        ((Scheme.ΓSpecIso (.of (AdicCompletion a R))).inv.hom r) *
        (pullback.fst p (coefficientCompletedBaseStructure a)).appTop.hom b) =
      (pullback.snd p (idealPowerCoefficientStructure a n)).appTop.hom
        ((Scheme.ΓSpecIso (.of (R ⧸ a^(n+1)))).inv.hom
          ((AdicCompletion.evalₐ a (n+1)) r)) *
      (pullback.fst p (idealPowerCoefficientStructure a n)).appTop.hom b := by
  rw [coefficientCompletedFamilyPowerRestriction_product,
    coefficientCompletedPowerBaseRestriction_scalar]

end VasiuICM
#print axioms VasiuICM.coefficientCompletedFamilyPowerRestriction_scalar_product
