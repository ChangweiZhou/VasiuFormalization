import RequestProject.Vasiu.OriginalPrincipalRestrictionAwayBijective

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A genuine original principal piece supplies the ambient image-unit,
not merely an ambient open immersion or a replacement localization. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM

 theorem affineRestriction_principal_image_isUnit
    {X : Scheme.{u}} (U V : X.affineOpens) (hVU : V.1 ≤ U.1)
    (b : Γ(X,U.1)) (hV : V.1 = X.basicOpen b) :
    IsUnit ((X.presheaf.map (homOfLE hVU).op) b) := by
  letI := (X.presheaf.map (homOfLE hVU).op).hom.toAlgebra
  letI : IsLocalization.Away b Γ(X,V.1) :=
    U.2.isLocalization_of_eq_basicOpen b (homOfLE hVU) hV
  exact IsLocalization.Away.algebraMap_isUnit b

namespace AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

 theorem principalRestriction_model_image_isUnit
    {K B C : Type u} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K R] [Algebra K B] [Algebra K C]
    (U V : A.carrier.affineOpens) (hVU : V.1 ≤ U.1)
    (d : Γ(A.carrier,U.1)) (hV : V.1 = A.carrier.basicOpen d)
    (ψ : B →ₐ[K] C) (b : B)
    (eB : B ⊗[K] R ≃+* Γ(A.carrier,U.1))
    (eC : C ⊗[K] R ≃+* Γ(A.carrier,V.1))
    (hψ : ∀ z, eC (Algebra.TensorProduct.map ψ (AlgHom.id K R) z) =
      (A.carrier.presheaf.map (homOfLE hVU).op) (eB z))
    (hb : eB (b ⊗ₜ[K] (1 : R)) = d) :
    IsUnit (Algebra.TensorProduct.map ψ (AlgHom.id K R) (b ⊗ₜ[K] (1 : R))) := by
  have hu := affineRestriction_principal_image_isUnit U V hVU d hV
  have hm := hu.map eC.symm.toRingHom
  have he : eC.symm ((A.carrier.presheaf.map (homOfLE hVU).op) d) =
      Algebra.TensorProduct.map ψ (AlgHom.id K R) (b ⊗ₜ[K] (1 : R)) := by
    apply eC.injective
    rw [eC.apply_symm_apply,hψ,hb]
  exact he ▸ hm

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.affineRestriction_principal_image_isUnit
#print axioms VasiuICM.AbelianSchemeCore.principalRestriction_model_image_isUnit
