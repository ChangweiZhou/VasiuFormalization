import RequestProject.Vasiu.OriginalPrincipalRestrictionImageUnit
import RequestProject.Vasiu.CanonicalPrincipalLocalizationEventually
import RequestProject.Vasiu.CanonicalAwayBijectiveConjugation

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A genuine original principal-piece comparison produces an exact
localization stage, preserving its literal principal-open image. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM

def PrincipalMapCertificate {B C : Type u} [CommRing B] [CommRing C]
    (φ : B →+* C) (b : B) : Prop :=
  IsUnit (φ b) ∧
    (letI := φ.toAlgebra; IsLocalization.Away b C) ∧
    IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) ∧
    Set.range (PrimeSpectrum.comap φ) = (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum B))

namespace AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

 theorem principalInclusion_model_eventually_localization
    {K B C : Type u} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K R] [Algebra K B] [Algebra K C]
    [Algebra.FinitePresentation K B] [Algebra.FinitePresentation K C]
    (U V : A.carrier.affineOpens) (hVU : V.1 ≤ U.1)
    (d : Γ(A.carrier,U.1)) (hV : V.1 = A.carrier.basicOpen d)
    (ψ : B →ₐ[K] C) (b : B)
    (eB : B ⊗[K] R ≃+* Γ(A.carrier,U.1))
    (eC : C ⊗[K] R ≃+* Γ(A.carrier,V.1))
    (hψ : ∀ z, eC (Algebra.TensorProduct.map ψ (AlgHom.id K R) z) =
      (A.carrier.presheaf.map (homOfLE hVU).op) (eB z))
    (hb : eB (b ⊗ₜ[K] (1 : R)) = d)
    (T : Subalgebra K R) (hT : T.FG) :
    ∃ D : Subalgebra K R, T ≤ D ∧ D.FG ∧
      PrincipalMapCertificate
        (Algebra.TensorProduct.map ψ (AlgHom.id K D)).toRingHom (b ⊗ₜ[K] (1 : D)) := by
  have hu := A.principalRestriction_model_image_isUnit U V hVU d hV ψ b eB eC hψ hb
  have hbij : Function.Bijective (Localization.awayMap
      (Algebra.TensorProduct.map ψ (AlgHom.id K R)).toRingHom (b ⊗ₜ[K] (1 : R))) := by
    apply canonicalAway_bijective_of_equiv_square
      (Algebra.TensorProduct.map ψ (AlgHom.id K R)).toRingHom
      (A.carrier.presheaf.map (homOfLE hVU).op).hom eB eC hψ (b ⊗ₜ[K] (1 : R))
    rw [hb]
    exact A.affineRestriction_awayMap_bijective U V hVU d hV.ge
  exact canonical_principal_localization_eventually ψ b T hT hu hbij

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.principalInclusion_model_eventually_localization
