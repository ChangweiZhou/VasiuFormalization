import RequestProject.Vasiu.IdentityPrincipalPartsSheafCoefficients

/-! # Actual coefficients on any regular affine identity chart

This form accepts the original chart and a specified divisor frame. It can
therefore be applied to every affine base refinement with the restricted
parameter and the restricted original frame.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors
open scoped BigOperators

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

theorem identity_principal_parts_coefficients_on_chart
    (U : A.carrier.affineOpens) (V : S.affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (t : Γ(A.carrier, U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier, U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t}) (n : ℕ)
    (η : Γ(A.identityDivisorModule n, U.1)) (hη : Scheme.Modules.IsFrameOn η U.1)
    (hcan : Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U.1 (1 : Γ(A.carrier, U.1)) =
      HSMul.hSMul (α := Γ(A.carrier, U.1))
        (β := Γ(A.identityDivisorModule n, U.1)) (t ^ n) η) :
    letI := IdentityChart.coefficientAlgebra A.hom U V hUV
    letI : Module Γ(S, V.1) Γ(A.identityPrincipalPartsModule n, U.1) :=
      Module.compHom _ (algebraMap Γ(S, V.1) Γ(A.carrier, U.1))
    letI : IsScalarTower Γ(S, V.1) Γ(A.carrier, U.1)
        Γ(A.identityPrincipalPartsModule n, U.1) :=
      IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    ∃ E : Γ(A.identityPrincipalPartsModule n, U.1) ≃ₗ[Γ(S, V.1)] (Fin n → Γ(S, V.1)),
      ∀ a : Fin n → Γ(S, V.1),
        E.symm a = Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1
          (HSMul.hSMul (α := Γ(A.carrier, U.1))
            (β := Γ(A.identityDivisorModule n, U.1))
            (∑ i : Fin n, algebraMap Γ(S, V.1) Γ(A.carrier, U.1) (a i) * t ^ (i : ℕ)) η) := by
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  letI : Module Γ(S, V.1) Γ(A.identityPrincipalPartsModule n, U.1) :=
    Module.compHom _ (algebraMap Γ(S, V.1) Γ(A.carrier, U.1))
  letI : IsScalarTower Γ(S, V.1) Γ(A.carrier, U.1)
      Γ(A.identityPrincipalPartsModule n, U.1) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let σ := IdentityChart.augmentation A.hom A.one
    A.toCommGroupSchemeOver.one_hom U V hUV hpre
  have hker : RingHom.ker σ.toRingHom = Ideal.span {t} :=
    (IdentityChart.augmentation_ker A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V hUV hpre).trans hI
  have hpow : (RingHom.ker σ.toRingHom) ^ n = Ideal.span {t ^ n} := by
    rw [hker, Ideal.span_singleton_pow]
  let E₀ : Γ(A.identityPrincipalPartsModule n, U.1) ≃ₗ[Γ(A.carrier, U.1)]
      A.identityLocalPrincipalParts n U.1 :=
    originalAffineFrameCokernelSectionsEquiv (A.unitToIdentityDivisor n) U η hη
  let E₁ : A.identityLocalPrincipalParts n U.1 ≃ₗ[Γ(A.carrier, U.1)]
      Γ(A.carrier, U.1) ⧸ Ideal.span {t ^ n} :=
    Scheme.Modules.unitMapPrincipalPartsEquiv (A.unitToIdentityDivisor n) η hη (t ^ n) hcan
  let E₂ := (Submodule.quotEquivOfEq (Ideal.span {t ^ n})
    ((RingHom.ker σ.toRingHom) ^ n) hpow.symm).restrictScalars Γ(S, V.1)
  let Φ := principalAugmentationJetCoefficientsEquiv σ ht hker n
  let E : Γ(A.identityPrincipalPartsModule n, U.1) ≃ₗ[Γ(S, V.1)] (Fin n → Γ(S, V.1)) :=
    (((E₀.trans E₁).restrictScalars Γ(S, V.1)).trans E₂).trans Φ
  refine ⟨E, ?_⟩
  intro a
  apply E.injective
  rw [LinearEquiv.apply_symm_apply]
  symm
  change Φ (E₂ (E₁ (E₀ (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1 _)))) = a
  have he₀ (v : Γ(A.identityDivisorModule n, U.1)) :
      E₀ (Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U.1 v) =
        Submodule.Quotient.mk v :=
    originalAffineFrameCokernelSectionsEquiv_projection
      (A.unitToIdentityDivisor n) U η hη v
  have he₁ (r : Γ(A.carrier, U.1)) :
      E₁ (Submodule.Quotient.mk
        (HSMul.hSMul (α := Γ(A.carrier, U.1))
          (β := Γ(A.identityDivisorModule n, U.1)) r η)) =
        Ideal.Quotient.mk (Ideal.span {t ^ n}) r :=
    Scheme.Modules.unitMapPrincipalPartsEquiv_mk_smul
      (A.unitToIdentityDivisor n) η hη (t ^ n) hcan r
  rw [he₀, he₁]
  change Φ (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ n)
    (∑ i : Fin n, algebraMap Γ(S, V.1) Γ(A.carrier, U.1) (a i) * t ^ (i : ℕ))) = a
  exact principalAugmentationJetCoefficientsEquiv_apply_sum σ ht hker n a

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identity_principal_parts_coefficients_on_chart
