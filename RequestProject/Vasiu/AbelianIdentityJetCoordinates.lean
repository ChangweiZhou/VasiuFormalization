import RequestProject.Vasiu.AbelianIdentityParameterFrame
import RequestProject.Vasiu.PrincipalAugmentationJetCoefficients

/-! # Truncated coordinates for the original identity ideal

On one produced original identity chart, the actual quotient by every power
of the identity ideal has unique coefficients in the base-chart ring. The
inverse is the literal truncated polynomial in the regular identity parameter.
This describes local infinitesimal neighborhoods, not global pole sections.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors
open scoped BigOperators

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- The same original chart and parameter give all finite jet coordinates.
The coefficient map is the original structure-map action on sections. -/
theorem exists_identity_truncated_jet_coordinates (s : Spec (CommRingCat.of R)) :
    ∃ (V : (Spec (CommRingCat.of R)).affineOpens) (U : A.carrier.affineOpens)
      (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1),
      s ∈ V.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(A.carrier, U.1),
        A.one.ker.ideal U = Ideal.span {t} ∧
        Scheme.Modules.IsFrameOn
          (IdentityChart.parameterDifferential A.hom A.one U V hpre t) V.1 ∧
        letI := IdentityChart.coefficientAlgebra A.hom U V hUV
        ∀ n : ℕ,
          ∃ Φ : (Γ(A.carrier, U.1) ⧸ (A.one.ker ^ n).ideal U)
              ≃ₗ[Γ(Spec (CommRingCat.of R), V.1)]
                (Fin n → Γ(Spec (CommRingCat.of R), V.1)),
            ∀ a : Fin n → Γ(Spec (CommRingCat.of R), V.1),
              Φ.symm a = Ideal.Quotient.mk ((A.one.ker ^ n).ideal U)
                (∑ i : Fin n,
                  algebraMap Γ(Spec (CommRingCat.of R), V.1) Γ(A.carrier, U.1)
                    (a i) * t ^ (i : ℕ)) := by
  obtain ⟨V, U, hUV, hpre, hsV, t, ht, hI, hframe, _⟩ :=
    A.exists_identity_parameter_frame s
  haveI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  haveI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  refine ⟨V, U, hUV, hpre, hsV, t, ht, hI, hframe, ?_⟩
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  let σ := IdentityChart.augmentation A.hom A.one
    A.toCommGroupSchemeOver.one_hom U V hUV hpre
  have hactual : RingHom.ker σ.toRingHom = A.one.ker.ideal U :=
    IdentityChart.augmentation_ker A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V hUV hpre
  have hker : RingHom.ker σ.toRingHom = Ideal.span {t} := hactual.trans hI
  intro n
  change ∃ Φ : (Γ(A.carrier, U.1) ⧸ (A.one.ker.ideal U) ^ n)
      ≃ₗ[Γ(Spec (CommRingCat.of R), V.1)]
        (Fin n → Γ(Spec (CommRingCat.of R), V.1)),
    ∀ a : Fin n → Γ(Spec (CommRingCat.of R), V.1),
      Φ.symm a = Ideal.Quotient.mk ((A.one.ker.ideal U) ^ n)
        (∑ i : Fin n,
          algebraMap Γ(Spec (CommRingCat.of R), V.1) Γ(A.carrier, U.1)
            (a i) * t ^ (i : ℕ))
  rw [← hactual]
  exact ⟨principalAugmentationJetCoefficientsEquiv σ ht hker n,
    principalAugmentationJetCoefficientsEquiv_symm_apply σ ht hker n⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_truncated_jet_coordinates
