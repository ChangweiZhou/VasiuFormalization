import RequestProject.Vasiu.AbelianIdentityConormalChart
import RequestProject.Vasiu.PrincipalAugmentationDifferentialBasis

/-! # A first-jet differential basis on actual identity charts

The chart and regular parameter come from the actual identity section of the
original abelian scheme. The induced coefficient-linear equivalence sends one
to the derivative of that parameter. This is a statement about the actual
affine section rings, not a claim about global sections or Riemann–Roch.
-/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry nonZeroDivisors
open scoped TensorProduct

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- The actual identity ideal has a produced regular parameter whose derivative
is a basis of the identity pullback of the affine module of differentials. -/
theorem exists_identity_differential_basis (s : Spec (CommRingCat.of R)) :
    ∃ (V : (Spec (CommRingCat.of R)).affineOpens) (U : A.carrier.affineOpens)
      (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1),
      s ∈ V.1 ∧
      letI := IdentityChart.coefficientAlgebra A.hom U V hUV
      letI := (IdentityChart.augmentationRingHom A.one U V hpre).toAlgebra
      ∃ t ∈ nonZeroDivisors Γ(A.carrier, U.1),
        A.one.ker.ideal U = Ideal.span {t} ∧
        ∃ Φ : Γ(Spec (CommRingCat.of R), V.1) ≃ₗ[Γ(Spec (CommRingCat.of R), V.1)]
            Γ(Spec (CommRingCat.of R), V.1) ⊗[Γ(A.carrier, U.1)]
              Ω[Γ(A.carrier, U.1)⁄Γ(Spec (CommRingCat.of R), V.1)],
          Φ 1 = (1 : Γ(Spec (CommRingCat.of R), V.1)) ⊗ₜ[Γ(A.carrier, U.1)]
            KaehlerDifferential.D Γ(Spec (CommRingCat.of R), V.1)
              Γ(A.carrier, U.1) t := by
  obtain ⟨V, U, hsV, hUV, hpre, t, ht, hI⟩ := A.exists_identity_cartier_affineChart s
  haveI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  haveI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  refine ⟨V, U, hUV, hpre, hsV, ?_⟩
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  letI := (IdentityChart.augmentationRingHom A.one U V hpre).toAlgebra
  let σ := IdentityChart.augmentation A.hom A.one
    A.toCommGroupSchemeOver.one_hom U V hUV hpre
  have hker : RingHom.ker σ.toRingHom = Ideal.span {t} :=
    (IdentityChart.augmentation_ker A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V hUV hpre).trans hI
  exact ⟨t, ht, hI, principalAugmentationDifferentialEquiv σ ht hker,
    principalAugmentationDifferentialEquiv_one σ ht hker⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_differential_basis
