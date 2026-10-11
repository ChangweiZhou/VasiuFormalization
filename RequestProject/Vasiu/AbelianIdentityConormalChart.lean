import RequestProject.Vasiu.AbelianIdentityCartierChart
import RequestProject.Vasiu.IdentityChartAugmentation

/-! # Actual identity Cartier charts with their conormal comparison

The affine chart and its regular equation are produced from the original
abelian scheme. The augmentation and conormal comparison are constructed
from its actual identity section. No chart, augmentation, or comparison
is supplied as an external hypothesis. This remains a local first-jet
statement and does not assert global sections or Riemann–Roch.
-/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry nonZeroDivisors
open scoped TensorProduct

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- A produced affine identity chart carries its actual regular equation
and the conormal comparison `[x] ↦ 1 ⊗ dx` on its actual identity ideal. -/
theorem exists_identity_conormal_affineChart (s : Spec (CommRingCat.of R)) :
    ∃ (V : (Spec (CommRingCat.of R)).affineOpens) (U : A.carrier.affineOpens)
      (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1),
      s ∈ V.1 ∧
      letI := IdentityChart.coefficientAlgebra A.hom U V hUV
      letI := (IdentityChart.augmentationRingHom A.one U V hpre).toAlgebra
      ∃ t ∈ nonZeroDivisors Γ(A.carrier, U.1),
        A.one.ker.ideal U = Ideal.span {t} ∧
        ∃ Φ : (A.one.ker.ideal U).Cotangent ≃ₗ[Γ(Spec (CommRingCat.of R), V.1)]
            Γ(Spec (CommRingCat.of R), V.1) ⊗[Γ(A.carrier, U.1)]
              Ω[Γ(A.carrier, U.1)⁄Γ(Spec (CommRingCat.of R), V.1)],
          ∀ x : A.one.ker.ideal U,
            Φ ((A.one.ker.ideal U).toCotangent x) =
              (1 : Γ(Spec (CommRingCat.of R), V.1)) ⊗ₜ[Γ(A.carrier, U.1)]
                KaehlerDifferential.D Γ(Spec (CommRingCat.of R), V.1)
                  Γ(A.carrier, U.1) x.1 := by
  obtain ⟨V, U, hsV, hUV, hpre, t, ht, hI⟩ := A.exists_identity_cartier_affineChart s
  haveI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  haveI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  refine ⟨V, U, hUV, hpre, hsV, ?_⟩
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  letI := (IdentityChart.augmentationRingHom A.one U V hpre).toAlgebra
  refine ⟨t, ht, hI, ?_⟩
  exact IdentityChart.exists_idealConormalEquiv A.hom A.one
    A.toCommGroupSchemeOver.one_hom U V hUV hpre

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_conormal_affineChart
