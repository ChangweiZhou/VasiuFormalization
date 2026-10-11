import RequestProject.Vasiu.AbelianIdentityFramedCartierChart
import RequestProject.Vasiu.IdentityChartDifferentialPullback
import RequestProject.Vasiu.PrincipalAugmentationDifferentialBasis

/-! # A produced parameter gives a basis in the actual identity sheaf

The affine charts, regular identity equation, and differential frame are
produced from the original abelian scheme. The resulting coefficient-linear
equivalence sends one to the literal identity pullback of the differential
of that equation, in the original differential sheaf.

This is a local first-jet statement. It does not assert global functions or
Riemann–Roch sections.
-/

set_option autoImplicit false
noncomputable section
universe u

open CategoryTheory Opposite AlgebraicGeometry nonZeroDivisors
open scoped TensorProduct

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- A produced regular identity parameter differentiates to a basis of the
sections of the original identity pullback differential sheaf. -/
theorem exists_identity_differential_section_basis (s : Spec (CommRingCat.of R)) :
    ∃ (V : (Spec (CommRingCat.of R)).affineOpens) (U : A.carrier.affineOpens)
      (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1),
      s ∈ V.1 ∧
      letI := A.hom.sectionsAlgebra U.1
      ∃ t ∈ nonZeroDivisors Γ(A.carrier, U.1),
        A.one.ker.ideal U = Ideal.span {t} ∧
        ∃ Φ : Γ(Spec (CommRingCat.of R), V.1) ≃ₗ[Γ(Spec (CommRingCat.of R), V.1)]
            Γ((Scheme.Modules.pullback A.one).obj A.hom.kaehler, V.1),
          Φ 1 = ((Scheme.Modules.pullback A.one).obj A.hom.kaehler).presheaf.map
            (eqToHom hpre.symm).op
            (Scheme.Modules.pullbackLocalSection A.one
              (A.hom.kaehlerToSections U.1
                (KaehlerDifferential.D R Γ(A.carrier, U.1) t))) := by
  obtain ⟨V, U, hsV, hUV, hpre, ⟨t, ht, hI⟩, η, hη⟩ :=
    A.exists_identity_framed_cartier_affineChart s
  haveI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  haveI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  refine ⟨V, U, hUV, hpre, hsV, ?_⟩
  letI := A.hom.sectionsAlgebra U.1
  letI := Scheme.Hom.sectionsAlgebra (𝟙 (Spec (CommRingCat.of R))) V.1
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  letI := (IdentityChart.augmentationRingHom A.one U V hpre).toAlgebra
  let σ := IdentityChart.augmentation A.hom A.one
    A.toCommGroupSchemeOver.one_hom U V hUV hpre
  have hker : RingHom.ker σ.toRingHom = Ideal.span {t} :=
    (IdentityChart.augmentation_ker A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V hUV hpre).trans hI
  let P := principalAugmentationDifferentialEquiv σ ht hker
  let Q := IdentityChart.differentialPullbackSectionsEquiv A.hom A.one
    U V hUV hpre η hη
  refine ⟨t, ht, hI, P.trans Q, ?_⟩
  change Q (principalAugmentationDifferentialEquiv σ ht hker 1) = _
  rw [principalAugmentationDifferentialEquiv_one]
  change IdentityChart.differentialPullbackSectionsEquiv A.hom A.one
      U V hUV hpre η hη
      ((1 : Γ(Spec (CommRingCat.of R), V.1)) ⊗ₜ[Γ(A.carrier, U.1)]
        KaehlerDifferential.D Γ(Spec (CommRingCat.of R), V.1) Γ(A.carrier, U.1) t) = _
  rw [IdentityChart.differentialPullbackSectionsEquiv_tmul_D, one_smul]

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_differential_section_basis
