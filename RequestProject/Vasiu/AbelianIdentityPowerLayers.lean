import RequestProject.Vasiu.AbelianIdentityParameterFrame
import RequestProject.Vasiu.RegularPrincipalPowerLayers

/-! # Successive power layers on the original identity chart

The produced regular identity parameter has its actual differential frame
and generates every successive layer of the literal original identity ideal.
Each layer is identified with the actual base-chart section ring. The chart,
parameter, augmentation and equivalences are all constructed from the original
abelian scheme; no jet basis or global-section theorem is an input.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- One actual identity chart simultaneously carries its parameter differential
frame and coefficient-linear bases for all successive ideal-power layers.
These are finite-thickening transition kernels, not divisor-space H0. -/
theorem exists_identity_parameter_power_layers (s : Spec (CommRingCat.of R)) :
    ∃ (V : (Spec (CommRingCat.of R)).affineOpens) (U : A.carrier.affineOpens)
      (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1),
      s ∈ V.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(A.carrier, U.1),
        A.one.ker.ideal U = Ideal.span {t} ∧
        Scheme.Modules.IsFrameOn
          (IdentityChart.parameterDifferential A.hom A.one U V hpre t) V.1 ∧
        letI := IdentityChart.coefficientAlgebra A.hom U V hUV
        ∀ n : ℕ,
          ∃ Φ : Γ(Spec (CommRingCat.of R), V.1) ≃ₗ[Γ(Spec (CommRingCat.of R), V.1)]
              ↥(Submodule.map ((A.one.ker ^ (n + 1)).ideal U).mkQ
                ((A.one.ker ^ n).ideal U)),
            (Φ 1 : Γ(A.carrier, U.1) ⧸ (A.one.ker ^ (n + 1)).ideal U) =
              Ideal.Quotient.mk ((A.one.ker ^ (n + 1)).ideal U) (t ^ n) := by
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
  change ∃ Φ : Γ(Spec (CommRingCat.of R), V.1) ≃ₗ[Γ(Spec (CommRingCat.of R), V.1)]
      ↥(Submodule.map ((A.one.ker.ideal U) ^ (n + 1)).mkQ ((A.one.ker.ideal U) ^ n)),
    (Φ 1 : Γ(A.carrier, U.1) ⧸ (A.one.ker.ideal U) ^ (n + 1)) =
      Ideal.Quotient.mk ((A.one.ker.ideal U) ^ (n + 1)) (t ^ n)
  rw [← hactual]
  exact ⟨principalAugmentationPowerLayerEquiv σ ht hker n,
    principalAugmentationPowerLayerEquiv_one σ ht hker n⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_parameter_power_layers
