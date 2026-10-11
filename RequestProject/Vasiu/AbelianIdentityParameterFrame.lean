import RequestProject.Vasiu.AbelianIdentityDifferentialSections
import RequestProject.Vasiu.FramedSectionBasis

/-! # The actual parameter differential is a sheaf frame

The produced regular identity parameter differentiates to a frame of the
original identity differential sheaf on every subopen of its affine base
chart. Transport through the original global identity comparison gives
the corresponding frame on the whole inverse image of that base chart.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry nonZeroDivisors
open scoped TensorProduct

namespace VasiuICM.IdentityChart

variable {R : Type u} [CommRing R] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of R)) (e : Spec (CommRingCat.of R) ⟶ X)
  (U : X.affineOpens) (V : (Spec (CommRingCat.of R)).affineOpens)
  (hpre : e ⁻¹ᵁ U.1 = V.1)

/-- The literal identity pullback of the original differential of a chart function. -/
def parameterDifferential (t : Γ(X, U.1)) :
    Γ((Scheme.Modules.pullback e).obj p.kaehler, V.1) := by
  letI := p.sectionsAlgebra U.1
  exact ((Scheme.Modules.pullback e).obj p.kaehler).presheaf.map
    (eqToHom hpre.symm).op
    (Scheme.Modules.pullbackLocalSection e
      (p.kaehlerToSections U.1 (KaehlerDifferential.D R Γ(X, U.1) t)))

end VasiuICM.IdentityChart

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- The regular equation of the actual identity has a differential which is
a genuine sheaf frame, and its invariant extension frames the whole family
over the produced affine base neighborhood. -/
theorem exists_identity_parameter_frame (s : Spec (CommRingCat.of R)) :
    ∃ (V : (Spec (CommRingCat.of R)).affineOpens) (U : A.carrier.affineOpens)
      (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1),
      s ∈ V.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(A.carrier, U.1),
        A.one.ker.ideal U = Ideal.span {t} ∧
        let ξ := IdentityChart.parameterDifferential A.hom A.one U V hpre t
        Scheme.Modules.IsFrameOn ξ V.1 ∧
        Scheme.Modules.IsFrameOn
          (A.identityDifferentialComparisonIso.inv.app (A.hom ⁻¹ᵁ V.1)
            (Scheme.Modules.pullbackLocalSection A.hom ξ)) (A.hom ⁻¹ᵁ V.1) := by
  obtain ⟨V, U, hsV, hUV, hpre, ⟨t, ht, hI⟩, η, hη⟩ :=
    A.exists_identity_framed_cartier_affineChart s
  haveI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  haveI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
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
  have hvalue : (P.trans Q) 1 =
      IdentityChart.parameterDifferential A.hom A.one U V hpre t := by
    change Q (principalAugmentationDifferentialEquiv σ ht hker 1) = _
    rw [principalAugmentationDifferentialEquiv_one]
    change IdentityChart.differentialPullbackSectionsEquiv A.hom A.one
        U V hUV hpre η hη
        ((1 : Γ(Spec (CommRingCat.of R), V.1)) ⊗ₜ[Γ(A.carrier, U.1)]
          KaehlerDifferential.D Γ(Spec (CommRingCat.of R), V.1) Γ(A.carrier, U.1) t) = _
    rw [IdentityChart.differentialPullbackSectionsEquiv_tmul_D, one_smul]
    rfl
  have hframe := isFrameOn_linearEquiv_one (P.trans Q)
    ⟨FramedPullbackSections.pulledSection A.one A.hom.kaehler U.1 V.1 hpre η,
      FramedPullbackSections.pulledSection_isFrameOn A.one A.hom.kaehler
        U.1 V.1 hpre η hη⟩
  rw [hvalue] at hframe
  refine ⟨V, U, hUV, hpre, hsV, t, ht, hI, hframe, ?_⟩
  exact (hframe.pullbackLocalSection A.hom).map_iso
    A.identityDifferentialComparisonIso.symm

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_parameter_frame
