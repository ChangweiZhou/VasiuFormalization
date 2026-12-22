import RequestProject.Vasiu.IdentityDivisorPushforwardLocalization
import RequestProject.Vasiu.ModuleClearingOfLocalization

/-! # Denominator clearing on the canonical original affine base charts

The chart and pushforward are the original ones. Clearing is transported
through the canonical open immersion, without any assumed presentation.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]
  [IsLocallyNoetherian (Spec (CommRingCat.of R))]

theorem exists_identityDivisor_affine_chart_clearing
    (s : Spec (CommRingCat.of R)) (n : ℕ) :
    ∃ V : (Spec (CommRingCat.of R)).affineOpens, s ∈ V.1 ∧
      Scheme.Modules.HasBasicOpenClearing
        (((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n)).restrict
          V.2.fromSpec) ⊤ := by
  obtain ⟨V, hs, H⟩ := A.exists_identityDivisor_pushforward_localization s n
  refine ⟨V, hs, ?_⟩
  have hV := Scheme.Modules.HasBasicOpenClearing.of_localized_restrictions
    ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n)) V.1 H
  apply Scheme.Modules.HasBasicOpenClearing.restrict
  simpa only [Scheme.Hom.image_top_eq_opensRange, V.2.opensRange_fromSpec] using! hV

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_affine_chart_clearing
