import RequestProject.Vasiu.IdentityDivisorAffineChartClearing
import RequestProject.Vasiu.ModuleAffineClearingLocalization
import RequestProject.Vasiu.ModuleTildeFromLocalizedSections

/-! # The canonical affine comparison for the original divisor pushforward

On a produced affine base chart, the genuine pushforward module is the tilde
of its own actual global-section module. The canonical counit is proved to be
an isomorphism from the constructed denominator-clearing theorem.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]
  [IsLocallyNoetherian (Spec (CommRingCat.of R))]

theorem exists_identityDivisor_affine_tilde_comparison
    (s : Spec (CommRingCat.of R)) (n : ℕ) :
    ∃ V : (Spec (CommRingCat.of R)).affineOpens, s ∈ V.1 ∧
      IsIso (Scheme.Modules.fromTildeΓ (R := Γ(Spec (CommRingCat.of R), V.1))
        (((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n)).restrict
          V.2.fromSpec)) := by
  obtain ⟨V, hs, H⟩ := A.exists_identityDivisor_affine_chart_clearing s n
  refine ⟨V, hs, ?_⟩
  apply Scheme.Modules.isIso_fromTildeΓ_of_localized_restrictions
  intro r
  exact Scheme.Modules.affine_basicOpenRestriction_isLocalizedModule _ H r

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_affine_tilde_comparison
