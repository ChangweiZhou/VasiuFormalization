import RequestProject.Vasiu.IdentityDivisorFiniteAffineChartClearing
import RequestProject.Vasiu.ModuleAffineClearingLocalization
import RequestProject.Vasiu.ModuleTildeFromLocalizedSections
import Mathlib.Algebra.Module.FinitePresentation

/-! # Canonical finitely presented affine models of the original pushforward

One constructed original base neighborhood works for every divisor multiplicity.
The actual pushforward sections and its canonical chart's own global-section
module are finitely presented, and the actual affine counit is an isomorphism.
This does not assert local freeness, an expected rank, or higher base change.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]
  [AlgebraicGeometry.IsReduced (Spec (CommRingCat.of R))]
  [IsLocallyNoetherian (Spec (CommRingCat.of R))]

theorem exists_identityDivisor_finitely_presented_affine_models
    (s : Spec (CommRingCat.of R)) :
    ∃ V : (Spec (CommRingCat.of R)).affineOpens, s ∈ V.1 ∧ ∀ n : ℕ,
      let N := (Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n)
      let Q := N.restrict V.2.fromSpec
      Module.FinitePresentation Γ(Spec (CommRingCat.of R), V.1) Γ(N, V.1) ∧
      Module.FinitePresentation Γ(Spec (CommRingCat.of R), V.1)
        ((moduleSpecΓFunctor (R := Γ(Spec (CommRingCat.of R), V.1))).obj Q) ∧
      IsIso (Scheme.Modules.fromTildeΓ (R := Γ(Spec (CommRingCat.of R), V.1)) Q) := by
  obtain ⟨V, hs, H⟩ := A.exists_identityDivisor_finite_affine_chart_clearing s
  refine ⟨V, hs, ?_⟩
  intro n
  obtain ⟨hfinite, hchart, hclear⟩ := H n
  letI : IsNoetherianRing Γ(Spec (CommRingCat.of R), V.1) :=
    IsLocallyNoetherian.component_noetherian V
  letI := hfinite
  letI := hchart
  refine ⟨Module.finitePresentation_of_finite _ _, Module.finitePresentation_of_finite _ _, ?_⟩
  apply Scheme.Modules.isIso_fromTildeΓ_of_localized_restrictions
  intro r
  exact Scheme.Modules.affine_basicOpenRestriction_isLocalizedModule _ hclear r

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_finitely_presented_affine_models
