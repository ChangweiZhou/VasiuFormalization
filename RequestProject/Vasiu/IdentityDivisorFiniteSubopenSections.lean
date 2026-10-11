import RequestProject.Vasiu.IdentityDivisorFiniteSections
import RequestProject.Vasiu.IdentityPrincipalPartsPushforwardLocalFrames

/-! # Finite original positive-divisor sections on all affine base subopens -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]
  [AlgebraicGeometry.IsReduced (Spec (CommRingCat.of R))]
  [IsLocallyNoetherian (Spec (CommRingCat.of R))]

/-- The produced neighborhood works simultaneously for every n and every
original affine base subopen. -/
theorem exists_identityDivisor_finite_subopen_sections (s : Spec (CommRingCat.of R)) :
    ∃ V : (Spec (CommRingCat.of R)).affineOpens, s ∈ V.1 ∧
      ∀ (W : (Spec (CommRingCat.of R)).affineOpens), W.1 ≤ V.1 →
        ∀ n : ℕ, Module.Finite Γ(Spec (CommRingCat.of R), W.1)
          Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n), W.1) := by
  obtain ⟨V, hs, H⟩ := A.exists_identity_principal_parts_pushforward_local_frames s
  refine ⟨V, hs, ?_⟩
  intro W hWV n
  obtain ⟨e, He⟩ := H n
  obtain ⟨b, _⟩ := He W.1 hWV
  letI := Module.Finite.of_basis b
  exact A.identityDivisor_finite_sections_of_principalParts n W

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_finite_subopen_sections
