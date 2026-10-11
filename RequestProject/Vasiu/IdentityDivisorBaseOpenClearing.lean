import RequestProject.Vasiu.IdentityDivisorTwoFrameCover
import RequestProject.Vasiu.ModulePairFrameBasicOpenClearing

/-! # Denominator clearing on whole original base preimages

The compact two-frame cover is produced from the given smooth relative curve.
The conclusions concern the actual positive-divisor sheaf on the entire original
preimage, not merely its chosen affine identity chart.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]
  [IsLocallyNoetherian (Spec (CommRingCat.of R))]

theorem exists_identityDivisor_whole_preimage_denominator_clearing
    (s : Spec (CommRingCat.of R)) (n : ℕ) :
    ∃ V : (Spec (CommRingCat.of R)).affineOpens, s ∈ V.1 ∧
      (∀ (f : Γ(A.carrier, A.hom ⁻¹ᵁ V.1))
          (x : Γ(A.identityDivisorModule n, A.carrier.basicOpen f)),
        ∃ (k : ℕ) (y : Γ(A.identityDivisorModule n, A.hom ⁻¹ᵁ V.1)),
          (A.identityDivisorModule n).presheaf.map
            (homOfLE (A.carrier.basicOpen_le f)).op y =
            (A.carrier.presheaf.map (homOfLE (A.carrier.basicOpen_le f)).op f) ^ k • x) ∧
      (∀ (f : Γ(A.carrier, A.hom ⁻¹ᵁ V.1))
          (x : Γ(A.identityDivisorModule n, A.hom ⁻¹ᵁ V.1)),
        (A.identityDivisorModule n).presheaf.map
          (homOfLE (A.carrier.basicOpen_le f)).op x = 0 →
        ∃ k : ℕ, f ^ k • x = 0) := by
  obtain ⟨V, U, W, hUV, hWV, hs, hcover, hU, hU', hW, hW', hI, ξ, hξ, hη⟩ :=
    A.exists_identityDivisor_compact_two_frame_cover s n
  refine ⟨V, hs, ?_, ?_⟩
  · intro f x
    exact Scheme.Modules.pair_frame_exists_eq_pow_smul (A.identityDivisorModule n)
      (A.hom ⁻¹ᵁ V.1) U.1 W hUV hWV hcover ξ hξ hU hU'
      (Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier, W)))
      hη hW hW' hI f x
  · intro f x hx
    exact Scheme.Modules.pair_frame_exists_pow_smul_eq_zero_of_basicOpen
      (A.identityDivisorModule n) (A.hom ⁻¹ᵁ V.1) U.1 W hUV hWV hcover
      ξ hξ hU
      (Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier, W)))
      hη hW f x hx

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_whole_preimage_denominator_clearing
