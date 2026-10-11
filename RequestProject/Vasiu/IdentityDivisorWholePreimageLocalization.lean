import RequestProject.Vasiu.IdentityDivisorBaseOpenClearing
import RequestProject.Vasiu.ModuleSectionBasicOpenLocalization

/-! # Actual positive-divisor section localization on whole preimages

The actual restriction map is a localization, with its original scalar action,
on one produced base neighborhood of each point. In particular the statement
applies to every pulled-back base function; its basic open is the full preimage
of the original base basic open by `Scheme.preimage_basicOpen`.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]
  [IsLocallyNoetherian (Spec (CommRingCat.of R))]

theorem exists_identityDivisor_whole_preimage_localization
    (s : Spec (CommRingCat.of R)) (n : ℕ) :
    ∃ V : (Spec (CommRingCat.of R)).affineOpens, s ∈ V.1 ∧
      ∀ f : Γ(A.carrier, A.hom ⁻¹ᵁ V.1),
        letI : Module Γ(A.carrier, A.hom ⁻¹ᵁ V.1)
            Γ(A.identityDivisorModule n, A.carrier.basicOpen f) :=
          Module.compHom _
            (A.carrier.presheaf.map (homOfLE (A.carrier.basicOpen_le f)).op).hom
        IsLocalizedModule (Submonoid.powers f)
          (Scheme.Modules.basicOpenSectionRestrictionLinear (A.identityDivisorModule n) f) := by
  obtain ⟨V, hs, hnum, hker⟩ := A.exists_identityDivisor_whole_preimage_denominator_clearing s n
  refine ⟨V, hs, ?_⟩
  intro f
  letI : Module Γ(A.carrier, A.hom ⁻¹ᵁ V.1)
      Γ(A.identityDivisorModule n, A.carrier.basicOpen f) :=
    Module.compHom _
      (A.carrier.presheaf.map (homOfLE (A.carrier.basicOpen_le f)).op).hom
  exact Scheme.Modules.basicOpenSectionRestriction_isLocalizedModule
    (A.identityDivisorModule n) f (hnum f) (hker f)

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_whole_preimage_localization
