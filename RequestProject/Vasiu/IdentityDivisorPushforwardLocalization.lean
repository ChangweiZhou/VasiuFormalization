import RequestProject.Vasiu.IdentityDivisorBaseOpenClearing
import RequestProject.Vasiu.ModulePushforwardBasicOpenClearing

/-! # The original positive-divisor pushforward localizes

The statement uses the genuine pushforward module sheaf on the original base,
its actual restriction map, and its actual base structure-sheaf scalars.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]
  [IsLocallyNoetherian (Spec (CommRingCat.of R))]

theorem exists_identityDivisor_pushforward_localization
    (s : Spec (CommRingCat.of R)) (n : ℕ) :
    ∃ V : (Spec (CommRingCat.of R)).affineOpens, s ∈ V.1 ∧
      ∀ b : Γ(Spec (CommRingCat.of R), V.1),
        let N := (Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n)
        letI : Module Γ(Spec (CommRingCat.of R), V.1)
            Γ(N, (Spec (CommRingCat.of R)).basicOpen b) :=
          Module.compHom _ ((Spec (CommRingCat.of R)).presheaf.map
            (homOfLE ((Spec (CommRingCat.of R)).basicOpen_le b)).op).hom
        IsLocalizedModule (Submonoid.powers b)
          (Scheme.Modules.basicOpenSectionRestrictionLinear N b) := by
  obtain ⟨V, hs, hnum, hker⟩ := A.exists_identityDivisor_whole_preimage_denominator_clearing s n
  refine ⟨V, hs, ?_⟩
  intro b
  exact Scheme.Modules.pushforward_basicOpenRestriction_isLocalizedModule
    A.hom (A.identityDivisorModule n) V.1 b
    (hnum (A.hom.app V.1 b)) (hker (A.hom.app V.1 b))

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_pushforward_localization
