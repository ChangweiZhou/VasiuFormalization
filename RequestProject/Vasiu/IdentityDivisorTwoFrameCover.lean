import RequestProject.Vasiu.IdentityDivisorOffIdentityFrame
import RequestProject.Vasiu.IdentityPrincipalPartsProducedLiftingCriterion
import Mathlib.AlgebraicGeometry.Noetherian

/-! # Produced compact two-frame covers of whole original base preimages

The identity chart carries the already constructed positive-divisor frame.
Its complement carries the literal canonical section. Compactness comes from
the original proper finite-type geometry over the locally noetherian affine base.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]
  [IsLocallyNoetherian (Spec (CommRingCat.of R))]

theorem exists_identityDivisor_compact_two_frame_cover
    (s : Spec (CommRingCat.of R)) (n : ℕ) :
    ∃ (V : (Spec (CommRingCat.of R)).affineOpens) (U : A.carrier.affineOpens)
      (W : A.carrier.Opens) (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hWV : W ≤ A.hom ⁻¹ᵁ V.1),
      s ∈ V.1 ∧ A.hom ⁻¹ᵁ V.1 ≤ U.1 ⊔ W ∧
      IsCompact U.1.1 ∧ IsQuasiSeparated U.1.1 ∧
      IsCompact W.1 ∧ IsQuasiSeparated W.1 ∧ IsCompact (U.1 ⊓ W).1 ∧
      ∃ ξ : Γ(A.identityDivisorModule n, U.1),
        Scheme.Modules.IsFrameOn ξ U.1 ∧
        Scheme.Modules.IsFrameOn
          (Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) W (1 : Γ(A.carrier, W))) W := by
  letI : IsLocallyNoetherian A.carrier := LocallyOfFiniteType.isLocallyNoetherian A.hom
  letI : CompactSpace A.carrier := QuasiCompact.compactSpace_of_compactSpace A.hom
  letI : IsNoetherian A.carrier := ⟨⟩
  obtain ⟨V, U, hUV, hpre, hs, t, ht, hI, H⟩ :=
    A.exists_identity_principal_parts_sheaf_coefficients s
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  obtain ⟨ξ, hξ, E, hE⟩ := H n
  obtain ⟨W, hWV, hW, hcover, _⟩ :=
    A.identityPrincipalParts_global_lifting_criterion V.1 U hUV hpre n ξ hξ
  exact ⟨V, U, W, hUV, hWV, hs, hcover,
    NoetherianSpace.isCompact _, IsQuasiSeparated.of_quasiSeparatedSpace _,
    NoetherianSpace.isCompact _, IsQuasiSeparated.of_quasiSeparatedSpace _,
    NoetherianSpace.isCompact _, ξ, hξ,
    A.identityDivisor_unit_section_frame_off_identity n W hW⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_compact_two_frame_cover
