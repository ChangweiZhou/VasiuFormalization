import RequestProject.Vasiu.IdentityPrincipalPartsBaseDerivedLinear
import RequestProject.Vasiu.IdentityPrincipalPartsPushforwardBasis
import Mathlib.Algebra.Module.FinitePresentation

/-! # Finite presentation of the actual derived obstruction image

A single produced original base neighborhood works for every multiplicity.
The object is the image inside the actual derived Ext group, with the original
base coefficient action. No finiteness or rank of the full H1 is assumed.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]
  [IsLocallyNoetherian (Spec (CommRingCat.of R))]

/-- The actual connecting image is finitely presented on one original affine
neighborhood simultaneously for every nonnegative divisor multiplicity. -/
theorem exists_identityPrincipalParts_finitelyPresented_derivedImage
    (s : Spec (CommRingCat.of R)) :
    ∃ V : (Spec (CommRingCat.of R)).affineOpens, s ∈ V.1 ∧ ∀ n : ℕ,
      Module.FinitePresentation Γ(Spec (CommRingCat.of R), V.1)
        (A.identityPrincipalPartsBaseDerivedLinear n V.1).range := by
  obtain ⟨V, hs, H⟩ := A.exists_identity_principal_parts_pushforward_basis s
  refine ⟨V, hs, ?_⟩
  intro n
  obtain ⟨b⟩ := H n
  letI := Module.Finite.of_basis b
  letI : IsNoetherianRing Γ(Spec (CommRingCat.of R), V.1) :=
    IsLocallyNoetherian.component_noetherian V
  exact Module.finitePresentation_of_finite _ _

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identityPrincipalParts_finitelyPresented_derivedImage
