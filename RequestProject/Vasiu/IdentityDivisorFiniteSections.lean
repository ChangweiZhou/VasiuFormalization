import RequestProject.Vasiu.IdentityDivisorBaseSectionComplex
import RequestProject.Vasiu.IdentityPrincipalPartsPushforwardBasis
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Noetherian.Basic

/-! # Finite generation of original positive-divisor sections

Over a reduced locally noetherian base, the actual structural kernel is
one copy of the base ring. The image is a submodule of the finite actual
principal-parts module. Exactness therefore proves finite generation of
the original positive-divisor sections, without a rank or vanishing premise.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]
  [AlgebraicGeometry.IsReduced S] [IsLocallyNoetherian S]

theorem identityDivisor_finite_sections_of_principalParts
    (n : ℕ) (V : S.affineOpens)
    [Module.Finite Γ(S, V.1)
      Γ((Scheme.Modules.pushforward A.hom).obj (A.identityPrincipalPartsModule n), V.1)] :
    Module.Finite Γ(S, V.1)
      Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n), V.1) := by
  letI : IsNoetherianRing Γ(S, V.1) := IsLocallyNoetherian.component_noetherian V
  let g := A.identityPrincipalPartsBaseProjection n V.1
  letI : Module.Finite Γ(S, V.1) g.range := inferInstance
  apply Module.Finite.of_exact (f := A.identityDivisorBaseConstants n V.1)
    (g := g.rangeRestrict) ?_ g.surjective_rangeRestrict
  intro z
  exact (show g.rangeRestrict z = 0 ↔ g z = 0 from Subtype.ext_iff).trans
    (A.identityDivisorBaseSectionComplex_exact n V.1 z)

variable {R : Type u} [CommRing R]
  (B : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 B.hom]
  [AlgebraicGeometry.IsReduced (Spec (CommRingCat.of R))]
  [IsLocallyNoetherian (Spec (CommRingCat.of R))]

/-- One produced affine base neighborhood has finite original positive-divisor
section modules for every nonnegative multiple of the identity divisor. -/
theorem exists_identityDivisor_finite_sections (s : Spec (CommRingCat.of R)) :
    ∃ V : (Spec (CommRingCat.of R)).affineOpens, s ∈ V.1 ∧
      ∀ n : ℕ, Module.Finite Γ(Spec (CommRingCat.of R), V.1)
        Γ((Scheme.Modules.pushforward B.hom).obj (B.identityDivisorModule n), V.1) := by
  obtain ⟨V, hs, H⟩ := B.exists_identity_principal_parts_pushforward_basis s
  refine ⟨V, hs, ?_⟩
  intro n
  obtain ⟨b⟩ := H n
  letI := Module.Finite.of_basis b
  exact B.identityDivisor_finite_sections_of_principalParts n V

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_finite_sections_of_principalParts
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_finite_sections
