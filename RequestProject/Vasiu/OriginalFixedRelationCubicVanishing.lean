import RequestProject.Vasiu.OriginalDualFrameCubicVanishing
import RequestProject.Vasiu.OriginalFilteredRelationRestriction

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- SAME fixed global filtered coefficients give native cubic vanishing on
the actual Cartier chart; this preserves the equation for the other chart. -/
theorem identityDivisor_dualFrame_cubic_vanishing_of_filtered_relation
    (U : A.carrier.affineOpens) (t : Γ(A.carrier,U.1))
    (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (ξ : (k : ℕ) → Γ((A.one.ker ^ k).toModules,U.1))
    (hξ : ∀ k, IsFrameOn (ξ k) U.1)
    (he : ∀ k, Hom.app (A.one.ker ^ k).toModulesι U.1 (ξ k) = t^k)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (a1 a2 a3 a4 a6 : Γ(S,⊤))
    (hrel : A.IdentityDivisorFilteredRelation x y a1 a2 a3 a4 a6) :
    MvPolynomial.eval₂Hom (U.1.ι ≫ A.hom).appTop.hom
      (framedThreeSectionCoordinates (A.identityDivisorModule 3)
        (A.identityDivisorOrderThreeSections x y) U.1
        (dualFrame (ξ 3) (hξ 3)) (isFrameOn_dualFrame (ξ 3) (hξ 3)))
      (filteredWeierstrassCubic a1 a2 a3 a4 a6) = 0 := by
  apply A.identityDivisor_dualFrame_cubic_vanishing_of_scalar_relation
    U t (ξ 2) (ξ 3) (hξ 3) (he 2) (he 3) x y a1 a2 a3 a4 a6
  exact A.identityDivisor_local_filtered_scalar_relation U t ht ξ hξ he _ _
    a1 a2 a3 a4 a6
    (A.identityDivisor_filtered_relation_restrict U.1 x y a1 a2 a3 a4 a6 hrel)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_dualFrame_cubic_vanishing_of_filtered_relation
