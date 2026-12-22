import RequestProject.Vasiu.OriginalFilteredRelationExpansion
import RequestProject.Vasiu.OriginalNormalizedLowPoleBases
import RequestProject.Vasiu.OriginalDegreeSixLowerPole

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Module
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- The actual normalized original sections satisfy a filtered Weierstrass
relation in H0(O(6e)). No projective cubic identification is asserted. -/
theorem exists_identityDivisor_filtered_weierstrass_relation
    (hconst : Function.Bijective (A.identityDivisorBaseConstants 1 ⊤))
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : (k : ℕ) → Γ((A.one.ker ^ k).toModules,U.1))
    (hξ : ∀ k, IsFrameOn (ξ k) U.1)
    (he : ∀ k, Hom.app (A.one.ker ^ k).toModulesι U.1 (ξ k) = t^k)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (hx : A.identityDivisorLeadingCoefficient 2 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 2) x = 1)
    (hy : A.identityDivisorLeadingCoefficient 3 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 3) y = 1) :
    ∃ a6 a4 a3 a2 a1 : Γ(S,⊤),
      A.identityDivisorBaseProduct 3 3 ⊤ y y -
        A.identityDivisorBaseProduct 2 4 ⊤ x (A.identityDivisorBaseProduct 2 2 ⊤ x x) =
      (((a6 • A.identityDivisorBaseConstants 6 ⊤ 1 +
        a4 • A.identityDivisorBaseOrderMap (show 2 ≤ 6 by omega) x) +
        a3 • A.identityDivisorBaseOrderMap (show 3 ≤ 6 by omega) y) +
        a2 • A.identityDivisorBaseOrderMap (show 4 ≤ 6 by omega)
          (A.identityDivisorBaseProduct 2 2 ⊤ x x)) +
        a1 • A.identityDivisorBaseOrderMap (show 5 ≤ 6 by omega)
          (A.identityDivisorBaseProduct 2 3 ⊤ x y) := by
  obtain ⟨b2,b3,hb21,hb2x,hb31,hb3x,hb3y⟩ :=
    A.exists_identityDivisor_normalized_lowPole_bases hconst U hpre t hI
      (ξ 1) (hξ 1) (ξ 2) (hξ 2) (ξ 3) (hξ 3) (he 1) (he 2) (he 3) x y hx hy
  obtain ⟨b4,b5,hb4,hb4xx,hb5,hb5xy⟩ :=
    A.exists_identityDivisor_monomial_bases_four_five U hpre t ht hI ξ hξ he x y hx hy b3
  obtain ⟨z,hz⟩ := A.identityDivisor_degreeSix_difference_in_orderFive
    U hpre t ht hI ξ hξ he x y hx hy
  obtain ⟨a,a2,a1,ha⟩ := A.identityDivisor_orderFive_image_expansion b3 b4 b5
    (A.identityDivisorBaseProduct 2 2 ⊤ x x) (A.identityDivisorBaseProduct 2 3 ⊤ x y)
    hb4 hb4xx hb5 hb5xy z
  exact A.identityDivisor_orderFive_image_expansion_one_x_y b3 x y
    (A.identityDivisorBaseProduct 2 2 ⊤ x x) (A.identityDivisorBaseProduct 2 3 ⊤ x y)
    hb31 hb3x hb3y _ ⟨a,a2,a1,hz.symm.trans ha⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_filtered_weierstrass_relation
