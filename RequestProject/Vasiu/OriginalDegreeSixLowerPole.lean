import RequestProject.Vasiu.OriginalNativeLeadingProduct
import RequestProject.Vasiu.OriginalFieldDivisorOrderQuotient

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- The literal y² minus x·(x·x) lies in the actual order-five image.
This is a filtered section relation, not yet a projective cubic model. -/
theorem identityDivisor_degreeSix_difference_in_orderFive
    (O : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ O.1 = ⊤)
    (t : Γ(A.carrier,O.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,O.1))
    (hI : A.one.ker.ideal O = Ideal.span {t})
    (ξ : ∀ n : ℕ, Γ((A.one.ker ^ n).toModules,O.1))
    (hξ : ∀ n, IsFrameOn (ξ n) O.1)
    (himage : ∀ n, Hom.app (A.one.ker ^ n).toModulesι O.1 (ξ n) = t^n)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (hx : A.identityDivisorLeadingCoefficient 2 O ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 2) x = 1)
    (hy : A.identityDivisorLeadingCoefficient 3 O ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 3) y = 1) :
    ∃ z : Γ((pushforward A.hom).obj (A.identityDivisorModule 5),⊤),
      A.identityDivisorBaseOrderMap (show 5 ≤ 6 by omega) z =
        A.identityDivisorBaseProduct 3 3 ⊤ y y -
          A.identityDivisorBaseProduct 2 4 ⊤ x (A.identityDivisorBaseProduct 2 2 ⊤ x x) := by
  let ℓ (n : ℕ) := A.identityDivisorLeadingCoefficient n O
    ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ n)
  have hp (m n : ℕ)
      (s : Γ((pushforward A.hom).obj (A.identityDivisorModule m),⊤))
      (z : Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)) :
      ℓ (m+n) (A.identityDivisorBaseProduct m n ⊤ s z) = ℓ m s * ℓ n z :=
    A.identityDivisorBaseProduct_leadingCoefficient m n O ⟨⊤,isAffineOpen_top S⟩
      le_top hpre t ht (ξ m) (hξ m) (ξ n) (hξ n) (ξ (m+n)) (hξ (m+n))
      (himage m) (himage n) (himage (m+n)) s z
  change ℓ 2 x = 1 at hx
  change ℓ 3 y = 1 at hy
  have hz : ℓ 6 (A.identityDivisorBaseProduct 3 3 ⊤ y y -
      A.identityDivisorBaseProduct 2 4 ⊤ x (A.identityDivisorBaseProduct 2 2 ⊤ x x)) = 0 := by
    rw [_root_.map_sub,hp 3 3,hp 2 4,hp 2 2]
    rw [hx,hy]
    simp
  have hk : LinearMap.ker (ℓ 6) =
      LinearMap.range (A.identityDivisorBaseOrderMap (show 5 ≤ 6 by omega)) :=
    A.identityDivisorLeadingCoefficient_ker 5 O ⟨⊤,isAffineOpen_top S⟩ le_top hpre
      t hI (ξ 5) (hξ 5) (ξ 6) (hξ 6) (himage 5) (himage 6)
  have hmem := LinearMap.mem_ker.mpr hz
  rw [hk] at hmem
  exact hmem

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_degreeSix_difference_in_orderFive
