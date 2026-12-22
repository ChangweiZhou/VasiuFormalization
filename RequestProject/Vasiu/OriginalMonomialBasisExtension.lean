import RequestProject.Vasiu.PrescribedLeadingBasisExtension
import RequestProject.Vasiu.OriginalNativeLeadingProduct
import RequestProject.Vasiu.OriginalFieldDivisorOrderQuotient

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Module
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Extend the actual order-three basis by the prescribed genuine monomials
x² and xy. The old entries are carried by the original order inclusions. -/
theorem exists_identityDivisor_monomial_bases_four_five
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : (k : ℕ) → Γ((A.one.ker ^ k).toModules,U.1))
    (hξ : ∀ k, IsFrameOn (ξ k) U.1)
    (he : ∀ k, Hom.app (A.one.ker ^ k).toModulesι U.1 (ξ k) = t^k)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (hx : A.identityDivisorLeadingCoefficient 2 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 2) x = 1)
    (hy : A.identityDivisorLeadingCoefficient 3 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 3) y = 1)
    {ι : Type v} (b3 : Basis ι Γ(S,⊤)
      Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤)) :
    ∃ (b4 : Basis (ι ⊕ Fin 1) Γ(S,⊤)
        Γ((pushforward A.hom).obj (A.identityDivisorModule 4),⊤))
      (b5 : Basis ((ι ⊕ Fin 1) ⊕ Fin 1) Γ(S,⊤)
        Γ((pushforward A.hom).obj (A.identityDivisorModule 5),⊤)),
      (∀ j, b4 (Sum.inl j) = A.identityDivisorBaseOrderMap (show 3 ≤ 4 by omega) (b3 j)) ∧
      b4 (Sum.inr 0) = A.identityDivisorBaseProduct 2 2 ⊤ x x ∧
      (∀ j, b5 (Sum.inl j) = A.identityDivisorBaseOrderMap (show 4 ≤ 5 by omega) (b4 j)) ∧
      b5 (Sum.inr 0) = A.identityDivisorBaseProduct 2 3 ⊤ x y := by
  have hxx : A.identityDivisorLeadingCoefficient 4 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 4)
      (A.identityDivisorBaseProduct 2 2 ⊤ x x) = 1 := by
    rw [A.identityDivisorBaseProduct_leadingCoefficient 2 2 U ⟨⊤,isAffineOpen_top S⟩
      le_top hpre t ht (ξ 2) (hξ 2) (ξ 2) (hξ 2) (ξ 4) (hξ 4)
      (he 2) (he 2) (he 4)]
    simp only [hx,mul_one]
  have hxy : A.identityDivisorLeadingCoefficient 5 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 5)
      (A.identityDivisorBaseProduct 2 3 ⊤ x y) = 1 := by
    rw [A.identityDivisorBaseProduct_leadingCoefficient 2 3 U ⟨⊤,isAffineOpen_top S⟩
      le_top hpre t ht (ξ 2) (hξ 2) (ξ 3) (hξ 3) (ξ 5) (hξ 5)
      (he 2) (he 3) (he 5)]
    simp only [hx,hy,mul_one]
  have hk34 : LinearMap.ker
      (A.identityDivisorLeadingCoefficient 4 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 4)) =
      LinearMap.range (A.identityDivisorBaseOrderMap (show 3 ≤ 4 by omega)) :=
    A.identityDivisorLeadingCoefficient_ker 3 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre
      t hI (ξ 3) (hξ 3) (ξ 4) (hξ 4) (he 3) (he 4)
  have hk45 : LinearMap.ker
      (A.identityDivisorLeadingCoefficient 5 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 5)) =
      LinearMap.range (A.identityDivisorBaseOrderMap (show 4 ≤ 5 by omega)) :=
    A.identityDivisorLeadingCoefficient_ker 4 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre
      t hI (ξ 4) (hξ 4) (ξ 5) (hξ 5) (he 4) (he 5)
  obtain ⟨b4,hb4,hb4xx⟩ := exists_basis_extension_of_leading_one
    (A.identityDivisorBaseOrderMap (show 3 ≤ 4 by omega))
    (A.identityDivisorBaseOrderMap_injective _) _ hk34
    (A.identityDivisorBaseProduct 2 2 ⊤ x x) hxx b3
  obtain ⟨b5,hb5,hb5xy⟩ := exists_basis_extension_of_leading_one
    (A.identityDivisorBaseOrderMap (show 4 ≤ 5 by omega))
    (A.identityDivisorBaseOrderMap_injective _) _ hk45
    (A.identityDivisorBaseProduct 2 3 ⊤ x y) hxy b4
  exact ⟨b4,b5,hb4,hb4xx,hb5,hb5xy⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_monomial_bases_four_five
