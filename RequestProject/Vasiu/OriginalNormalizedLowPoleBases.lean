import RequestProject.Vasiu.PrescribedLeadingBasisExtension
import RequestProject.Vasiu.OriginalCompatibleLowPoleBases
import RequestProject.Vasiu.OriginalDivisorNativeLeadingCoefficient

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

/-- Actual prescribed normalized sections give literal compatible bases 1,x
and 1,x,y. No unspecified lift of a quotient basis is substituted for x or y. -/
theorem exists_identityDivisor_normalized_lowPole_bases
    (hconst : Function.Bijective (A.identityDivisorBaseConstants 1 ⊤))
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (t : Γ(A.carrier,U.1)) (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ1 : Γ((A.one.ker ^ (1 : ℕ)).toModules,U.1)) (h1 : IsFrameOn ξ1 U.1)
    (ξ2 : Γ((A.one.ker ^ (2 : ℕ)).toModules,U.1)) (h2 : IsFrameOn ξ2 U.1)
    (ξ3 : Γ((A.one.ker ^ (3 : ℕ)).toModules,U.1)) (h3 : IsFrameOn ξ3 U.1)
    (he1 : Hom.app (A.one.ker ^ (1 : ℕ)).toModulesι U.1 ξ1 = t^1)
    (he2 : Hom.app (A.one.ker ^ (2 : ℕ)).toModulesι U.1 ξ2 = t^2)
    (he3 : Hom.app (A.one.ker ^ (3 : ℕ)).toModulesι U.1 ξ3 = t^3)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (hx : A.identityDivisorLeadingCoefficient 2 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre ξ2 x = 1)
    (hy : A.identityDivisorLeadingCoefficient 3 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre ξ3 y = 1) :
    ∃ (b2 : Basis (Fin 1 ⊕ Fin 1) Γ(S,⊤)
        Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
      (b3 : Basis ((Fin 1 ⊕ Fin 1) ⊕ Fin 1) Γ(S,⊤)
        Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤)),
      b2 (Sum.inl 0) = A.identityDivisorBaseConstants 2 ⊤ 1 ∧
      b2 (Sum.inr 0) = x ∧
      b3 (Sum.inl (Sum.inl 0)) = A.identityDivisorBaseConstants 3 ⊤ 1 ∧
      b3 (Sum.inl (Sum.inr 0)) =
        A.identityDivisorBaseOrderMap (show 2 ≤ 3 by omega) x ∧
      b3 (Sum.inr 0) = y := by
  let e1 := LinearEquiv.ofBijective (A.identityDivisorBaseConstants 1 ⊤) hconst
  let b1 : Basis (Fin 1) Γ(S,⊤)
      Γ((pushforward A.hom).obj (A.identityDivisorModule 1),⊤) :=
    (Basis.singleton (Fin 1) Γ(S,⊤)).map e1
  have hb1 : b1 0 = A.identityDivisorBaseConstants 1 ⊤ 1 := by
    simp only [b1,Basis.map_apply,Basis.singleton_apply]
    rfl
  have hk12 : LinearMap.ker
      (A.identityDivisorLeadingCoefficient 2 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre ξ2) =
      LinearMap.range (A.identityDivisorBaseOrderMap (show 1 ≤ 2 by omega)) :=
    A.identityDivisorLeadingCoefficient_ker 1 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre
      t hI ξ1 h1 ξ2 h2 he1 he2
  have hk23 : LinearMap.ker
      (A.identityDivisorLeadingCoefficient 3 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre ξ3) =
      LinearMap.range (A.identityDivisorBaseOrderMap (show 2 ≤ 3 by omega)) :=
    A.identityDivisorLeadingCoefficient_ker 2 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre
      t hI ξ2 h2 ξ3 h3 he2 he3
  obtain ⟨b2,hb2,hb2x⟩ := exists_basis_extension_of_leading_one
    (A.identityDivisorBaseOrderMap (show 1 ≤ 2 by omega))
    (A.identityDivisorBaseOrderMap_injective _) _ hk12 x hx b1
  obtain ⟨b3,hb3,hb3y⟩ := exists_basis_extension_of_leading_one
    (A.identityDivisorBaseOrderMap (show 2 ≤ 3 by omega))
    (A.identityDivisorBaseOrderMap_injective _) _ hk23 y hy b2
  have hb2one : b2 (Sum.inl 0) = A.identityDivisorBaseConstants 2 ⊤ 1 := by
    rw [hb2,hb1]
    exact LinearMap.congr_fun (A.identityDivisorBaseOrderMap_comp_constants
      (show 1 ≤ 2 by omega)) 1
  refine ⟨b2,b3,hb2one,hb2x,?_,?_,hb3y⟩
  · rw [hb3,hb2one]
    exact LinearMap.congr_fun (A.identityDivisorBaseOrderMap_comp_constants
      (show 2 ≤ 3 by omega)) 1
  · rw [hb3,hb2x]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_normalized_lowPole_bases
