import RequestProject.Vasiu.OriginalNativeLeadingProduct
import RequestProject.Vasiu.OriginalFilteredRelationExpansion
import RequestProject.Vasiu.OriginalComplementCoordinateInjective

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
variable (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : ∀ n : ℕ, Γ((A.one.ker ^ n).toModules,U.1))
    (hξ : ∀ n, IsFrameOn (ξ n) U.1)
    (he : ∀ n, Hom.app (A.one.ker ^ n).toModulesι U.1 (ξ n) = t^n)

include t hI hξ he in
/-- Every STRICTLY lower actual pole order has zero leading coefficient,
not just the immediately preceding one. -/
theorem identityDivisorLeadingCoefficient_lower_order_zero {m n : ℕ} (h : m ≤ n)
    (s : Γ((pushforward A.hom).obj (A.identityDivisorModule m),⊤)) :
    A.identityDivisorLeadingCoefficient (n+1) U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ (n+1))
      (A.identityDivisorBaseOrderMap (h.trans (Nat.le_succ n)) s) = 0 := by
  have hk := A.identityDivisorLeadingCoefficient_ker n U ⟨⊤,isAffineOpen_top S⟩
    le_top hpre t hI (ξ n) (hξ n) (ξ (n+1)) (hξ (n+1)) (he n) (he (n+1))
  change A.identityDivisorBaseOrderMap (h.trans (Nat.le_succ n)) s ∈ LinearMap.ker _
  rw [hk]
  refine ⟨A.identityDivisorBaseOrderMap h s,?_⟩
  exact A.identityDivisorBaseOrderMap_apply_trans h (Nat.le_succ n) s

variable
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (hx : A.identityDivisorLeadingCoefficient 2 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 2) x = 1)
    (hy : A.identityDivisorLeadingCoefficient 3 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 3) y = 1)

include t ht hξ he hx in
/-- Every positive power of the SAME x is represented at its exact even pole
order with leading coefficient one and literal complement coordinate. -/
theorem exists_normalized_x_power_section (k : ℕ) :
    ∃ z : Γ((pushforward A.hom).obj (A.identityDivisorModule (2*(k+1))),⊤),
      A.identityDivisorLeadingCoefficient (2*(k+1)) U ⟨⊤,isAffineOpen_top S⟩
        le_top hpre (ξ (2*(k+1))) z = 1 ∧
      A.identityDivisorOffIdentityCoordinate (2*(k+1)) A.identityComplement (fun _ h => h) z =
        (A.identityDivisorOffIdentityCoordinate 2 A.identityComplement (fun _ h => h) x)^(k+1) := by
  induction k with
  | zero =>
    exact ⟨x,hx,by simp only [Nat.zero_add,pow_one]⟩
  | succ k ih =>
    obtain ⟨z,hz,hcoord⟩ := ih
    have hn : 2*(k+1+1) = 2 + 2*(k+1) := by omega
    change ∃ z : Γ((pushforward A.hom).obj (A.identityDivisorModule (2*(k+1+1))),⊤), _
    rw [hn]
    refine ⟨A.identityDivisorBaseProduct 2 (2*(k+1)) ⊤ x z,?_,?_⟩
    · rw [A.identityDivisorBaseProduct_leadingCoefficient 2 (2*(k+1)) U
        ⟨⊤,isAffineOpen_top S⟩ le_top hpre t ht
        (ξ 2) (hξ 2) (ξ (2*(k+1))) (hξ (2*(k+1)))
        (ξ (2+2*(k+1))) (hξ (2+2*(k+1))) (he 2) (he (2*(k+1))) (he (2+2*(k+1))),hx,hz,one_mul]
    · rw [A.identityDivisorOffIdentityCoordinate_product,hcoord]
      exact (pow_succ' _ (k+1)).symm

include t ht hξ he hx hy in
/-- Every SAME x^k*y has exact odd pole order 2k+3, leading coefficient one,
and literal complement coordinate; no global graded associativity is assumed. -/
theorem exists_normalized_x_power_y_section (k : ℕ) :
    ∃ z : Γ((pushforward A.hom).obj (A.identityDivisorModule (2*k+3)),⊤),
      A.identityDivisorLeadingCoefficient (2*k+3) U ⟨⊤,isAffineOpen_top S⟩
        le_top hpre (ξ (2*k+3)) z = 1 ∧
      A.identityDivisorOffIdentityCoordinate (2*k+3) A.identityComplement (fun _ h => h) z =
        (A.identityDivisorOffIdentityCoordinate 2 A.identityComplement (fun _ h => h) x)^k *
          A.identityDivisorOffIdentityCoordinate 3 A.identityComplement (fun _ h => h) y := by
  induction k with
  | zero =>
    exact ⟨y,hy,by simp only [Nat.mul_zero,Nat.zero_add,pow_zero,one_mul]⟩
  | succ k ih =>
    obtain ⟨z,hz,hcoord⟩ := ih
    have hn : 2*(k+1)+3 = 2 + (2*k+3) := by omega
    change ∃ z : Γ((pushforward A.hom).obj (A.identityDivisorModule (2*(k+1)+3)),⊤), _
    rw [hn]
    refine ⟨A.identityDivisorBaseProduct 2 (2*k+3) ⊤ x z,?_,?_⟩
    · rw [A.identityDivisorBaseProduct_leadingCoefficient 2 (2*k+3) U
        ⟨⊤,isAffineOpen_top S⟩ le_top hpre t ht
        (ξ 2) (hξ 2) (ξ (2*k+3)) (hξ (2*k+3))
        (ξ (2+(2*k+3))) (hξ (2+(2*k+3))) (he 2) (he (2*k+3)) (he (2+(2*k+3))),hx,hz,one_mul]
    · rw [A.identityDivisorOffIdentityCoordinate_product,hcoord,pow_succ']
      exact (mul_assoc _ _ _).symm

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorLeadingCoefficient_lower_order_zero
#print axioms VasiuICM.AbelianSchemeCore.exists_normalized_x_power_section
#print axioms VasiuICM.AbelianSchemeCore.exists_normalized_x_power_y_section
