import RequestProject.Vasiu.OriginalPoleFiniteIndependence
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Fin

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped BigOperators Polynomial
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- The actual two original complement functions have independent polynomial
normal forms p(x)+q(x)y over the full structural ring, including nonreduced
bases. Every monomial is represented by a normalized original pole section. -/
theorem identityComplement_polynomial_normalForm_independent
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : ∀ n : ℕ, Γ((A.one.ker ^ n).toModules,U.1))
    (hξ : ∀ n, IsFrameOn (ξ n) U.1)
    (he : ∀ n, Hom.app (A.one.ker ^ n).toModulesι U.1 (ξ n) = t^n)
    (hconst : Function.Injective (A.identityDivisorBaseConstants 1 ⊤))
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (hx : A.identityDivisorLeadingCoefficient 2 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 2) x = 1)
    (hy : A.identityDivisorLeadingCoefficient 3 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 3) y = 1)
    (p q : Polynomial Γ(S,⊤))
    (hrel : p.eval₂ (A.hom.appLE ⊤ A.identityComplement (by simp)).hom
        (A.identityDivisorOffIdentityCoordinate 2 A.identityComplement (fun _ h => h) x) +
      q.eval₂ (A.hom.appLE ⊤ A.identityComplement (by simp)).hom
        (A.identityDivisorOffIdentityCoordinate 2 A.identityComplement (fun _ h => h) x) *
        A.identityDivisorOffIdentityCoordinate 3 A.identityComplement (fun _ h => h) y = 0) :
    p = 0 ∧ q = 0 := by
  classical
  let ρ := (A.hom.appLE ⊤ A.identityComplement (by simp)).hom
  let X := A.identityDivisorOffIdentityCoordinate 2 A.identityComplement (fun _ h => h) x
  let Y := A.identityDivisorOffIdentityCoordinate 3 A.identityComplement (fun _ h => h) y
  let I := Fin p.natDegree ⊕ Fin (q.natDegree+1)
  let w : I → ℕ := Sum.elim (fun i => 2*(i.val+1)) (fun i => 2*i.val+3)
  let c : I → Γ(S,⊤) := Sum.elim (fun i => p.coeff (i.val+1)) (fun i => q.coeff i.val)
  let m : I → Γ(A.carrier,A.identityComplement) :=
    Sum.elim (fun i => X^(i.val+1)) (fun i => X^i.val*Y)
  have hpos (i : I) : 2 ≤ w i := by
    cases i <;> dsimp only [w,Sum.elim] <;> omega
  have hwinj : Function.Injective w := by
    intro i j hij
    rcases i with i | i <;> rcases j with j | j
    · apply congrArg Sum.inl
      apply Fin.ext
      dsimp only [w,Sum.elim] at hij
      omega
    · dsimp only [w,Sum.elim] at hij
      omega
    · dsimp only [w,Sum.elim] at hij
      omega
    · apply congrArg Sum.inr
      apply Fin.ext
      dsimp only [w,Sum.elim] at hij
      omega
  have hmon (i : I) :
      ∃ z : Γ((pushforward A.hom).obj (A.identityDivisorModule (w i)),⊤),
        A.identityDivisorLeadingCoefficient (w i) U ⟨⊤,isAffineOpen_top S⟩
          le_top hpre (ξ (w i)) z = 1 ∧
        A.identityDivisorOffIdentityCoordinate (w i) A.identityComplement (fun _ h => h) z = m i := by
    rcases i with i | i
    · exact A.exists_normalized_x_power_section U hpre t ht ξ hξ he x hx i.val
    · exact A.exists_normalized_x_power_y_section U hpre t ht ξ hξ he x y hx hy i.val
  choose s hs hscoord using hmon
  have hp : p.eval₂ ρ X = ρ (p.coeff 0) +
      ∑ i : Fin p.natDegree, ρ (p.coeff (i.val+1))*X^(i.val+1) := by
    rw [Polynomial.eval₂_eq_sum_range,Finset.sum_range_succ']
    simp only [pow_zero,mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun i => ρ (p.coeff (i+1))*X^(i+1))]
    exact add_comm _ _
  have hq : q.eval₂ ρ X * Y =
      ∑ i : Fin (q.natDegree+1), ρ (q.coeff i.val)*(X^i.val*Y) := by
    rw [Polynomial.eval₂_eq_sum_range,Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun i => ρ (q.coeff i)*(X^i*Y))]
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_assoc _ _ _
  have hsum : ρ (p.coeff 0) + ∑ i : I, ρ (c i) *
      A.identityDivisorOffIdentityCoordinate (w i) A.identityComplement (fun _ h => h) (s i) = 0 := by
    simp_rw [hscoord]
    rw [Fintype.sum_sum_type]
    change ρ (p.coeff 0) +
      ((∑ i : Fin p.natDegree, ρ (p.coeff (i.val+1))*X^(i.val+1)) +
        ∑ i : Fin (q.natDegree+1), ρ (q.coeff i.val)*(X^i.val*Y)) = 0
    rw [← add_assoc,← hp,← hq]
    exact hrel
  obtain ⟨ha,hc⟩ := A.identityComplement_finite_distinct_poles_independent
    U hpre t ht hI ξ hξ he hconst w hpos hwinj s hs (p.coeff 0) c hsum
  constructor
  · apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_zero]
    by_cases hn : n = 0
    · subst n
      exact ha
    by_cases hnd : n ≤ p.natDegree
    · have hi : n-1 < p.natDegree := by omega
      have hh := hc (Sum.inl (⟨n-1,hi⟩ : Fin p.natDegree))
      change p.coeff (n-1+1) = 0 at hh
      simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using! hh
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_zero]
    by_cases hn : n < q.natDegree+1
    · exact hc (Sum.inr (⟨n,hn⟩ : Fin (q.natDegree+1)))
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityComplement_polynomial_normalForm_independent
