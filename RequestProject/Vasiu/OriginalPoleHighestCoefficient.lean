import RequestProject.Vasiu.OriginalNormalizedPoleMonomials
import RequestProject.Vasiu.OriginalIdentityComplementGeneration
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Native complement coordinate as a linear map, installing only the
actual appLE algebra on the function ring of the complement. -/
def identityComplementCoordinateLinear (n : ℕ) :
    letI := A.identityComplementCoefficientAlgebra
    Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤) →ₗ[Γ(S,⊤)]
      Γ(A.carrier,A.identityComplement) := by
  letI := A.identityComplementCoefficientAlgebra
  exact
    { toFun := A.identityDivisorOffIdentityCoordinate n A.identityComplement (fun _ h => h)
      map_add' := A.identityDivisorOffIdentityCoordinate_add n A.identityComplement (fun _ h => h)
      map_smul' := fun a s => by
        simpa only [Algebra.smul_def,RingHom.algebraMap_toAlgebra] using!
          A.identityDivisorOffIdentityCoordinate_smul n A.identityComplement (fun _ h => h) a s }

/-- A finite relation of actual pole sections cannot have a nonzero
coefficient at its unique highest normalized pole order. Constants are
correctly placed in order ONE, whose higher leading coefficients vanish. -/
theorem identityComplement_highest_coefficient_zero
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : ∀ n : ℕ, Γ((A.one.ker ^ n).toModules,U.1))
    (hξ : ∀ n, IsFrameOn (ξ n) U.1)
    (he : ∀ n, Hom.app (A.one.ker ^ n).toModulesι U.1 (ξ n) = t^n)
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (w : ι → ℕ) (hw : ∀ i, w i ≤ k+2)
    (s : ∀ i, Γ((pushforward A.hom).obj (A.identityDivisorModule (w i)),⊤))
    (j : ι) (hother : ∀ i, i ≠ j → w i ≤ k+1)
    (hhigh : A.identityDivisorLeadingCoefficient (k+2) U ⟨⊤,isAffineOpen_top S⟩
      le_top hpre (ξ (k+2)) (A.identityDivisorBaseOrderMap (hw j) (s j)) = 1)
    (a : Γ(S,⊤)) (c : ι → Γ(S,⊤))
    (hrel : (A.hom.appLE ⊤ A.identityComplement (by simp)).hom a +
      ∑ i, (A.hom.appLE ⊤ A.identityComplement (by simp)).hom (c i) *
        A.identityDivisorOffIdentityCoordinate (w i) A.identityComplement (fun _ h => h) (s i) = 0) :
    c j = 0 := by
  letI := A.identityComplementCoefficientAlgebra
  let z := A.identityDivisorBaseOrderMap (show 1 ≤ k+2 by omega)
      (A.identityDivisorBaseConstants 1 ⊤ a) +
    ∑ i, c i • A.identityDivisorBaseOrderMap (hw i) (s i)
  let q := A.identityComplementCoordinateLinear (k+2)
  have hqz : q z = 0 := by
    dsimp only [z]
    rw [map_add,map_sum]
    simp only [_root_.map_smul]
    change A.identityDivisorOffIdentityCoordinate (k+2) A.identityComplement (fun _ h => h)
      (A.identityDivisorBaseOrderMap _ (A.identityDivisorBaseConstants 1 ⊤ a)) +
      ∑ i, c i • A.identityDivisorOffIdentityCoordinate (k+2) A.identityComplement (fun _ h => h)
        (A.identityDivisorBaseOrderMap (hw i) (s i)) = 0
    simp only [A.identityDivisorOffIdentityCoordinate_order,
      A.identityDivisorOffIdentityCoordinate_constants,Algebra.smul_def,RingHom.algebraMap_toAlgebra]
    exact hrel
  have hz : z = 0 := by
    apply A.identityComplement_coordinate_injective U hpre t ht hI (k+2) (ξ (k+2)) (hξ (k+2))
    exact hqz.trans (map_zero q).symm
  let ℓ := A.identityDivisorLeadingCoefficient (k+2) U ⟨⊤,isAffineOpen_top S⟩
    le_top hpre (ξ (k+2))
  have hlower : ℓ (A.identityDivisorBaseOrderMap (show 1 ≤ k+2 by omega)
      (A.identityDivisorBaseConstants 1 ⊤ a)) = 0 :=
    A.identityDivisorLeadingCoefficient_lower_order_zero U hpre t hI ξ hξ he
      (show 1 ≤ k+1 by omega) (A.identityDivisorBaseConstants 1 ⊤ a)
  have hotherzero (i : ι) (hi : i ≠ j) :
      ℓ (A.identityDivisorBaseOrderMap (hw i) (s i)) = 0 :=
    A.identityDivisorLeadingCoefficient_lower_order_zero U hpre t hI ξ hξ he (hother i hi) (s i)
  have hh := congrArg ℓ hz
  dsimp only [z] at hh
  rw [map_add,map_sum,hlower,zero_add,map_zero] at hh
  simp only [_root_.map_smul,smul_eq_mul] at hh
  have hsum : (∑ i, c i * ℓ (A.identityDivisorBaseOrderMap (hw i) (s i))) = c j := by
    rw [Finset.sum_eq_single j]
    · rw [hhigh,mul_one]
    · intro i hi hij
      rw [hotherzero i hij,mul_zero]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  exact hsum.symm.trans hh

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityComplement_highest_coefficient_zero
