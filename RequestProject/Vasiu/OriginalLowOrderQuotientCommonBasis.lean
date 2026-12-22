-- Both actual low-order quotients acquire
-- bases on ONE product-basic neighborhood of the SAME family.
import RequestProject.Vasiu.LocalizedBasisFurtherScalars
import RequestProject.Vasiu.OriginalDivisorOrderQuotientOpenBasis

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules

/-- Literal native positive H0 quotient; this is only a name for the object
already used in the tensor, projectivity and rank theorems. -/
abbrev identityDivisorPositiveOrderQuotient {S : Scheme.{u}} (A : AbelianSchemeCore S)
    {m n : ℕ} (h : m ≤ n) :=
  Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) ⧸
    LinearMap.range (A.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1))

variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem exists_identityDivisor_lowOrder_quotient_common_basicOpen_basis
    [Module.Finite Γ(S,⊤) (A.identityDivisorPositiveOrderQuotient (Nat.zero_le 1))]
    [Module.Projective Γ(S,⊤) (A.identityDivisorPositiveOrderQuotient (Nat.zero_le 1))]
    [Module.Finite Γ(S,⊤) (A.identityDivisorPositiveOrderQuotient (Nat.le_succ 1))]
    [Module.Projective Γ(S,⊤) (A.identityDivisorPositiveOrderQuotient (Nat.le_succ 1))]
    (s : S)
    (hr12 : Module.rankAtStalk (A.identityDivisorPositiveOrderQuotient (Nat.zero_le 1))
      (S.toSpecΓ.base s) = 1)
    (hr23 : Module.rankAtStalk (A.identityDivisorPositiveOrderQuotient (Nat.le_succ 1))
      (S.toSpecΓ.base s) = 1)
    (hcmp : ∀ r : Γ(S,⊤),
      PositiveNativeH0Comparison A (S.basicOpen r).ι 0 ∧
      PositiveNativeH0Comparison A (S.basicOpen r).ι 1 ∧
      PositiveNativeH0Comparison A (S.basicOpen r).ι 2) :
    ∃ r : Γ(S,⊤), s ∈ S.basicOpen r ∧
      let B := A.baseChange (S.basicOpen r).ι
      Nonempty (Module.Basis (Fin 1) Γ(S.basicOpen r,⊤)
        (B.identityDivisorPositiveOrderQuotient (Nat.zero_le 1))) ∧
      Nonempty (Module.Basis (Fin 1) Γ(S.basicOpen r,⊤)
        (B.identityDivisorPositiveOrderQuotient (Nat.le_succ 1))) := by
  let R := Γ(S,⊤)
  let Q12 := A.identityDivisorPositiveOrderQuotient (Nat.zero_le 1)
  let Q23 := A.identityDivisorPositiveOrderQuotient (Nat.le_succ 1)
  let p := S.toSpecΓ.base s
  obtain ⟨r12,hr12',⟨b12⟩⟩ := exists_localized_fin_basis_of_rankAtStalk p 1 hr12
  obtain ⟨r23,hr23',⟨b23⟩⟩ := exists_localized_fin_basis_of_rankAtStalk p 1 hr23
  let r := r12 * r23
  have hr : r ∉ p.asIdeal := (inferInstance : p.asIdeal.IsPrime).mul_notMem hr12' hr23'
  have hs : s ∈ S.basicOpen r := by
    rw [← S.toSpecΓ_preimage_basicOpen r]
    exact hr
  let D := Γ(S.basicOpen r,⊤)
  letI : Algebra R D := ((S.basicOpen r).ι.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  letI : IsLocalization.Away r D := basicOpen_appLE_isLocalization r
  have hu12 : IsUnit (algebraMap R D r12) :=
    IsLocalization.Away.isUnit_of_dvd r (dvd_mul_right r12 r23)
  have hu23 : IsUnit (algebraMap R D r23) :=
    IsLocalization.Away.isUnit_of_dvd r (dvd_mul_left r23 r12)
  let bt12 : Module.Basis (Fin 1) D (D ⊗[R] Q12) :=
    basisTensorOfAwayBasis r12 D hu12 b12
  let bt23 : Module.Basis (Fin 1) D (D ⊗[R] Q23) :=
    basisTensorOfAwayBasis r23 D hu23 b23
  obtain ⟨E12⟩ := A.identityDivisor_order_quotient_tensor_equiv (S.basicOpen r).ι
    (Nat.zero_le 1) (hcmp r).1 (hcmp r).2.1
  obtain ⟨E23⟩ := A.identityDivisor_order_quotient_tensor_equiv (S.basicOpen r).ι
    (Nat.le_succ 1) (hcmp r).2.1 (hcmp r).2.2
  exact ⟨r,hs,⟨bt12.map E12⟩,⟨bt23.map E23⟩⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_lowOrder_quotient_common_basicOpen_basis
