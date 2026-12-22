-- Actual field H0 filtration quotient, over the
-- literal structural Γ(Spec K,top), not an identified/replaced coefficient K.
import RequestProject.Vasiu.OriginalDivisorOrderMapInjective
import RequestProject.Vasiu.OriginalPositiveDivisorFieldDimension
import Mathlib.LinearAlgebra.Dimension.RankNullity

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite Module
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules

/-- Native pushforward global-section map, retaining its Γ(S,top) action. -/
def identityDivisorBaseOrderMap {S : Scheme.{u}} (A : AbelianSchemeCore S)
    {m n : ℕ} (h : m ≤ n) :
    Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule m),⊤) →ₗ[Γ(S,⊤)]
    Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n),⊤) :=
  (((Scheme.Modules.pushforward A.hom).map (A.identityDivisorOrderMap h)).val.app (op ⊤)).hom

theorem identityDivisorBaseOrderMap_injective {S : Scheme.{u}}
    (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]
    {m n : ℕ} (h : m ≤ n) : Function.Injective (A.identityDivisorBaseOrderMap h) := by
  exact A.identityDivisorOrderMap_app_injective h ⊤

variable {K : Type u} [Field K]
    (A : AbelianSchemeCore (Spec (.of K))) [SmoothOfRelativeDimension 1 A.hom]

/-- Positive successive pole filtration quotient has its genuine difference
of dimensions. Injectivity is supplied by the original map, not rank counting. -/
theorem identityDivisor_field_order_quotient_finrank {m n : ℕ} (h : m ≤ n) :
    finrank Γ(Spec (.of K),⊤)
      (Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) ⧸
        LinearMap.range (A.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1))) = n-m := by
  letI := (isField_of_isIntegral_of_subsingleton (Spec (.of K))).toField
  obtain ⟨bm⟩ := A.identityPrincipalParts_field_global_basis (m+1)
  obtain ⟨bn⟩ := A.identityPrincipalParts_field_global_basis (n+1)
  letI := Module.Finite.of_basis bm
  letI := Module.Finite.of_basis bn
  letI := A.identityDivisor_finite_sections_of_principalParts (m+1)
    ⟨⊤,isAffineOpen_top (Spec (.of K))⟩
  letI := A.identityDivisor_finite_sections_of_principalParts (n+1)
    ⟨⊤,isAffineOpen_top (Spec (.of K))⟩
  let f := A.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1)
  have hi : Function.Injective f :=
    A.identityDivisorBaseOrderMap_injective (Nat.add_le_add_right h 1)
  have hr : finrank Γ(Spec (.of K),⊤) (LinearMap.range f) = m+1 := by
    rw [LinearMap.finrank_range_of_inj hi]
    exact A.identityDivisor_field_positive_finrank m
  have he := (LinearMap.range f).finrank_quotient_add_finrank
  rw [hr,A.identityDivisor_field_positive_finrank n] at he
  change finrank Γ(Spec (.of K),⊤) (_ ⧸ LinearMap.range f) = n-m
  omega

/-- In particular the quotient from L_(n+1) to L_(n+2) is one-dimensional. -/
theorem identityDivisor_field_adjacent_quotient_finrank (n : ℕ) :
    finrank Γ(Spec (.of K),⊤)
      (Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule (n+1+1)),⊤) ⧸
        LinearMap.range (A.identityDivisorBaseOrderMap
          (Nat.add_le_add_right (Nat.le_succ n) 1))) = 1 := by
  simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel_left] using!
    A.identityDivisor_field_order_quotient_finrank (Nat.le_succ n)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_field_order_quotient_finrank
