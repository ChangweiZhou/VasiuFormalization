import RequestProject.Vasiu.OriginalDivisorBaseOrderTensorSquare
import RequestProject.Vasiu.TensorCokernelDifferentialSquare
import RequestProject.Vasiu.AffineCoefficientTensorFinrank

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM

/-- Right-exact quotient comparison from the SAME degreewise square. -/
theorem exists_tensor_cokernel_equiv_of_square
    {R D C0 C1 K0 K1 : Type u} [CommRing R] [CommRing D] [Algebra R D]
    [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    [AddCommGroup K0] [Module D K0] [AddCommGroup K1] [Module D K1]
    (δ : C0 →ₗ[R] C1) (δ' : K0 →ₗ[D] K1)
    (E0 : D ⊗[R] C0 ≃ₗ[D] K0) (E1 : D ⊗[R] C1 ≃ₗ[D] K1)
    (h : ∀ x, E1 (δ.baseChange D x) = δ' (E0 x)) :
    Nonempty (D ⊗[R] (C1 ⧸ LinearMap.range δ) ≃ₗ[D]
      (K1 ⧸ LinearMap.range δ')) := by
  have hs : E1.toLinearMap.comp (δ.baseChange D) = δ'.comp E0.toLinearMap :=
    LinearMap.ext h
  obtain ⟨EQ, _, _⟩ := exists_tensor_cokernel_differential_square
    δ (0 : C1 →ₗ[R] C1) δ' (0 : K1 →ₗ[D] K1)
    (0 : (C1 ⧸ LinearMap.range δ) →ₗ[R] C1)
    (0 : (K1 ⧸ LinearMap.range δ') →ₗ[D] K1)
    (by simp) (by simp) E0 E1 E1 hs (by simp)
  exact ⟨EQ⟩

namespace AbelianSchemeCore
open Scheme.Modules
variable {S T : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem identityDivisor_order_quotient_tensor_equiv
    (g : T ⟶ S) {m n : ℕ} (h : m ≤ n)
    (hm : PositiveNativeH0Comparison A g m)
    (hn : PositiveNativeH0Comparison A g n) :
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    Nonempty (Γ(T,⊤) ⊗[Γ(S,⊤)]
      (Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) ⧸
        LinearMap.range (A.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1)))
      ≃ₗ[Γ(T,⊤)]
      (Γ((pushforward (A.baseChange g).hom).obj
          ((A.baseChange g).identityDivisorModule (n+1)),⊤) ⧸
        LinearMap.range ((A.baseChange g).identityDivisorBaseOrderMap
          (Nat.add_le_add_right h 1)))) := by
  letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  obtain ⟨Em,En,hs⟩ := A.exists_identityDivisorBaseOrderMap_tensor_square g h hm hn
  exact exists_tensor_cokernel_equiv_of_square
    (A.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1))
    ((A.baseChange g).identityDivisorBaseOrderMap (Nat.add_le_add_right h 1)) Em En hs

/-- Actual field-fibre quotient rank over its literal structural field. -/
theorem identityDivisor_field_order_quotient_tensor_finrank
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ S)
    {m n : ℕ} (h : m ≤ n)
    (hm : PositiveNativeH0Comparison A g m)
    (hn : PositiveNativeH0Comparison A g n) :
    letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) :=
      (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    Module.finrank Γ(Spec (.of K),⊤)
      (Γ(Spec (.of K),⊤) ⊗[Γ(S,⊤)]
        (Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) ⧸
          LinearMap.range (A.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1)))) =
      n-m := by
  letI := (isField_of_isIntegral_of_subsingleton (Spec (.of K))).toField
  let B := A.baseChange g
  letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) :=
    (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom g)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom g inferInstance
  obtain ⟨E⟩ := A.identityDivisor_order_quotient_tensor_equiv g h hm hn
  exact E.finrank_eq.trans (B.identityDivisor_field_order_quotient_finrank h)

/-- Rank at the native stalk, with the exact residue-field coefficient map.
Finite/flat quotient data may be supplied by the separately produced
projectivity theorem; no rank hypothesis is assumed. -/
theorem identityDivisor_order_quotient_rankAtStalk
    [IsAffine S] {m n : ℕ} (h : m ≤ n)
    [Module.Finite Γ(S,⊤)
      (Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) ⧸
        LinearMap.range (A.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1)))]
    [Module.Flat Γ(S,⊤)
      (Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) ⧸
        LinearMap.range (A.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1)))]
    (p : PrimeSpectrum Γ(S,⊤))
    (hm : PositiveNativeH0Comparison A
      (affineCoefficientSpecMap S (CommRingCat.ofHom
        (algebraMap Γ(S,⊤) p.asIdeal.ResidueField))) m)
    (hn : PositiveNativeH0Comparison A
      (affineCoefficientSpecMap S (CommRingCat.ofHom
        (algebraMap Γ(S,⊤) p.asIdeal.ResidueField))) n) :
    Module.rankAtStalk
      (Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) ⧸
        LinearMap.range (A.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1))) p =
      n-m := by
  let Q := Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) ⧸
    LinearMap.range (A.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1))
  let g := affineCoefficientSpecMap S (CommRingCat.ofHom
    (algebraMap Γ(S,⊤) p.asIdeal.ResidueField))
  exact (rankAtStalk_eq_actual_spec_tensor_finrank S Q p).trans
    (A.identityDivisor_field_order_quotient_tensor_finrank g h hm hn)

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_order_quotient_tensor_equiv
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_order_quotient_rankAtStalk
