-- Native localized quotient bases become bases
-- of ACTUAL basechanged-family H0 quotients through the checked tensor square.
import RequestProject.Vasiu.OriginalDivisorOrderQuotientTensorRank
import RequestProject.Vasiu.FiniteProjectiveLocalBasis
import RequestProject.Vasiu.LocalizedBasisActualScalars
import RequestProject.Vasiu.BasicOpenPullbackScalars
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Preserve an already selected quotient basis on a further actual base
change. This is the ingredient allowing nested neighborhoods for two orders. -/
theorem identityDivisor_order_quotient_basis_baseChange
    {T : Scheme.{u}} (g : T ⟶ S) {m n : ℕ} (h : m ≤ n)
    (hm : PositiveNativeH0Comparison A g m) (hn : PositiveNativeH0Comparison A g n)
    {κ : Type v}
    (b : Module.Basis κ Γ(S,⊤)
      (Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) ⧸
        LinearMap.range (A.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1)))) :
    Nonempty (Module.Basis κ Γ(T,⊤)
      (Γ((pushforward (A.baseChange g).hom).obj
          ((A.baseChange g).identityDivisorModule (n+1)),⊤) ⧸
        LinearMap.range ((A.baseChange g).identityDivisorBaseOrderMap
          (Nat.add_le_add_right h 1)))) := by
  letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  obtain ⟨E⟩ := A.identityDivisor_order_quotient_tensor_equiv g h hm hn
  exact ⟨(b.baseChange Γ(T,⊤)).map E⟩

/-- Principal-neighborhood basis of the ACTUAL H0 filtration quotient of
A.baseChange basicOpenι, with exact Γ(basicOpen,top) scalar coefficients. -/
theorem exists_identityDivisor_order_quotient_basicOpen_basis
    [IsAffine S] {m n : ℕ} (h : m ≤ n)
    [Module.Finite Γ(S,⊤)
      (Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) ⧸
        LinearMap.range (A.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1)))]
    [Module.Projective Γ(S,⊤)
      (Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) ⧸
        LinearMap.range (A.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1)))]
    (s : S) (d : ℕ)
    (hrank : Module.rankAtStalk
      (Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) ⧸
        LinearMap.range (A.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1)))
      (S.toSpecΓ.base s) = d)
    (hcmp : ∀ r : Γ(S,⊤),
      PositiveNativeH0Comparison A (S.basicOpen r).ι m ∧
      PositiveNativeH0Comparison A (S.basicOpen r).ι n) :
    ∃ r : Γ(S,⊤), s ∈ S.basicOpen r ∧
      let B := A.baseChange (S.basicOpen r).ι
      Nonempty (Module.Basis (Fin d) Γ(S.basicOpen r,⊤)
        (Γ((pushforward B.hom).obj (B.identityDivisorModule (n+1)),⊤) ⧸
          LinearMap.range (B.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1)))) := by
  let Q := Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) ⧸
    LinearMap.range (A.identityDivisorBaseOrderMap (Nat.add_le_add_right h 1))
  obtain ⟨r,hr,⟨br⟩⟩ := exists_localized_fin_basis_of_rankAtStalk (S.toSpecΓ.base s) d hrank
  have hs : s ∈ S.basicOpen r := by
    rw [← S.toSpecΓ_preimage_basicOpen r]
    exact hr
  let D := Γ(S.basicOpen r,⊤)
  letI : Algebra Γ(S,⊤) D := ((S.basicOpen r).ι.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  letI : IsLocalization.Away r D := basicOpen_appLE_isLocalization r
  let f : Q →ₗ[Γ(S,⊤)] D ⊗[Γ(S,⊤)] Q := TensorProduct.mk Γ(S,⊤) D Q 1
  letI : IsLocalizedModule (.powers r) f := inferInstance
  let bt : Module.Basis (Fin d) D (D ⊗[Γ(S,⊤)] Q) :=
    basisOverActualLocalization r D f br
  obtain ⟨E⟩ := A.identityDivisor_order_quotient_tensor_equiv (S.basicOpen r).ι h
    (hcmp r).1 (hcmp r).2
  exact ⟨r,hs,⟨bt.map E⟩⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_order_quotient_basicOpen_basis
