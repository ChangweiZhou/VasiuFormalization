import RequestProject.Vasiu.OriginalOrderOneTensorUnitReadback

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Normalization by the ACTUAL constant 1 survives arbitrary base change
whenever the already produced native H0 comparison is supplied. In particular,
nested affine-open shrinkings do not require choosing new rank-one generators.
The target need not be noetherian, reduced, or flat over the source. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S T : Scheme.{u}} (A : AbelianSchemeCore S)

theorem identityDivisor_orderOne_constants_bijective_of_baseChange
    (g : T ⟶ S)
    (hA : Function.Bijective (A.identityDivisorBaseConstants 1 ⊤))
    (hc : PositiveNativeH0Comparison A g 0) :
    Function.Bijective ((A.baseChange g).identityDivisorBaseConstants 1 ⊤) := by
  let R := Γ(S,⊤)
  let D := Γ(T,⊤)
  let M := Γ((pushforward A.hom).obj (A.identityDivisorModule 1),⊤)
  letI : Algebra R D := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  let e : R ≃ₗ[R] M := LinearEquiv.ofBijective (A.identityDivisorBaseConstants 1 ⊤) hA
  let F : D ≃ₗ[D] D ⊗[R] M :=
    (TensorProduct.AlgebraTensorModule.rid R D D).symm.trans
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl D D) e)
  have hF (d : D) : F d = d ⊗ₜ[R] (A.identityDivisorBaseConstants 1 ⊤ 1) := by
    rfl
  obtain ⟨E,hE⟩ := A.exists_orderOne_nativeH0Comparison_unit_readback g hc
  have hcomp (d : D) : (F.trans E) d =
      (A.baseChange g).identityDivisorBaseConstants 1 ⊤ d := by
    change E (F d) = _
    rw [hF]
    exact hE d
  have he : (F.trans E : D →
      Γ((pushforward (A.baseChange g).hom).obj
        ((A.baseChange g).identityDivisorModule 1),⊤)) =
      (A.baseChange g).identityDivisorBaseConstants 1 ⊤ := funext hcomp
  rw [← he]
  exact (F.trans E).bijective

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_orderOne_constants_bijective_of_baseChange
