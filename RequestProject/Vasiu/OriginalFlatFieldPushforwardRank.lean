import RequestProject.Vasiu.OriginalDivisorFlatPushforwardTop
import RequestProject.Vasiu.OriginalFibrePositiveDivisorRank

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual pushforward tensor rank at flat field-valued base maps.
This joins the actual flat comparison with the original field divisor dimension.
Flatness is essential here: arbitrary residue maps are not covered. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom]

theorem flatField_identityDivisor_pushforward_tensor_finrank
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ S) [Flat g] (n : ℕ) :
    letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) :=
      (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    Module.finrank Γ(Spec (.of K),⊤)
      (Γ(Spec (.of K),⊤) ⊗[Γ(S,⊤)]
        Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤)) = n+1 := by
  letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) :=
    (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  obtain ⟨J,hJ,E,hE⟩ := A.exists_identityDivisor_flat_pushforwardTop_equiv g (n+1)
  exact E.finrank_eq.trans (A.fieldFibre_identityDivisor_positive_finrank g n)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.flatField_identityDivisor_pushforward_tensor_finrank
