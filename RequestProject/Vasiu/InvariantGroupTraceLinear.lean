import RequestProject.Concrete.FiniteGroupInvariants
import Mathlib.LinearAlgebra.Pi

/-! The finite group sum is a linear map into the ACTUAL invariant ring.
No division by the group order is used. -/
noncomputable section
namespace VasiuICM.FiniteGroupQuotient
variable (O A Γ : Type*) [CommRing O] [CommRing A] [Algebra O A]
  [Group Γ] [Fintype Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

def invariantGroupTrace : A →ₗ[invariantSubalgebra O A Γ] invariantSubalgebra O A Γ where
  toFun a := ⟨∑ γ : Γ, γ • a, by
    intro σ
    simp only [Finset.smul_sum,smul_smul]
    exact Fintype.sum_equiv (Equiv.mulLeft σ)
      (fun γ => (σ * γ) • a) (fun γ => γ • a) (fun _ => rfl)⟩
  map_add' a b := by
    apply Subtype.ext
    simp only [smul_add,Finset.sum_add_distrib,Subalgebra.coe_add]
  map_smul' r a := by
    apply Subtype.ext
    change (∑ γ : Γ, γ • ((r : A) * a)) = (r : A) * ∑ γ : Γ, γ • a
    simp only [smul_mul',smul_coe_invariantSubalgebra,Finset.mul_sum]

@[simp] theorem invariantGroupTrace_coe (a : A) :
    ((invariantGroupTrace O A Γ a : invariantSubalgebra O A Γ) : A) =
      ∑ γ : Γ, γ • a := rfl

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.invariantGroupTrace
