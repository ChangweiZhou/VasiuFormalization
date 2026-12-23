import RequestProject.Vasiu.ComaximalComponentRingMapsSurjective
import RequestProject.Concrete.FiniteGroupQuotientTorsor
import Mathlib.RingTheory.TensorProduct.Maps

/-! Pairwise comaximal kernels of the ACTUAL ground-relative action
components imply surjectivity of the canonical tensor map over ACTUAL
invariants. The ground-relative map factors through the literal scalar
quotient of tensor products; no invariant quotient/torsor is assumed. -/
noncomputable section
open TensorProduct
namespace VasiuICM.FiniteGroupQuotient
variable (O A Γ : Type*) [CommRing O] [CommRing A] [Algebra O A]
  [Group Γ] [Finite Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

def groundActionComponent (γ : Γ) : A ⊗[O] A →+* A :=
  (Pi.evalRingHom (fun _ : Γ => A) γ).comp (torsorMap O A Γ).toRingHom

@[simp] theorem groundActionComponent_tmul (γ : Γ) (a b : A) :
    groundActionComponent O A Γ γ (a ⊗ₜ[O] b) = a * (γ • b) := rfl

theorem groundActionComponent_surjective (γ : Γ) :
    Function.Surjective (groundActionComponent O A Γ γ) := by
  intro a
  exact ⟨a ⊗ₜ[O] 1,by simp⟩

theorem invariant_torsorMap_surjective_of_ground_comaximal
    (hcop : Pairwise (fun γ δ =>
      IsCoprime (RingHom.ker (groundActionComponent O A Γ γ))
        (RingHom.ker (groundActionComponent O A Γ δ)))) :
    Function.Surjective (torsorMap (invariantSubalgebra O A Γ) A Γ) := by
  have hs := VasiuICM.ringMaps_pi_surjective_of_comaximal_kernels
    (groundActionComponent O A Γ) (groundActionComponent_surjective O A Γ) hcop
  let q := Algebra.TensorProduct.mapOfCompatibleSMul (invariantSubalgebra O A Γ) O O A A
  have hq (z : A ⊗[O] A) :
      torsorMap (invariantSubalgebra O A Γ) A Γ (q z) = torsorMap O A Γ z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b => rfl
    | add x y hx hy => simp only [map_add,hx,hy]
  intro a
  obtain ⟨z,hz⟩ := hs a
  refine ⟨q z,?_⟩
  rw [hq]
  exact hz

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.groundActionComponent_surjective
#print axioms VasiuICM.FiniteGroupQuotient.invariant_torsorMap_surjective_of_ground_comaximal
