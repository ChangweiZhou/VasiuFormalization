import RequestProject.Vasiu.SurjectiveInvariantTorsorTraceCoordinates
import RequestProject.Vasiu.InvariantGroupTraceLinear

/-! CONDITIONAL actual canonical tensor surjectivity also forces injectivity.
The proof reconstructs every tensor from its action components using the
produced trace coordinates; no faithfully-flatness or torsor hypothesis is
used in this injectivity argument. -/
noncomputable section
open TensorProduct
namespace VasiuICM.FiniteGroupQuotient
variable (O A Γ : Type*) [CommRing O] [CommRing A] [Algebra O A]
  [Group Γ] [Fintype Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]
local instance traceTensorDecidableEq : DecidableEq Γ := Classical.decEq _

theorem invariant_delta_tensor_reconstruction
    (n : ℕ) (x y : Fin n → A)
    (hd : ∀ γ : Γ, ∑ k, x k * (γ • y k) = if γ = 1 then 1 else 0)
    (z : A ⊗[invariantSubalgebra O A Γ] A) :
    ∑ k, (∑ γ : Γ, torsorMap (invariantSubalgebra O A Γ) A Γ z γ * (γ • y k))
      ⊗ₜ[invariantSubalgebra O A Γ] x k = z := by
  classical
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [torsorMap_tmul]
    have hh (k : Fin n) :
        (∑ γ : Γ, (a * (γ • b)) * (γ • y k)) =
          ((invariantGroupTrace O A Γ (y k * b) : invariantSubalgebra O A Γ) : A) * a := by
      simp only [invariantGroupTrace_coe,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro γ hγ
      rw [smul_mul']
      ring
    simp_rw [hh]
    change (∑ k, ((invariantGroupTrace O A Γ (y k * b)) • a)
      ⊗ₜ[invariantSubalgebra O A Γ] x k) = a ⊗ₜ[invariantSubalgebra O A Γ] b
    simp_rw [smul_tmul,← tmul_sum]
    congr 1
    change (∑ k, ((invariantGroupTrace O A Γ (y k * b) :
      invariantSubalgebra O A Γ) : A) * x k) = b
    simp only [invariantGroupTrace_coe]
    simpa only [mul_comm] using!
      invariant_delta_trace_reconstruction (A := A) (Γ := Γ) n x y hd b
  | add z w hz hw =>
    simpa only [map_add,Pi.add_apply,add_mul,Finset.sum_add_distrib,add_tmul,hz,hw]

theorem injective_of_surjective_invariant_torsorMap
    (hs : Function.Surjective (torsorMap (invariantSubalgebra O A Γ) A Γ)) :
    Function.Injective (torsorMap (invariantSubalgebra O A Γ) A Γ) := by
  obtain ⟨n,x,y,hd⟩ := surjective_invariant_torsorMap_exists_delta O A Γ hs
  intro z w h
  rw [← invariant_delta_tensor_reconstruction O A Γ n x y hd z,
    ← invariant_delta_tensor_reconstruction O A Γ n x y hd w,h]

theorem bijective_of_surjective_invariant_torsorMap
    (hs : Function.Surjective (torsorMap (invariantSubalgebra O A Γ) A Γ)) :
    Function.Bijective (torsorMap (invariantSubalgebra O A Γ) A Γ) :=
  ⟨injective_of_surjective_invariant_torsorMap O A Γ hs,hs⟩

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.invariant_delta_tensor_reconstruction
#print axioms VasiuICM.FiniteGroupQuotient.bijective_of_surjective_invariant_torsorMap
