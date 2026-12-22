import RequestProject.Vasiu.SurjectiveInvariantTorsorTraceCoordinates
import RequestProject.Vasiu.InvariantGroupTraceLinear
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Span.Basic

/-! CONDITIONAL canonical-surjectivity ⇒ projectivity over actual invariants.
The finite free retract is constructed from actual trace coordinates. No
flatness, inverse group order, or canonical tensor injectivity is assumed. -/
noncomputable section
namespace VasiuICM.FiniteGroupQuotient
variable (O A Γ : Type*) [CommRing O] [CommRing A] [Algebra O A]
  [Group Γ] [Fintype Γ] [MulSemiringAction Γ A] [SMulCommClass Γ O A]

theorem projective_of_surjective_invariant_torsorMap
    (hs : Function.Surjective (torsorMap (invariantSubalgebra O A Γ) A Γ)) :
    Module.Projective (invariantSubalgebra O A Γ) A := by
  classical
  obtain ⟨n,x,y,hd⟩ := surjective_invariant_torsorMap_exists_delta O A Γ hs
  let i : A →ₗ[invariantSubalgebra O A Γ] (Fin n → invariantSubalgebra O A Γ) :=
    LinearMap.pi (fun k => (invariantGroupTrace O A Γ).comp
      (LinearMap.mulLeft (invariantSubalgebra O A Γ) (y k)))
  let s : (Fin n → invariantSubalgebra O A Γ) →ₗ[invariantSubalgebra O A Γ] A :=
    ∑ k, (LinearMap.toSpanSingleton (invariantSubalgebra O A Γ) A (x k)).comp
      (LinearMap.proj k)
  apply Module.Projective.of_split i s
  ext a
  simp only [s,i,LinearMap.comp_apply,LinearMap.sum_apply,
    LinearMap.toSpanSingleton_apply,LinearMap.proj_apply,LinearMap.pi_apply,
    LinearMap.mulLeft_apply,LinearMap.id_apply]
  change (∑ k, ((invariantGroupTrace O A Γ (y k * a) :
    invariantSubalgebra O A Γ) : A) * x k) = a
  simp only [invariantGroupTrace_coe]
  simpa only [mul_comm] using!
    invariant_delta_trace_reconstruction (A := A) (Γ := Γ) n x y hd a

end VasiuICM.FiniteGroupQuotient
#print axioms VasiuICM.FiniteGroupQuotient.projective_of_surjective_invariant_torsorMap
