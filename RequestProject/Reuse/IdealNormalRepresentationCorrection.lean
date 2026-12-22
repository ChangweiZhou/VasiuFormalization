import RequestProject.Reuse.SubmoduleKernelCorrection
import RequestProject.Reuse.SemilinearLinearizationCorrection
import RequestProject.Reuse.IdealNormalMorphismCriterion

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (σ : A →+* A) (l t : Type*) [Fintype l] [Fintype t]
  (N : Type*) [AddCommGroup N] [Module A N]
local notation "P" => ((l → A) × (t → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)

theorem idealNormalRepresentation_exists_correction
    (Ψ : P →ₛₗ[σ] P) (hΨ : Submodule.span A (Set.range Ψ) = ⊤)
    (Q' K : Submodule A N) (D' : Q' →ₛₗ[σ] N) (F' : N →ₛₗ[σ] N)
    (hKD : K ≤ (LinearMap.ker D').map Q'.subtype) (hKF : K ≤ LinearMap.ker F')
    (f0 : P →ₗ[A] N) (fq0 : Q →ₗ[A] Q') (hf0 : ∀ q : Q, (fq0 q : N) = f0 (q : P))
    (hη : ∀ v : P, (idealNormalTargetRepresentation A I σ l t N (D'.comp fq0) (F'.comp f0) - f0.comp Ψ) v ∈ K) :
    ∃ (f : P →ₗ[A] N) (fq : Q →ₗ[A] Q'),
      (∀ q : Q, (fq q : N) = f (q : P)) ∧
      f.comp Ψ = idealNormalTargetRepresentation A I σ l t N (D'.comp fq) (F'.comp f) ∧
      ∀ v : P, f v - f0 v ∈ K := by
  let b := (Pi.basisFun A l).prod (Pi.basisFun A t)
  let η := idealNormalTargetRepresentation A I σ l t N (D'.comp fq0) (F'.comp f0) - f0.comp Ψ
  let δ := semilinearLinearizationCorrection A σ P N b Ψ hΨ η
  have hδ : ∀ v : P, δ v ∈ K := fun v =>
    semilinearLinearizationCorrection_range A σ P N b Ψ hΨ η K hη ⟨v,rfl⟩
  have hKQ : K ≤ Q' := by
    intro x hx
    obtain ⟨z,hz,hzv⟩ := hKD hx
    rw [← hzv]
    exact z.property
  let δq := submoduleKernelCorrection A P N Q Q' K δ hδ hKQ
  refine ⟨f0+δ,fq0+δq,?_,?_,?_⟩
  · exact submoduleKernelCorrection_add_coe A P N Q Q' K δ hδ hKQ f0 fq0 hf0
  · apply LinearMap.ext
    intro v
    change f0 (Ψ v) + δ (Ψ v) =
      D' (fq0 (idealNormalLeftLift A I l t v) + δq (idealNormalLeftLift A I l t v)) +
      F' (f0 (idealNormalRightProjection A l t v) + δ (idealNormalRightProjection A l t v))
    rw [map_add,map_add,submoduleKernelCorrection_divided A σ P N Q Q' K δ hδ hKQ D' hKD,
      submoduleKernelCorrection_frobenius A σ P N K δ hδ F' hKF,add_zero,add_zero,
      semilinearLinearizationCorrection_apply]
    change f0 (Ψ v) + (D' (fq0 (idealNormalLeftLift A I l t v)) +
      F' (f0 (idealNormalRightProjection A l t v)) - f0 (Ψ v)) = _
    abel
  · intro v
    change f0 v + δ v - f0 v ∈ K
    simpa only [add_sub_cancel_left] using! hδ v

end VasiuICM
