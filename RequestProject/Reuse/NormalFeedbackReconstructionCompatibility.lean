import RequestProject.Reuse.SemilinearLinearizationCorrection
import RequestProject.Reuse.IdealNormalTargetRepresentation
import Mathlib.Tactic.Abel

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (σ : A →+* A)
  (M N : Type*) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  {ι : Type*} [Finite ι] (b : Module.Basis ι A M)
  (Ψ : M →ₛₗ[σ] M) (hΨ : Submodule.span A (Set.range Ψ) = ⊤)

/-- Evaluate an all-input linear correction equation on Psi, using the existing correction map. -/
theorem semilinearCorrection_reconstruction_comp
    (φ η : M →ₛₗ[σ] N) (δ : M →ₗ[A] N)
    (hδ : δ - semilinearLinearizationCorrection A σ M N b Ψ hΨ φ =
      semilinearLinearizationCorrection A σ M N b Ψ hΨ η) :
    δ.comp Ψ - φ = η := by
  apply LinearMap.ext
  intro v
  have he := congrArg (fun f : M →ₗ[A] N => f (Ψ v)) hδ
  change δ (Ψ v) - semilinearLinearizationCorrection A σ M N b Ψ hΨ φ (Ψ v) =
    semilinearLinearizationCorrection A σ M N b Ψ hΨ η (Ψ v) at he
  rw [semilinearLinearizationCorrection_apply, semilinearLinearizationCorrection_apply] at he
  exact he

section Normal
variable (I : Ideal A) (l t : Type*)
local notation "P" => ((l → A) × (t → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)

/-- Add a compatible correction to the original ambient and Q maps.
No annihilation, generation or window-equivalence assumption is used. -/
theorem idealNormalFeedback_add_representation
    (Ψ0 : P →ₛₗ[σ] P) (Q' : Submodule A N)
    (D' : Q' →ₛₗ[σ] N) (F' : N →ₛₗ[σ] N)
    (f0 δ : P →ₗ[A] N) (fq0 δq : Q →ₗ[A] Q')
    (hf0 : ∀ q : Q, (fq0 q : N) = f0 (q:P))
    (hδq : ∀ q : Q, (δq q : N) = δ (q:P))
    (hcor : δ.comp Ψ0 -
        idealNormalTargetRepresentation A I σ l t N (D'.comp δq) (F'.comp δ) =
      idealNormalTargetRepresentation A I σ l t N (D'.comp fq0) (F'.comp f0) - f0.comp Ψ0) :
    (∀ q : Q, ((fq0+δq) q : N) = (f0+δ) (q:P)) ∧
      (f0+δ).comp Ψ0 =
        idealNormalTargetRepresentation A I σ l t N (D'.comp (fq0+δq)) (F'.comp (f0+δ)) := by
  constructor
  · intro q
    change (fq0 q : N) + (δq q : N) = f0 (q:P) + δ (q:P)
    rw [hf0, hδq]
  · apply LinearMap.ext
    intro v
    have he := congrArg (fun f : P →ₛₗ[σ] N => f v) hcor
    change δ (Ψ0 v) -
        (D' (δq (idealNormalLeftLift A I l t v)) + F' (δ (idealNormalRightProjection A l t v))) =
      (D' (fq0 (idealNormalLeftLift A I l t v)) + F' (f0 (idealNormalRightProjection A l t v))) -
        f0 (Ψ0 v) at he
    have hs := sub_eq_sub_iff_add_eq_add.mp he
    change f0 (Ψ0 v) + δ (Ψ0 v) =
      D' (fq0 (idealNormalLeftLift A I l t v) + δq (idealNormalLeftLift A I l t v)) +
      F' (f0 (idealNormalRightProjection A l t v) + δ (idealNormalRightProjection A l t v))
    rw [map_add, map_add]
    calc
      _ = δ (Ψ0 v) + f0 (Ψ0 v) := add_comm _ _
      _ = _ := hs
      _ = _ := by abel
end Normal
end VasiuICM
