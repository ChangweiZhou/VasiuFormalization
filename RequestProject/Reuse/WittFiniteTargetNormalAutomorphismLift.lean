import RequestProject.Reuse.JacobsonBasisAutomorphismLift
import RequestProject.Reuse.WittFiniteTargetStepKernelJacobson
import RequestProject.Reuse.WittFiniteTargetStepReadbacks
import RequestProject.Reuse.FiniteCoordinateAutomorphismReductionUnique

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (l t : Type*) [Fintype l] [Fintype t]
local notation "A" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn
local notation "r" => wittFiniteTargetStepMap p k n hn
local notation "P" => ((l → A) × (t → A))
local notation "PB" => ((l → B) × (t → B))

/-- Lift a downstairs ordinary normal automorphism using the actual Jacobson kernel.
No localness, square-zero kernel, or prior lifted automorphism is assumed. -/
theorem wittFiniteTargetNormalAutomorphism_exists_lift (V : PB ≃ₗ[B] PB) :
    ∃ U : P ≃ₗ[A] P,
      (∀ v : P, finiteCoordinateReduction A B r l t (U v) =
        V (finiteCoordinateReduction A B r l t v)) ∧
      finiteCoordinateAutomorphismReduction A B r l t U = V := by
  have h := jacobsonBasisAutomorphism_exists_lift A B r P PB (l ⊕ t)
    (Module.Basis.prod (Pi.basisFun A l) (Pi.basisFun A t))
    (Module.Basis.prod (Pi.basisFun B l) (Pi.basisFun B t))
    (finiteCoordinateReduction A B r l t)
    (wittFiniteTargetStepMap_surjective p k n hn)
    (wittFiniteTargetStepKernel_le_jacobson p k n hn)
    (finiteCoordinateReduction_basis A B r l t) V
  obtain ⟨U,hU⟩ := h
  exact ⟨U,hU,finiteCoordinateAutomorphismReduction_eq_of_readback A B r l t U V hU⟩
end VasiuICM
