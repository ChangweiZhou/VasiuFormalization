import RequestProject.Reuse.WittFiniteTargetEnlargedGenerator
import RequestProject.Reuse.WittFiniteTargetEnlargedRelation
import RequestProject.Reuse.IdealNormalRepresentationReadbacks
import RequestProject.Reuse.IdealNormalQuotientAction

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetEnlargedNormal_ambient_finite_free"
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetEnlargedNormal_quotient_finite_free"
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetEnlargedNormal_scalar_mem"
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetEnlargedNormal_ideal_action"
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetEnlargedNormal_submodule_span"
run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetEnlargedNormal_linearization_readback"

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p) (l t : Type*) [Fintype l] [Fintype t]
local notation "A" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "I" => RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
  (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker (wittFiniteTargetStepMap p k n hn)
local notation "P" => ((l → A) × (t → A))
local notation "F1" => wittFiniteTargetEnlargedDivided p k n hn hp
local notation "σ" => wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "θ" => (p:A)

/-- Concrete normal-model certificates over the enlarged finite target frame.
The residue module action is the existing torsion-derived quotient action. -/
theorem wittFiniteTargetEnlargedNormal_ambient_finite_free : Module.Finite A P ∧ Module.Free A P := by
  let b := (Pi.basisFun A l).prod (Pi.basisFun A t)
  exact ⟨Module.Finite.of_basis b,Module.Free.of_basis b⟩

theorem wittFiniteTargetEnlargedNormal_quotient_finite_free :
    letI := idealNormalQuotientModule A I l t
    Module.Finite (A ⧸ I) (P ⧸ LinearMap.range (idealNormalInclusion A I l t)) ∧
      Module.Free (A ⧸ I) (P ⧸ LinearMap.range (idealNormalInclusion A I l t)) :=
  idealNormalQuotient_finite_free A I l t

theorem wittFiniteTargetEnlargedNormal_scalar_mem (a : ↥I) (v : P) :
    (a:A) • v ∈ LinearMap.range (idealNormalInclusion A I l t) :=
  (idealNormalSubmoduleScalarElement A I l t a v).property

theorem wittFiniteTargetEnlargedNormal_ideal_action (U : P ≃ₗ[A] P) (a : ↥I) (v : P) :
    idealNormalSubmoduleDivided A I σ F1 l t U (idealNormalSubmoduleScalarElement A I l t a v) =
      F1 a • idealNormalFrobenius A σ θ l t U v :=
  idealNormalSubmoduleDivided_ideal_action A I σ F1 θ l t
    (wittFiniteTargetEnlargedDivided_frobenius_relation p k n hn hp) U a v

theorem wittFiniteTargetEnlargedNormal_submodule_span (U : P ≃ₗ[A] P) :
    Submodule.span A (Set.range (idealNormalSubmoduleDivided A I σ F1 l t U)) = ⊤ :=
  idealNormalSubmoduleDivided_span A I σ F1 l t (wittFiniteTargetEnlargedGenerator p k n hn hp)
    (wittFiniteTargetEnlargedGenerator_divided p k n hn hp) U

def wittFiniteTargetEnlargedNormal_linearization (U : P ≃ₗ[A] P) :
    letI := ringHomTensorAddCommGroup A A σ P
    letI := ringHomTensorTargetModule A A σ P
    ringHomTensorCarrier A A σ P ≃ₗ[A] P :=
  idealNormalRepresentationLinearization A σ l t U

theorem wittFiniteTargetEnlargedNormal_linearization_readback (U : P ≃ₗ[A] P) (a : A) (v : P) :
    wittFiniteTargetEnlargedNormal_linearization p k n l t U (ringHomTensorTmul A A σ P a v) =
      a • (idealNormalSubmoduleDivided A I σ F1 l t U (idealNormalCoordinateEquiv A I l t (v.1,0)) +
        idealNormalFrobenius A σ θ l t U (0,v.2)) :=
  idealNormalRepresentationLinearization_operator_readback A I σ F1 θ l t U a v

end VasiuICM
