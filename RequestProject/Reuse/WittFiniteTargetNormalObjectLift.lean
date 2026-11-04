import RequestProject.Reuse.WittFiniteTargetNormalAutomorphismLift
import RequestProject.Reuse.WittFiniteTargetNormalReductionSquares

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetNormal_exists_object_lift"

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l t : Type*) [Fintype l] [Fintype t]
local notation "A" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn

/-- A supplied downstairs normal automorphism has an upstairs normal lift with both
literal operator reduction squares. This is a fixed standard-product model statement. -/
theorem wittFiniteTargetNormal_exists_object_lift :
    let r := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker r
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let τ := wittFiniteTargetFrobenius p k n hn
    let D := wittFiniteTargetEnlargedDivided p k n hn hp
    let G := wittFiniteTargetDividedFrobenius p k n hn hp
    let hIJ : Ideal.comap r J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    ∀ V : ((l → B) × (t → B)) ≃ₗ[B] ((l → B) × (t → B)),
    ∃ U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)),
      finiteCoordinateAutomorphismReduction A B r l t U = V ∧
      (∀ v : (l → A) × (t → A),
        finiteCoordinateReduction A B r l t (U v) =
          V (finiteCoordinateReduction A B r l t v)) ∧
      (∀ q : LinearMap.range (idealNormalInclusion A I l t),
        finiteCoordinateReduction A B r l t (idealNormalSubmoduleDivided A I σ D l t U q) =
          idealNormalSubmoduleDivided B J τ G l t V
            (idealNormalSubmoduleReduction A B r I J l t hIJ q)) ∧
      (∀ v : (l → A) × (t → A),
        finiteCoordinateReduction A B r l t (idealNormalFrobenius A σ (p:A) l t U v) =
          idealNormalFrobenius B τ (p:B) l t V
            (finiteCoordinateReduction A B r l t v)) := by
  intro r I J σ τ D G hIJ V
  have he := wittFiniteTargetNormalAutomorphism_exists_lift p k n hn l t V
  obtain ⟨U,hU,hV⟩ := he
  have hs := wittFiniteTargetNormal_reduction_squares p k n hn hp l t U
  refine ⟨U,hV,hU,?_,?_⟩
  · intro q
    have hv := congrArg (fun W => idealNormalSubmoduleDivided B J τ G l t W
      (idealNormalSubmoduleReduction A B r I J l t hIJ q)) hV
    exact (hs.1 q).trans hv
  · intro v
    have hv := congrArg (fun W => idealNormalFrobenius B τ (p:B) l t W
      (finiteCoordinateReduction A B r l t v)) hV
    exact (hs.2 v).trans hv
end VasiuICM
