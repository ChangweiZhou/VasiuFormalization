import RequestProject.Reuse.WittFiniteTargetNormalDividedReduction
import RequestProject.Reuse.WittFiniteTargetNormalFrobeniusReduction

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetNormal_reduction_squares"

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l t : Type*) [Fintype l] [Fintype t]
local notation "A" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn

/-- Literal finite-step normal operator squares, with the downstairs automorphism produced
by basis reduction. Type-level aliases name only the already constructed rings and maps. -/
theorem wittFiniteTargetNormal_reduction_squares :
    let r := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker r
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let τ := wittFiniteTargetFrobenius p k n hn
    let D := wittFiniteTargetEnlargedDivided p k n hn hp
    let G := wittFiniteTargetDividedFrobenius p k n hn hp
    let hIJ : Ideal.comap r J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    ∀ U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)),
      (∀ q : LinearMap.range (idealNormalInclusion A I l t),
        finiteCoordinateReduction A B r l t (idealNormalSubmoduleDivided A I σ D l t U q) =
          idealNormalSubmoduleDivided B J τ G l t
            (finiteCoordinateAutomorphismReduction A B r l t U)
            (idealNormalSubmoduleReduction A B r I J l t hIJ q)) ∧
      (∀ v : (l → A) × (t → A),
        finiteCoordinateReduction A B r l t (idealNormalFrobenius A σ (p:A) l t U v) =
          idealNormalFrobenius B τ (p:B) l t
            (finiteCoordinateAutomorphismReduction A B r l t U)
            (finiteCoordinateReduction A B r l t v)) := by
  dsimp only
  intro U
  exact ⟨wittFiniteTargetNormal_divided_reduction p k n hn hp l t U,
    wittFiniteTargetNormal_frobenius_reduction p k n hn hp l t U⟩
end VasiuICM
