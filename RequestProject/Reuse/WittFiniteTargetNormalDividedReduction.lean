import RequestProject.Reuse.IdealNormalCanonicalReductionSquares
import RequestProject.Reuse.WittFiniteTargetEnlargedStepDivided

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetNormal_divided_reduction"

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l t : Type*) [Fintype l] [Fintype t]
local notation "A" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn

/-- Exact component of the literal canonical normal reduction square. -/
theorem wittFiniteTargetNormal_divided_reduction :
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
      ∀ q : LinearMap.range (idealNormalInclusion A I l t),
        finiteCoordinateReduction A B r l t (idealNormalSubmoduleDivided A I σ D l t U q) =
          idealNormalSubmoduleDivided B J τ G l t
            (finiteCoordinateAutomorphismReduction A B r l t U)
            (idealNormalSubmoduleReduction A B r I J l t hIJ q) := by
  intro r I J σ τ D G hIJ U q
  exact idealNormalCanonicalReduction_divided A B r I J σ τ D G l t hIJ
    (wittFiniteTargetEnlargedStepMap p k n hn hp)
    (wittFiniteTargetEnlargedStepMap_coe p k n hn hp)
    (wittFiniteTargetStepMap_frobenius p k n hn)
    (wittFiniteTargetEnlargedStepMap_divided p k n hn hp) U q
end VasiuICM
