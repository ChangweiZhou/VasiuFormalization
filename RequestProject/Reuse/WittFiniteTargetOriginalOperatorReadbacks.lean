import RequestProject.Reuse.WittFiniteTargetOriginalWindowLift
import RequestProject.Reuse.NormalOriginalReductionReadback

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetOriginal_operator_readbacks"

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l t : Type*) [Fintype l] [Fintype t]
  (P : Type*) [AddCommGroup P] [Module (wittFiniteTargetRestrictedSubring p k n hn) P]
local notation "A" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn

/-- Cancel the actual surjective reductions to recover the original operators from the
canonical reduction of U. Inputs are exactly the original reduction squares, not a hidden V
or a supplied equality between normal automorphisms. -/
theorem wittFiniteTargetOriginal_operator_readbacks :
    let f := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker f
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let hIJ : Ideal.comap f J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let τ := wittFiniteTargetFrobenius p k n hn
    let DA := wittFiniteTargetEnlargedDivided p k n hn hp
    let DB := wittFiniteTargetDividedFrobenius p k n hn hp
    ∀ (Q : Submodule B P) (e : ((l → B) × (t → B)) ≃ₗ[B] P)
      (hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion B J l t))
      (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
      (D : Q →ₛₗ[τ] P) (F : P →ₛₗ[τ] P),
    let R := normalCoordinateOriginalReduction A B f l t P e
    let RQ := normalCoordinateOriginalQReduction A B f I J l t P Q e hc hIJ
    (∀ q, R (idealNormalSubmoduleDivided A I σ DA l t U q) = D (RQ q)) →
    (∀ v, R (idealNormalFrobenius A σ (p:A) l t U v) = F (R v)) →
    let V := finiteCoordinateAutomorphismReduction A B f l t U
    (∀ q, e (idealNormalSubmoduleDivided B J τ DB l t V q) =
      D (normalCoordinateSubmoduleEquiv B P J l t Q e hc q)) ∧
    (∀ v, e (idealNormalFrobenius B τ (p:B) l t V v) = F (e v)) := by
  intro f I J hIJ σ τ DA DB Q e hc U D F R RQ hoD hoF V
  have hs := wittFiniteTargetNormal_reduction_squares p k n hn hp l t U
  have hf := wittFiniteTargetStepMap_surjective p k n hn
  refine ⟨?_,?_⟩
  · exact normalOriginalReduction_divided_readback A B f I J l t P Q e hc hIJ σ τ hf
      (idealNormalSubmoduleDivided A I σ DA l t U)
      (idealNormalSubmoduleDivided B J τ DB l t V) D hs.1 hoD
  · exact normalOriginalReduction_frobenius_readback A B f l t P e σ τ hf
      (idealNormalFrobenius A σ (p:A) l t U)
      (idealNormalFrobenius B τ (p:B) l t V) F hs.2 hoF
end VasiuICM
