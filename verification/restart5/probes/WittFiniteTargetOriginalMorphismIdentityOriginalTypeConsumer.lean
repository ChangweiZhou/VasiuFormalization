import RequestProject.Reuse.WittFiniteTargetOriginalMorphismIdentity

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l : Type*) (t : Type*) [Fintype l] [Fintype t]
  (M : Type*) [AddCommGroup M] [Module (wittFiniteTargetRestrictedSubring p k n hn) M]
local notation "A" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn
local notation "P" => ((l → A) × (t → A))
local notation "PB" => ((l → B) × (t → B))

example :
    let r := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker r
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let hIJ : Ideal.comap r J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let τ := wittFiniteTargetFrobenius p k n hn
    let DA := wittFiniteTargetEnlargedDivided p k n hn hp
    let Q := LinearMap.range (idealNormalInclusion A I l t)
    ∀ (QM : Submodule B M) (e : PB ≃ₗ[B] M)
      (hc : QM.comap e.toLinearMap = LinearMap.range (idealNormalInclusion B J l t))
      (U : P ≃ₗ[A] P) (D : QM →ₛₗ[τ] M) (F : M →ₛₗ[τ] M),
    let R := normalCoordinateOriginalReduction A B r l t M e
    let RQ := normalCoordinateOriginalQReduction A B r I J l t M QM e hc hIJ
    (∀ q : Q, R (idealNormalSubmoduleDivided A I σ DA l t U q) = D (RQ q)) →
    (∀ v : P, R (idealNormalFrobenius A σ (p:A) l t U v) = F (R v)) →
    ∀ fg : (P →ₗ[A] P) × (Q →ₗ[A] Q),
      ((∀ q : Q, (fg.2 q : P) = fg.1 (q:P)) ∧
        fg.1.comp (idealNormalSubmoduleDivided A I σ DA l t U) =
          (idealNormalSubmoduleDivided A I σ DA l t U).comp fg.2 ∧
        fg.1.comp (idealNormalFrobenius A σ (p:A) l t U) =
          (idealNormalFrobenius A σ (p:A) l t U).comp fg.1 ∧
        (∀ v : P, R (fg.1 v) = R v) ∧
        (∀ q : Q, RQ (fg.2 q) = RQ q)) →
      fg = (LinearMap.id, LinearMap.id) := by
  exact wittFiniteTargetOriginal_morphism_pair_identity p k n hn hp l t M

end VasiuICM
