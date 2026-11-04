import RequestProject.Reuse.WittFiniteTargetOriginalMorphismUniquePair
noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (l t l2 t2 : Type*) [Fintype l] [Fintype t] [Fintype l2] [Fintype t2]
  (M N : Type*) [AddCommGroup M] [Module (wittFiniteTargetRestrictedSubring p k n hn) M]
  [AddCommGroup N] [Module (wittFiniteTargetRestrictedSubring p k n hn) N]
local notation "A" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn
local notation "P" => ((l → A) × (t → A))
local notation "P2" => ((l2 → A) × (t2 → A))
local notation "PB" => ((l → B) × (t → B))
local notation "P2B" => ((l2 → B) × (t2 → B))

example :
    let r := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker r
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let hIJ : Ideal.comap r J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let τ := wittFiniteTargetFrobenius p k n hn
    let DA := wittFiniteTargetEnlargedDivided p k n hn hp
    let DB := wittFiniteTargetDividedFrobenius p k n hn hp
    let Q := LinearMap.range (idealNormalInclusion A I l t)
    let Q2 := LinearMap.range (idealNormalInclusion A I l2 t2)
    ∀ (QM : Submodule B M) (QN : Submodule B N)
      (e : PB ≃ₗ[B] M) (e2 : P2B ≃ₗ[B] N)
      (hc : QM.comap e.toLinearMap = LinearMap.range (idealNormalInclusion B J l t))
      (hc2 : QN.comap e2.toLinearMap = LinearMap.range (idealNormalInclusion B J l2 t2))
      (U : P ≃ₗ[A] P) (U2 : P2 ≃ₗ[A] P2)
      (D : QM →ₛₗ[τ] M) (D2 : QN →ₛₗ[τ] N)
      (F : M →ₛₗ[τ] M) (F2 : N →ₛₗ[τ] N),
    let R := normalCoordinateOriginalReduction A B r l t M e
    let R2 := normalCoordinateOriginalReduction A B r l2 t2 N e2
    let RQ := normalCoordinateOriginalQReduction A B r I J l t M QM e hc hIJ
    let RQ2 := normalCoordinateOriginalQReduction A B r I J l2 t2 N QN e2 hc2 hIJ
    (∀ q : Q, R (idealNormalSubmoduleDivided A I σ DA l t U q) = D (RQ q)) →
    (∀ v : P, R (idealNormalFrobenius A σ (p:A) l t U v) = F (R v)) →
    (∀ q : Q2, R2 (idealNormalSubmoduleDivided A I σ DA l2 t2 U2 q) = D2 (RQ2 q)) →
    (∀ v : P2, R2 (idealNormalFrobenius A σ (p:A) l2 t2 U2 v) = F2 (R2 v)) →
    ∀ (g : M →ₗ[B] N) (gq : QM →ₗ[B] QN),
      (∀ q : QM, (gq q : N) = g (q:M)) →
      (∀ q : QM, g (D q) = D2 (gq q)) →
      (∀ v : M, g (F v) = F2 (g v)) →
      ∃! fg : (P →ₗ[A] P2) × (Q →ₗ[A] Q2),
        (∀ q : Q, (fg.2 q : P2) = fg.1 (q:P)) ∧
        fg.1.comp (idealNormalSubmoduleDivided A I σ DA l t U) =
          (idealNormalSubmoduleDivided A I σ DA l2 t2 U2).comp fg.2 ∧
        fg.1.comp (idealNormalFrobenius A σ (p:A) l t U) =
          (idealNormalFrobenius A σ (p:A) l2 t2 U2).comp fg.1 ∧
        (∀ v : P, R2 (fg.1 v) = g (R v)) ∧
        (∀ q : Q, RQ2 (fg.2 q) = gq (RQ q)) := by
  exact wittFiniteTargetOriginal_morphism_existsUnique_pair p k n hn hp l t l2 t2 M N
end VasiuICM
