import RequestProject.Reuse.WittFiniteTargetOriginalWindowLift
noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P L T : Type*)
  [AddCommGroup P] [Module (wittFiniteTargetRestrictedSubring p k n hn) P]
  [AddCommGroup L] [Module (wittFiniteTargetRestrictedSubring p k n hn) L]
  [AddCommGroup T] [Module (wittFiniteTargetRestrictedSubring p k n hn) T]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k n hn) P]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k n hn) P]
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn
local notation "A" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "J" => RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
local notation "τ" => wittFiniteTargetFrobenius p k n hn
local notation "F1" => wittFiniteTargetDividedFrobenius p k n hn hp

example
    (Q : Submodule B P) (d : (L × T) ≃ₗ[B] P)
    (hQ : Q = ((⊤ : Submodule B L).prod (J • (⊤ : Submodule B T))).map d.toLinearMap)
    (D : Q →ₛₗ[τ] P) (F : P →ₛₗ[τ] P)
    (hact : ∀ (a : ↥J) (v : P) (q : Q), (q:P) = (a:B) • v → D q = F1 a • F v)
    (hD : Submodule.span B (Set.range D) = ⊤) :
    let f := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker f
    let hIJ : Ideal.comap f J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let DA := wittFiniteTargetEnlargedDivided p k n hn hp
    ∃ r s : ℕ, ∃ e : ((Fin r → B) × (Fin s → B)) ≃ₗ[B] P,
      ∃ hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion B J (Fin r) (Fin s)),
      ∃ U : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] ((Fin r → A) × (Fin s → A)),
      let R := normalCoordinateOriginalReduction A B f (Fin r) (Fin s) P e
      let RQ := normalCoordinateOriginalQReduction A B f I J (Fin r) (Fin s) P Q e hc hIJ
      (∀ q, R (idealNormalSubmoduleDivided A I σ DA (Fin r) (Fin s) U q) = D (RQ q)) ∧
      (∀ v, R (idealNormalFrobenius A σ (p:A) (Fin r) (Fin s) U v) = F (R v)) ∧
      Q.comap R = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)) ∧
      Function.Surjective R ∧ Function.Surjective RQ := by
  exact wittFiniteTargetOriginalWindow_exists_lift p k n hn hp P L T Q d hQ D F hact hD
end VasiuICM
