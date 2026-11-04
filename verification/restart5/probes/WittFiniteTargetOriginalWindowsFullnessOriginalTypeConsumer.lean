import RequestProject.Reuse.WittFiniteTargetOriginalWindowsFullness
noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (M L T N L2 T2 : Type*)
  [AddCommGroup M] [Module (wittFiniteTargetRestrictedSubring p k n hn) M]
  [AddCommGroup L] [Module (wittFiniteTargetRestrictedSubring p k n hn) L]
  [AddCommGroup T] [Module (wittFiniteTargetRestrictedSubring p k n hn) T]
  [AddCommGroup N] [Module (wittFiniteTargetRestrictedSubring p k n hn) N]
  [AddCommGroup L2] [Module (wittFiniteTargetRestrictedSubring p k n hn) L2]
  [AddCommGroup T2] [Module (wittFiniteTargetRestrictedSubring p k n hn) T2]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k n hn) M]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k n hn) M]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k n hn) N]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k n hn) N]
local notation "A" => wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
local notation "B" => wittFiniteTargetRestrictedSubring p k n hn
local notation "J" => RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
local notation "τ" => wittFiniteTargetFrobenius p k n hn
local notation "DB" => wittFiniteTargetDividedFrobenius p k n hn hp

example
    (QM : Submodule B M) (QN : Submodule B N)
    (d : (L × T) ≃ₗ[B] M) (d2 : (L2 × T2) ≃ₗ[B] N)
    (hQ : QM = ((⊤ : Submodule B L).prod (J • (⊤ : Submodule B T))).map d.toLinearMap)
    (hQ2 : QN = ((⊤ : Submodule B L2).prod (J • (⊤ : Submodule B T2))).map d2.toLinearMap)
    (D : QM →ₛₗ[τ] M) (D2 : QN →ₛₗ[τ] N)
    (F : M →ₛₗ[τ] M) (F2 : N →ₛₗ[τ] N)
    (hact : ∀ (a : ↥J) (v : M) (q : QM), (q:M) = (a:B) • v → D q = DB a • F v)
    (hact2 : ∀ (a : ↥J) (v : N) (q : QN), (q:N) = (a:B) • v → D2 q = DB a • F2 v)
    (hD : Submodule.span B (Set.range D) = ⊤)
    (hD2 : Submodule.span B (Set.range D2) = ⊤) :
    let f := wittFiniteTargetStepMap p k n hn
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker f
    let hIJ : Ideal.comap f J = I := (wittFiniteTargetEnlargedIdeal_eq_kernel p k n hn hp).symm
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let DA := wittFiniteTargetEnlargedDivided p k n hn hp
    ∃ l t l2 t2 : ℕ,
    ∃ e : ((Fin l → B) × (Fin t → B)) ≃ₗ[B] M,
    ∃ e2 : ((Fin l2 → B) × (Fin t2 → B)) ≃ₗ[B] N,
    ∃ hc : QM.comap e.toLinearMap = LinearMap.range (idealNormalInclusion B J (Fin l) (Fin t)),
    ∃ hc2 : QN.comap e2.toLinearMap = LinearMap.range (idealNormalInclusion B J (Fin l2) (Fin t2)),
    ∃ U : ((Fin l → A) × (Fin t → A)) ≃ₗ[A] ((Fin l → A) × (Fin t → A)),
    ∃ U2 : ((Fin l2 → A) × (Fin t2 → A)) ≃ₗ[A] ((Fin l2 → A) × (Fin t2 → A)),
    let P := ((Fin l → A) × (Fin t → A))
    let P2 := ((Fin l2 → A) × (Fin t2 → A))
    let Q := LinearMap.range (idealNormalInclusion A I (Fin l) (Fin t))
    let Q2 := LinearMap.range (idealNormalInclusion A I (Fin l2) (Fin t2))
    let R := normalCoordinateOriginalReduction A B f (Fin l) (Fin t) M e
    let R2 := normalCoordinateOriginalReduction A B f (Fin l2) (Fin t2) N e2
    let RQ := normalCoordinateOriginalQReduction A B f I J (Fin l) (Fin t) M QM e hc hIJ
    let RQ2 := normalCoordinateOriginalQReduction A B f I J (Fin l2) (Fin t2) N QN e2 hc2 hIJ
    (∀ q : Q, R (idealNormalSubmoduleDivided A I σ DA (Fin l) (Fin t) U q) = D (RQ q)) ∧
    (∀ v : P, R (idealNormalFrobenius A σ (p:A) (Fin l) (Fin t) U v) = F (R v)) ∧
    QM.comap R = Q ∧ Function.Surjective R ∧ Function.Surjective RQ ∧
    (∀ q : Q2, R2 (idealNormalSubmoduleDivided A I σ DA (Fin l2) (Fin t2) U2 q) = D2 (RQ2 q)) ∧
    (∀ v : P2, R2 (idealNormalFrobenius A σ (p:A) (Fin l2) (Fin t2) U2 v) = F2 (R2 v)) ∧
    QN.comap R2 = Q2 ∧ Function.Surjective R2 ∧ Function.Surjective RQ2 ∧
    ∀ (g : M →ₗ[B] N) (gq : QM →ₗ[B] QN),
      (∀ q : QM, (gq q : N) = g (q:M)) →
      (∀ q : QM, g (D q) = D2 (gq q)) →
      (∀ v : M, g (F v) = F2 (g v)) →
      ∃! fg : (P →ₗ[A] P2) × (Q →ₗ[A] Q2),
        (∀ q : Q, (fg.2 q : P2) = fg.1 (q:P)) ∧
        fg.1.comp (idealNormalSubmoduleDivided A I σ DA (Fin l) (Fin t) U) =
          (idealNormalSubmoduleDivided A I σ DA (Fin l2) (Fin t2) U2).comp fg.2 ∧
        fg.1.comp (idealNormalFrobenius A σ (p:A) (Fin l) (Fin t) U) =
          (idealNormalFrobenius A σ (p:A) (Fin l2) (Fin t2) U2).comp fg.1 ∧
        (∀ v : P, R2 (fg.1 v) = g (R v)) ∧
        (∀ q : Q, RQ2 (fg.2 q) = gq (RQ q)) := by
  exact wittFiniteTargetOriginalWindows_exists_lifts_and_unique_morphisms p k n hn hp M L T N L2 T2 QM QN d d2 hQ hQ2 D D2 F F2 hact hact2 hD hD2
end VasiuICM
