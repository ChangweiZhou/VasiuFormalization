import RequestProject.Reuse.OriginalWeakHodgeNormalCoordinates
import RequestProject.Reuse.NormalCoordinateDecompositionReadback
import RequestProject.Reuse.WittFiniteTargetLocalRing
import RequestProject.Reuse.WittFiniteTargetJacobson
import RequestProject.Reuse.WittFiniteTargetOriginalWindowLift

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetWeakOriginalWindow_exists_lift"

noncomputable section
namespace VasiuICM
universe uK uP

/-- Actual ordinary finite-target original lift from weak module hypotheses.
The normal decomposition is produced internally; no original coordinates or complement
are assumed. The upstairs frame is the enlarged finite-step frame. -/
theorem wittFiniteTargetWeakOriginalWindow_exists_lift :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type uP) [AddCommGroup P] [Module (wittFiniteTargetRestrictedSubring p k n hn) P]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k n hn) P]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k n hn) P],
    let B := wittFiniteTargetRestrictedSubring p k n hn
    let A := wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let J := RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
    let τ := wittFiniteTargetFrobenius p k n hn
    let F1 := wittFiniteTargetDividedFrobenius p k n hn hp
    ∀ (Q : Submodule B P) (hIP : J • (⊤ : Submodule B P) ≤ Q),
    letI := originalSubmoduleQuotientModule B P J Q hIP
    Module.Projective (B ⧸ J) (P ⧸ Q) →
    ∀ (D : Q →ₛₗ[τ] P) (F : P →ₛₗ[τ] P),
    (∀ (a : ↥J) (v : P) (q : Q), (q:P) = (a:B) • v → D q = F1 a • F v) →
    Submodule.span B (Set.range D) = ⊤ →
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
      Function.Surjective R ∧ Function.Surjective RQ :=
  fun (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type uP) [AddCommGroup P] [Module (wittFiniteTargetRestrictedSubring p k n hn) P]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k n hn) P]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k n hn) P] => by
    intro B A J τ F1 Q hIP
    letI := originalSubmoduleQuotientModule B P J Q hIP
    dsimp only
    intro hproj D F hact hD
    letI : IsLocalRing B := wittFiniteTarget_isLocalRing p k n hn
    have hJ : J ≤ Ring.jacobson B :=
      le_trans le_sup_left (wittFiniteTarget_kernel_prime_le_jacobson p k n hn)
    have hcoords := originalWeakHodge_exists_normalCoordinates B P J hJ Q hIP hproj
    obtain ⟨l,t,e,hc⟩ := hcoords
    have hd := normalCoordinate_original_decomposition B J (Fin l) (Fin t) P Q e hc
    exact wittFiniteTargetOriginalWindow_exists_lift p k n hn hp
      P (Fin l → B) (Fin t → B) Q e hd D F hact hD

end VasiuICM
