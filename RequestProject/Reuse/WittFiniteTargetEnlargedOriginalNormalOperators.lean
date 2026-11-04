import RequestProject.Reuse.WeakOriginalNormalOperators
import RequestProject.Reuse.WittFiniteTargetLocalRing
import RequestProject.Reuse.WittFiniteTargetEnlargedFrame
import RequestProject.Reuse.WittFiniteTargetEnlargedRelation
import RequestProject.Reuse.WittFiniteTargetEnlargedGenerator

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetEnlargedOriginal_exists_normalOperators"

noncomputable section
namespace VasiuICM
universe uK uP

/-- Normal operators on internally produced coordinates of an original weak window
on the actual enlarged upper finite frame. No coordinates or automorphism are assumed. -/
theorem wittFiniteTargetEnlargedOriginal_exists_normalOperators :
  ∀ (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type uP) [AddCommGroup P]
  [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P],
    let A := wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let I := RingHom.ker (wittFiniteTargetConstantCoeff p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))) ⊔ RingHom.ker (wittFiniteTargetStepMap p k n hn)
    let σ := wittFiniteTargetFrobenius p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))
    let δ := wittFiniteTargetEnlargedDivided p k n hn hp
    ∀ (Q : Submodule A P) (hIP : I • (⊤ : Submodule A P) ≤ Q),
    letI := originalSubmoduleQuotientModule A P I Q hIP
    Module.Projective (A ⧸ I) (P ⧸ Q) →
    ∀ (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P),
    (∀ (a : I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = δ a • F v) →
    Submodule.span A (Set.range D) = ⊤ →
    ∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
      ∃ hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
      ∃ U : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] ((Fin r → A) × (Fin s → A)),
      (∀ q : LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
        e (idealNormalSubmoduleDivided A I σ δ (Fin r) (Fin s) U q) =
          D (normalCoordinateSubmoduleEquiv A P I (Fin r) (Fin s) Q e hc q)) ∧
      (∀ v : (Fin r → A) × (Fin s → A),
        e (idealNormalFrobenius A σ (p:A) (Fin r) (Fin s) U v) = F (e v)) :=
  fun (p : ℕ) [Fact p.Prime] (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (n : ℕ) (hn : 1 ≤ n) (hp : 3 ≤ p)
  (P : Type uP) [AddCommGroup P]
  [Module (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Finite (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P]
  [Module.Projective (wittFiniteTargetRestrictedSubring p k (n+1) (Nat.succ_le_succ (Nat.zero_le n))) P] => by
    intro A I σ δ Q hIP
    letI := originalSubmoduleQuotientModule A P I Q hIP
    intro hproj D F hact hD
    letI : IsLocalRing A := wittFiniteTarget_isLocalRing p k (n+1)
      (Nat.succ_le_succ (Nat.zero_le n))
    have hI : I ≤ Ring.jacobson A :=
      le_trans le_sup_left (wittFiniteTargetEnlarged_jacobson p k n hn)
    have hθ : ∀ a : I, σ (a:A) = (p:A) * δ a :=
      wittFiniteTargetEnlargedDivided_frobenius_relation p k n hn hp
    have ha0 : δ (wittFiniteTargetEnlargedGenerator p k n hn hp) = 1 :=
      wittFiniteTargetEnlargedGenerator_divided p k n hn hp
    exact weakOriginalWindow_exists_normalOperators A P I hI Q hIP σ δ (p:A)
      hθ (wittFiniteTargetEnlargedGenerator p k n hn hp) ha0 D F hact hD hproj

end VasiuICM
