import RequestProject.Reuse.WittFiniteTargetWindowNormalOperators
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
local notation "A" => wittFiniteTargetRestrictedSubring p k n hn
local notation "I" => RingHom.ker (wittFiniteTargetConstantCoeff p k n hn)
local notation "σ" => wittFiniteTargetFrobenius p k n hn
local notation "F1" => wittFiniteTargetDividedFrobenius p k n hn hp

example
    (Q : Submodule A P) (d : (L × T) ≃ₗ[A] P)
    (hQ : Q = ((⊤ : Submodule A L).prod (I • (⊤ : Submodule A T))).map d.toLinearMap)
    (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : ↥I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = F1 a • F v)
    (hD : Submodule.span A (Set.range D) = ⊤) :
    ∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
      ∃ hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
      ∃ U : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] ((Fin r → A) × (Fin s → A)),
      (∀ q : LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
        e (idealNormalSubmoduleDivided A I σ F1 (Fin r) (Fin s) U q) =
          D (normalCoordinateSubmoduleEquiv A P I (Fin r) (Fin s) Q e hc q)) ∧
      (∀ v : (Fin r → A) × (Fin s → A),
        e (idealNormalFrobenius A σ (p:A) (Fin r) (Fin s) U v) = F (e v)) := by
  exact wittFiniteTargetWindow_exists_normalOperators p k n hn hp P L T Q d hQ D F hact hD
end VasiuICM
