import RequestProject.Reuse.WittFiniteTargetLocalRing
import RequestProject.Reuse.WittFiniteTargetDividedReadbacks
import RequestProject.Reuse.LocalNormalCoordinatePresentation
import RequestProject.Reuse.NormalCoordinateOperatorTransport
import RequestProject.Reuse.IdealNormalGivenOperatorsRecovery

run_cmd Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env "wittFiniteTargetWindow_exists_normalOperators"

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

/-- Normalize original ordinary finite-target operators from legitimate normal-decomposition
data. This does not produce a normal decomposition from weaker quotient axioms. -/
theorem wittFiniteTargetWindow_exists_normalOperators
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
  letI : IsLocalRing A := wittFiniteTarget_isLocalRing p k n hn
  have hc0 := localNormalDecomposition_exists_coordinatePresentation A P L T I Q d hQ
  obtain ⟨r,s,e,hc⟩ := hc0
  let D0 := normalCoordinateDivided A P I (Fin r) (Fin s) Q e hc σ D
  let F0 := normalCoordinateFrobenius A P (Fin r) (Fin s) e σ F
  have ha := normalCoordinateOperators_ideal_action A P I (Fin r) (Fin s) Q e hc σ F1 D F hact
  have hd := normalCoordinateDivided_span A P I (Fin r) (Fin s) Q e hc σ D hD
  let U := idealNormalGivenAutomorphism A I σ (Fin r) (Fin s) F1 D0 F0 ha hd
  have hr := idealNormalGivenOperators_recover A I σ (Fin r) (Fin s) F1 D0 F0 ha hd
    (p:A) (wittFiniteTargetDividedFrobenius_relation p k n hn hp)
    (wittFiniteTargetVOne p k n hn hp) (wittFiniteTargetDividedFrobenius_VOne p k n hn hp)
  refine ⟨r,s,e,hc,U,?_,?_⟩
  · intro q
    exact (congrArg (fun f => e (f q)) hr.1).trans
      (normalCoordinateDivided_readback A P I (Fin r) (Fin s) Q e hc σ D q)
  · intro v
    exact (congrArg (fun f => e (f v)) hr.2).trans
      (normalCoordinateFrobenius_readback A P (Fin r) (Fin s) e σ F v)
end VasiuICM
