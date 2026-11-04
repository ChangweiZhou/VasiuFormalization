import RequestProject.Reuse.OriginalWeakHodgeNormalCoordinates
import RequestProject.Reuse.NormalCoordinateOperatorTransport
import RequestProject.Reuse.IdealNormalGivenOperatorsRecovery

noncomputable section
namespace VasiuICM
universe uA uP
variable (A : Type uA) (P : Type uP) [CommRing A] [IsLocalRing A]
  [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
  (I : Ideal A) (hI : I ≤ Ring.jacobson A)
  (Q : Submodule A P) (hIP : I • (⊤ : Submodule A P) ≤ Q)
include hI

/-- Recover normal operators on produced coordinates of the original weak window.
The scalar Frobenius relation and divided generator are explicit frame data;
no normal decomposition, coordinate presentation or automorphism is assumed. -/
theorem weakOriginalWindow_exists_normalOperators
    (σ : A →+* A) (δ : I →ₛₗ[σ] A) (θ : A)
    (hθ : ∀ a : I, σ (a:A) = θ * δ a) (a0 : I) (ha0 : δ a0 = 1)
    (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (hact : ∀ (a : I) (v : P) (q : Q), (q:P) = (a:A) • v → D q = δ a • F v)
    (hD : Submodule.span A (Set.range D) = ⊤) :
    letI := originalSubmoduleQuotientModule A P I Q hIP
    Module.Projective (A ⧸ I) (P ⧸ Q) →
    ∃ r s : ℕ, ∃ e : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] P,
      ∃ hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
      ∃ U : ((Fin r → A) × (Fin s → A)) ≃ₗ[A] ((Fin r → A) × (Fin s → A)),
      (∀ q : LinearMap.range (idealNormalInclusion A I (Fin r) (Fin s)),
        e (idealNormalSubmoduleDivided A I σ δ (Fin r) (Fin s) U q) =
          D (normalCoordinateSubmoduleEquiv A P I (Fin r) (Fin s) Q e hc q)) ∧
      (∀ v : (Fin r → A) × (Fin s → A),
        e (idealNormalFrobenius A σ θ (Fin r) (Fin s) U v) = F (e v)) := by
  letI := originalSubmoduleQuotientModule A P I Q hIP
  intro hproj
  obtain ⟨r,s,e,hc⟩ := originalWeakHodge_exists_normalCoordinates A P I hI Q hIP hproj
  let D0 := normalCoordinateDivided A P I (Fin r) (Fin s) Q e hc σ D
  let F0 := normalCoordinateFrobenius A P (Fin r) (Fin s) e σ F
  have ha := normalCoordinateOperators_ideal_action A P I (Fin r) (Fin s) Q e hc σ δ D F hact
  have hd := normalCoordinateDivided_span A P I (Fin r) (Fin s) Q e hc σ D hD
  let U := idealNormalGivenAutomorphism A I σ (Fin r) (Fin s) δ D0 F0 ha hd
  have hr := idealNormalGivenOperators_recover A I σ (Fin r) (Fin s) δ D0 F0 ha hd θ hθ a0 ha0
  refine ⟨r,s,e,hc,U,?_,?_⟩
  · intro q
    exact (congrArg (fun f => e (f q)) hr.1).trans
      (normalCoordinateDivided_readback A P I (Fin r) (Fin s) Q e hc σ D q)
  · intro v
    exact (congrArg (fun f => e (f v)) hr.2).trans
      (normalCoordinateFrobenius_readback A P (Fin r) (Fin s) e σ F v)

end VasiuICM
