import RequestProject.Reuse.WeakOriginalNormalOperators
import RequestProject.Reuse.WittCharPRestrictedFrameData
import RequestProject.Reuse.WittCharPRestrictedLocalRing

noncomputable section
namespace VasiuICM
universe uA uK uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (N : ℕ) (hN : (RingHom.ker ρ) ^ N = ⊥)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ N hN) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ N hN) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ N hN) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ N hN) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ N hN) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ N hN)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ N hN)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ N hN)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ N hN) (Set.range D) = ⊤)

include hact hD in
/-- The actual characteristic-p restricted frame produces coordinates and normal operators
from an original weak window, rather than assuming a normal presentation. -/
theorem wittCharPOriginal_exists_normalOperators :
    letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN)) Q hIP
    Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN))) (P ⧸ Q) →
    ∃ r s : ℕ, ∃ e : ((Fin r → (wittCharPRestrictedSubring p A k ρ hρ N hN)) × (Fin s → (wittCharPRestrictedSubring p A k ρ hρ N hN))) ≃ₗ[(wittCharPRestrictedSubring p A k ρ hρ N hN)] P,
      ∃ hc : Q.comap e.toLinearMap = LinearMap.range (idealNormalInclusion (wittCharPRestrictedSubring p A k ρ hρ N hN) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN)) (Fin r) (Fin s)),
      ∃ U : ((Fin r → (wittCharPRestrictedSubring p A k ρ hρ N hN)) × (Fin s → (wittCharPRestrictedSubring p A k ρ hρ N hN))) ≃ₗ[(wittCharPRestrictedSubring p A k ρ hρ N hN)] ((Fin r → (wittCharPRestrictedSubring p A k ρ hρ N hN)) × (Fin s → (wittCharPRestrictedSubring p A k ρ hρ N hN))),
      (∀ q : LinearMap.range (idealNormalInclusion (wittCharPRestrictedSubring p A k ρ hρ N hN) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN)) (Fin r) (Fin s)),
        e (idealNormalSubmoduleDivided (wittCharPRestrictedSubring p A k ρ hρ N hN) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN)) (wittCharPRestrictedFrobenius p A k ρ hρ N hN) (wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN) (Fin r) (Fin s) U q) =
          D (normalCoordinateSubmoduleEquiv (wittCharPRestrictedSubring p A k ρ hρ N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN)) (Fin r) (Fin s) Q e hc q)) ∧
      (∀ v : (Fin r → (wittCharPRestrictedSubring p A k ρ hρ N hN)) × (Fin s → (wittCharPRestrictedSubring p A k ρ hρ N hN)),
        e (idealNormalFrobenius (wittCharPRestrictedSubring p A k ρ hρ N hN) (wittCharPRestrictedFrobenius p A k ρ hρ N hN) (p:(wittCharPRestrictedSubring p A k ρ hρ N hN)) (Fin r) (Fin s) U v) = F (e v)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN)) Q hIP
  intro hproj
  letI : IsLocalRing (wittCharPRestrictedSubring p A k ρ hρ N hN) := wittCharPRestricted_isLocalRing p A k ρ hρ N hN
  have hI : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN)) ≤ Ring.jacobson (wittCharPRestrictedSubring p A k ρ hρ N hN) :=
    le_trans le_sup_left (wittCharPRestricted_kernel_prime_le_jacobson p A k ρ hρ N hN)
  exact weakOriginalWindow_exists_normalOperators (wittCharPRestrictedSubring p A k ρ hρ N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ N hN)) hI Q hIP (wittCharPRestrictedFrobenius p A k ρ hρ N hN) (wittCharPRestrictedDividedFrobenius p A k ρ hρ N hN) (p:(wittCharPRestrictedSubring p A k ρ hρ N hN))
    (wittCharPRestrictedDividedFrobenius_relation p A k ρ hρ N hN)
    (wittCharPRestrictedVElement p A k ρ hρ N hN 1)
    (wittCharPRestrictedDividedFrobenius_VOne p A k ρ hρ N hN) D F hact hD hproj

end VasiuICM
