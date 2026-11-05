import RequestProject.Reuse.IdealCoefficientTensorKernel
import RequestProject.Reuse.OriginalWeakHodgeNormalCoordinates
import RequestProject.Reuse.WittCharPRestrictedLocalRing
import RequestProject.Reuse.WittCharPRestrictedFrameData
import RequestProject.Reuse.WittCharPRestrictedDividedNaturality

noncomputable section
namespace VasiuICM
universe uA uB uK uL uP uC
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (B : Type uB) [CommRing B] [CharP B p]
  (l : Type uL) [Field l] [CharP l p] [PerfectRing l p]
  (ρA : A →+* k) (hA : Function.Surjective ρA)
  (ρB : B →+* l) (hB : Function.Surjective ρB)
  (N M : ℕ) (hN : (RingHom.ker ρA)^N = ⊥)
  (hM : (RingHom.ker ρB)^M = ⊥)
  (f : A →+* B) (t : k →+* l) (hft : ρB.comp f = t.comp ρA)

variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρA hA N hN) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρA hA N hN) P] [Module.Projective (wittCharPRestrictedSubring p A k ρA hA N hN) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) ≤ Q)

open TensorProduct

variable (C : Type uC) [CommRing C] (g : (wittCharPRestrictedSubring p B l ρB hB M hM) →+* C)

/-- Actual coefficient reduction kernel from original module hypotheses, without a split quotient or supplied coordinates. -/
theorem wittCharPOriginalCoefficientTensor_range_kernel :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP;
  (_hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  letI := Module.compHom C (g.comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft));
  letI := Module.compHom (RingHom.ker g) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  LinearMap.range (idealCoefficientTensorInclusion (wittCharPRestrictedSubring p A k ρA hA N hN) P (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) (RingHom.ker g)) =
    LinearMap.ker (coefficientReductionTensor (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) C (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) g P) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  intro hproj
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI := Module.compHom C (g.comp (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft))
  letI := Module.compHom (RingHom.ker g) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft)
  letI : IsLocalRing (wittCharPRestrictedSubring p A k ρA hA N hN) := wittCharPRestricted_isLocalRing p A k ρA hA N hN
  have hI : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) ≤ Ring.jacobson (wittCharPRestrictedSubring p A k ρA hA N hN) :=
    le_trans le_sup_left (wittCharPRestricted_kernel_prime_le_jacobson p A k ρA hA N hN)
  obtain ⟨r, n, e, he⟩ := originalWeakHodge_exists_normalCoordinates (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) hI Q hIP hproj
  exact idealCoefficientTensorInclusion_range_kernel (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) C (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) g (Fin r) (Fin n) P e

end VasiuICM
