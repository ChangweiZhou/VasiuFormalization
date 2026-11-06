import RequestProject.Reuse.WittCharPRestrictedFullVerschiebungIterationComparison
import RequestProject.Reuse.WittCharPRestrictedFullTwistIdealReflection
noncomputable section
namespace VasiuICM
universe uA uK uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)

include hact hD in
theorem wittCharPRestrictedFullVerschiebungIterate_range_iff :
    letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
    (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
    letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
    letI := Module.compHom (ringHomTensorCarrier (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)
    ∀ j : ℕ,
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) j) P
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) j) P
    letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    letI := Module.compHom (ringHomTensorCarrier (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)
    LinearMap.range (wittCharPOriginalFullWittVerschiebungIterate p A k ρ hρ n hn P Q hIP D F hact hD hproj j) ≤ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)))) ↔ LinearMap.range (wittCharPOriginalRestrictedVerschiebungIterate p A k ρ hρ n hn P Q hIP D F hact hD hproj j) ≤ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) j) P))) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := Module.compHom (ringHomTensorCarrier (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)
  intro j
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) j) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) j) P
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := Module.compHom (ringHomTensorCarrier (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)
  constructor
  · intro hfull y hy
    obtain ⟨x, rfl⟩ := hy
    apply (wittCharPRestrictedFullTwistComparisonPower_ideal_mem_iff p A k ρ hρ n hn P j ((wittCharPOriginalRestrictedVerschiebungIterate p A k ρ hρ n hn P Q hIP D F hact hD hproj j) x)).mp
    rw [← wittCharPOriginalFullWittVerschiebungIterate_one_tmul p A k ρ hρ n hn P Q hIP D F hact hD hproj j x]
    exact hfull ⟨ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P 1 x, rfl⟩
  · intro hrestricted y hy
    obtain ⟨z, rfl⟩ := hy
    have hunit : ∀ x : P, (wittCharPOriginalFullWittVerschiebungIterate p A k ρ hρ n hn P Q hIP D F hact hD hproj j) (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P 1 x) ∈ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)))) := by
      intro x
      rw [wittCharPOriginalFullWittVerschiebungIterate_one_tmul p A k ρ hρ n hn P Q hIP D F hact hD hproj j x]
      exact (wittCharPRestrictedFullTwistComparisonPower_ideal_mem_iff p A k ρ hρ n hn P j ((wittCharPOriginalRestrictedVerschiebungIterate p A k ρ hρ n hn P Q hIP D F hact hD hproj j) x)).mpr (hrestricted ⟨x, rfl⟩)
    letI := (wittCharPFullCoefficientInclusion p A k ρ hρ n hn).toAlgebra
    induction z using TensorProduct.induction_on with
    | zero =>
        rw [map_zero]
        exact (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)))).zero_mem
    | add z w hz hw =>
        rw [map_add]
        exact (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)))).add_mem hz hw
    | tmul a x =>
        change (wittCharPOriginalFullWittVerschiebungIterate p A k ρ hρ n hn P Q hIP D F hact hD hproj j) (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P a x) ∈ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P))))
        have ht : ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P a x =
            a • ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P 1 x := by
          change ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P a x =
            ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P (a * 1) x
          rw [mul_one]
        rw [ht, map_smul]
        exact (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)))).smul_mem a (hunit x)
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPRestrictedFullVerschiebungIterate_range_iff
#print axioms VasiuICM.wittCharPRestrictedFullVerschiebungIterate_range_iff
