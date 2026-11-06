import RequestProject.Reuse.WittCharPRestrictedQuotient
import RequestProject.Reuse.MixedTwistReductionReflection
import RequestProject.Reuse.MixedTwistScalarExtensionPowers
import RequestProject.Reuse.WittCharPRestrictedFullTwistComparison
noncomputable section
namespace VasiuICM
universe uA uk uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
theorem wittCharPRestrictedFullTwistComparisonPower_ideal_mem_iff :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  ∀ j : ℕ,
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) j) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) j) P
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := Module.compHom (ringHomTensorCarrier (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)
  ∀ z : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) j) P),
    (mixedTwistScalarExtensionPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (WittVector.frobenius (p := p) (R := A)) (by apply RingHom.ext; intro w; exact wittCharPFullCoefficient_frobenius p A k ρ hρ n hn w) P j) z ∈ RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P))) ↔
      z ∈ RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) j) P)) := by
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  intro j
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) j) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) j) P
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := Module.compHom (ringHomTensorCarrier (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) A (((WittVector.constantCoeff : (WittVector p A) →+* A).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)).comp (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) j)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) A (((WittVector.constantCoeff : (WittVector p A) →+* A).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)).comp (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) j)) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) A (((WittVector.constantCoeff : (WittVector p A) →+* A).comp (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j)).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) A (((WittVector.constantCoeff : (WittVector p A) →+* A).comp (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j)).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) P
  letI := ringHomTensorAddCommGroup (WittVector p A) A ((WittVector.constantCoeff : (WittVector p A) →+* A).comp (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := ringHomTensorTargetModule (WittVector p A) A ((WittVector.constantCoeff : (WittVector p A) →+* A).comp (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  intro z
  have hcomm : (wittCharPFullCoefficientInclusion p A k ρ hρ n hn).comp (wittCharPRestrictedFrobenius p A k ρ hρ n hn) = (WittVector.frobenius (p := p) (R := A)).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) := (by apply RingHom.ext; intro w; exact wittCharPFullCoefficient_frobenius p A k ρ hρ n hn w)
  have hcf : Function.Surjective ((WittVector.constantCoeff : (WittVector p A) →+* A).comp (wittCharPFullCoefficientInclusion p A k ρ hρ n hn)) :=
    wittCharPRestrictedConstantCoeff_surjective p A k ρ hρ n hn
  exact mixedTwistScalarExtension_ideal_mem_iff (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) A (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) j) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j)
    (twistedCoefficientPower_commutes (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (WittVector.frobenius (p := p) (R := A)) hcomm j)
    (WittVector.constantCoeff : (WittVector p A) →+* A) P (WittVector.constantCoeff_surjective p) hcf z
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPRestrictedFullTwistComparisonPower_ideal_mem_iff
#print axioms VasiuICM.wittCharPRestrictedFullTwistComparisonPower_ideal_mem_iff
