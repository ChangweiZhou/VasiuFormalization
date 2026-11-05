import RequestProject.Reuse.WittCharPOriginalFullVerschiebungIteration
import RequestProject.Reuse.TwistedVerschiebungOptionalNilpotence
import RequestProject.Reuse.WittFullTwistedCoefficientGhost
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
def wittCharPOriginalFullWittOptionalNilpotent :
    letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
    (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
    letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    Prop := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  exact twistedVerschiebungOptionalNilpotent (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) ((RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) ⊔ Ideal.span ({(p : (WittVector p A))} : Set (WittVector p A))) (wittCharPOriginalFullWittVerschiebung p A k ρ hρ n hn P Q hIP D F hact hD hproj)

include hact hD in
theorem wittCharPOriginalFullWittOptionalNilpotent_iff_constantKernel :
    letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
    (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
    letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    wittCharPOriginalFullWittOptionalNilpotent p A k ρ hρ n hn P Q hIP D F hact hD hproj ↔ ∃ j : ℕ,
    letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    LinearMap.range ((wittCharPOriginalFullWittVerschiebungIterate p A k ρ hρ n hn P Q hIP D F hact hD hproj) j) ≤ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P))) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  unfold wittCharPOriginalFullWittOptionalNilpotent
  rw [wittFull_constantKernel_sup_p p A]
  rfl

include hact hD in
theorem wittCharPOriginalFullWittOptionalNilpotent_iff_positive :
    letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
    (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
    letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    wittCharPOriginalFullWittOptionalNilpotent p A k ρ hρ n hn P Q hIP D F hact hD hproj ↔ ∃ j : ℕ, 0 < j ∧
    letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    LinearMap.range ((wittCharPOriginalFullWittVerschiebungIterate p A k ρ hρ n hn P Q hIP D F hact hD hproj) j) ≤ ((RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) ⊔ Ideal.span ({(p : (WittVector p A))} : Set (WittVector p A))) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P))) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  exact twistedVerschiebungOptionalNilpotent_iff_positive (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) ((RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) ⊔ Ideal.span ({(p : (WittVector p A))} : Set (WittVector p A))) (wittCharPOriginalFullWittVerschiebung p A k ρ hρ n hn P Q hIP D F hact hD hproj)

include hact hD in
theorem wittCharPOriginalFullWittIterate_range_iff_quotient_zero :
    letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
    (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
    letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    ∀ j : ℕ,
    letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    LinearMap.range ((wittCharPOriginalFullWittVerschiebungIterate p A k ρ hρ n hn P Q hIP D F hact hD hproj) j) ≤ ((RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) ⊔ Ideal.span ({(p : (WittVector p A))} : Set (WittVector p A))) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P))) ↔ (((RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) ⊔ Ideal.span ({(p : (WittVector p A))} : Set (WittVector p A))) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)))).mkQ.comp ((wittCharPOriginalFullWittVerschiebungIterate p A k ρ hρ n hn P Q hIP D F hact hD hproj) j) = 0 := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  intro j
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  exact twistedVerschiebungRangeInIdeal_iff_quotient_zero (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) ((RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) ⊔ Ideal.span ({(p : (WittVector p A))} : Set (WittVector p A))) j (wittCharPOriginalFullWittVerschiebung p A k ρ hρ n hn P Q hIP D F hact hD hproj)

include hact hD in
theorem wittCharPOriginalFullWittOptionalNilpotent_iff_quotient_zero :
    letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
    (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
    letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    wittCharPOriginalFullWittOptionalNilpotent p A k ρ hρ n hn P Q hIP D F hact hD hproj ↔ ∃ j : ℕ,
    letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    (((RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) ⊔ Ideal.span ({(p : (WittVector p A))} : Set (WittVector p A))) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (WittVector p A) (WittVector p A) (twistedCoefficientPower (WittVector p A) (WittVector.frobenius (p := p) (R := A)) j) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)))).mkQ.comp ((wittCharPOriginalFullWittVerschiebungIterate p A k ρ hρ n hn P Q hIP D F hact hD hproj) j) = 0 := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, (wittCharPOriginalFullWittIterate_range_iff_quotient_zero p A k ρ hρ n hn P Q hIP D F hact hD hproj j).mp hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, (wittCharPOriginalFullWittIterate_range_iff_quotient_zero p A k ρ hρ n hn P Q hIP D F hact hD hproj j).mpr hj⟩

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPOriginalFullWittOptionalNilpotent
#print axioms VasiuICM.wittCharPOriginalFullWittOptionalNilpotent
#check @VasiuICM.wittCharPOriginalFullWittOptionalNilpotent_iff_constantKernel
#print axioms VasiuICM.wittCharPOriginalFullWittOptionalNilpotent_iff_constantKernel
#check @VasiuICM.wittCharPOriginalFullWittOptionalNilpotent_iff_positive
#print axioms VasiuICM.wittCharPOriginalFullWittOptionalNilpotent_iff_positive
#check @VasiuICM.wittCharPOriginalFullWittIterate_range_iff_quotient_zero
#print axioms VasiuICM.wittCharPOriginalFullWittIterate_range_iff_quotient_zero
#check @VasiuICM.wittCharPOriginalFullWittOptionalNilpotent_iff_quotient_zero
#print axioms VasiuICM.wittCharPOriginalFullWittOptionalNilpotent_iff_quotient_zero
