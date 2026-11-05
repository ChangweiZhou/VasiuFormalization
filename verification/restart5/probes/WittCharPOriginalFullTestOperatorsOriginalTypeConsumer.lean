import RequestProject.Reuse.WittCharPOriginalFullTestOperators
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uA uK uB uL uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (B : Type uB) [CommRing B] [CharP B p]
  (κ : Type uL) [Field κ] [CharP κ p] [PerfectRing κ p]
  (ρA : A →+* k) (hA : Function.Surjective ρA)
  (ρB : B →+* κ) (hB : Function.Surjective ρB)
  (N M : ℕ) (hN : (RingHom.ker ρA)^N = ⊥) (hM : (RingHom.ker ρB)^M = ⊥)
  (f : A →+* B) (t : k →+* κ) (hft : ρB.comp f = t.comp ρA)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρA hA N hN) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρA hA N hN) P] [Module.Projective (wittCharPRestrictedSubring p A k ρA hA N hN) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρA hA N hN)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρA hA N hN) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρA hA N hN) (Set.range D) = ⊤)

include hact hD in
/-- Original weak-window hypotheses on the actual characteristic-p source construct
operators on the actual enlarged tensor Hodge module of a test ring.
No normal coordinates, target operators or operator squares are supplied. -/
theorem consume_wittCharPOriginal_exists_fullTestOperators :
    letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
    Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q) →
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
    ∃ FT : ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P →ₛₗ[(WittVector.frobenius (p := p) (R := B))] ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P,
    ∃ DT : ↥((LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q P Q.subtype) ⊔
      (RingHom.ker (WittVector.constantCoeff : (WittVector p B) →+* B)) • (⊤ : Submodule (WittVector p B) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P))) : Submodule (WittVector p B) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P))
      →ₛₗ[(WittVector.frobenius (p := p) (R := B))] ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P,
      (∀ v : P, FT (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P 1 v) = ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P 1 (F v)) ∧
      (∀ q : Q, DT (normalTensorEnlargedHodgeGenerator (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) (RingHom.ker (WittVector.constantCoeff : (WittVector p B) →+* B)) P Q q) =
        ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P 1 (D q)) ∧
      (∀ (a : (RingHom.ker (WittVector.constantCoeff : (WittVector p B) →+* B))) (v : ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P) (q : ↥((LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q P Q.subtype) ⊔
      (RingHom.ker (WittVector.constantCoeff : (WittVector p B) →+* B)) • (⊤ : Submodule (WittVector p B) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P))) : Submodule (WittVector p B) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P))),
        (q : ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P) = (a:(WittVector p B)) • v → DT q = (wittKernelDividedFrobenius p B) a • FT v) ∧
      Submodule.span (WittVector p B) (Set.range DT) = ⊤ := wittCharPOriginal_exists_fullTestOperators p A k B κ ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD
end VasiuICM
