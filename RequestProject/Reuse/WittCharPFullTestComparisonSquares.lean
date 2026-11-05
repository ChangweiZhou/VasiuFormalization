import RequestProject.Reuse.WittCharPFullTestComparisonMaps
import RequestProject.Reuse.WittCharPOriginalFullTestCanonical
import RequestProject.Reuse.WittCharPOriginalCanonicalTestOperators
import RequestProject.Reuse.NormalTensorEnlargedOriginalReadbackSquares
noncomputable section
namespace VasiuICM
universe uA uB uK uL uP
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
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρA hA N hN)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρA hA N hN) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρA hA N hN) (Set.range D) = ⊤)

include hact hD in
theorem wittCharPOriginalFullTestComparisonMaps_operators :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  let opB := wittCharPOriginalCanonicalTestOperators p A k B l ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj
  let opC := wittCharPOriginalFullTestOperators p A k B l ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj
  let maps := wittCharPOriginalFullTestComparisonMaps p A k B l ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj;
  (∀ v : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P), maps.1 (opB.1 v) = opC.1 (maps.1 v)) ∧
  (∀ q : ((LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM)) • (⊤ : Submodule (wittCharPRestrictedSubring p B l ρB hB M hM) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P))) : Submodule (wittCharPRestrictedSubring p B l ρB hB M hM) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P)), maps.1 (opB.2 q) = opC.2 (maps.2 q)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P
  let opB := wittCharPOriginalCanonicalTestOperators p A k B l ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj
  let opC := wittCharPOriginalFullTestOperators p A k B l ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj
  let maps := wittCharPOriginalFullTestComparisonMaps p A k B l ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj
  have hsB := wittCharPOriginalCanonicalTestOperators_spec p A k B l ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj
  have hsC := wittCharPOriginalFullTestOperators_spec p A k B l ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj
  have hsM := wittCharPOriginalFullTestComparisonMaps_spec p A k B l ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj
  have hσ : ∀ a : (wittCharPRestrictedSubring p B l ρB hB M hM), (wittCharPFullCoefficientInclusion p B l ρB hB M hM) ((wittCharPRestrictedFrobenius p B l ρB hB M hM) a) = (WittVector.frobenius (p := p) (R := B)) ((wittCharPFullCoefficientInclusion p B l ρB hB M hM) a) :=
    wittCharPFullCoefficient_frobenius p B l ρB hB M hM
  have hi : ∀ a : (RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM)), ((wittCharPRestrictedKernelToFull p B l ρB hB M hM) a : (WittVector p B)) = (wittCharPFullCoefficientInclusion p B l ρB hB M hM) (a : (wittCharPRestrictedSubring p B l ρB hB M hM)) := fun _ => rfl
  have hδ : ∀ a : (RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM)), (wittCharPFullCoefficientInclusion p B l ρB hB M hM) ((wittCharPRestrictedDividedFrobenius p B l ρB hB M hM) a) = (wittKernelDividedFrobenius p B) ((wittCharPRestrictedKernelToFull p B l ρB hB M hM) a) :=
    wittCharPFullCoefficient_divided p B l ρB hB M hM
  exact normalTensorEnlarged_original_readback_squares (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (WittVector p B) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) (wittCharPFullCoefficientInclusion p B l ρB hB M hM) (wittCharPFullTestCoefficientMap p A k B l ρA hA ρB hB N M hN hM f t hft) P Q (RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM)) (RingHom.ker (WittVector.constantCoeff : (WittVector p B) →+* B)) (wittCharPRestrictedFrobenius p B l ρB hB M hM) (WittVector.frobenius (p := p) (R := B)) hσ (wittCharPRestrictedDividedFrobenius p B l ρB hB M hM) (wittKernelDividedFrobenius p B) (wittCharPRestrictedKernelToFull p B l ρB hB M hM) hi hδ F D
    maps.1 maps.2 opB.1 opC.1 opB.2 opC.2 hsM.1 hsM.2.1 hsM.2.2 hsB.1 hsC.1 hsB.2.1 hsC.2.1 hsB.2.2.1 hsC.2.2.1
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPOriginalFullTestComparisonMaps_operators
#print axioms VasiuICM.wittCharPOriginalFullTestComparisonMaps_operators
