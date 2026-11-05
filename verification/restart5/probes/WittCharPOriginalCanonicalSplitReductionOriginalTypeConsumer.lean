import RequestProject.Reuse.WittCharPOriginalCanonicalSplitReduction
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
  (g : B →+* A) (s : l →+* k) (hgs : ρA.comp g = s.comp ρB)

variable (hgf : g.comp f = RingHom.id A)

variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρA hA N hN) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρA hA N hN) P] [Module.Projective (wittCharPRestrictedSubring p A k ρA hA N hN) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρA hA N hN)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρA hA N hN) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρA hA N hN) (Set.range D) = ⊤)

include hgf in
theorem consumer_wittCharPRestrictedCompositeMap_identity : (wittCharPRestrictedMap p A k A k ρA hA ρA hA N N hN hN (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l A k ρA ρB ρA f t hft g s hgs)) = RingHom.id (wittCharPRestrictedSubring p A k ρA hA N hN) := by
  exact wittCharPRestrictedCompositeMap_identity p A k B l ρA hA ρB N hN f t hft g s hgs hgf

include hact hD in
theorem consumer_wittCharPOriginalCanonicalSplitReduction_compare :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedMap p A k A k ρA hA ρA hA N N hN hN (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l A k ρA ρB ρA f t hft g s hgs)) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedMap p A k A k ρA hA ρA hA N N hN hN (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l A k ρA ρB ρA f t hft g s hgs)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedMap p A k A k ρA hA ρA hA N N hN hN (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l A k ρA ρB ρA f t hft g s hgs)) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedMap p A k A k ρA hA ρA hA N N hN hN (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l A k ρA ρB ρA f t hft g s hgs)) P;
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  let maps := wittCharPOriginalCanonicalTestMaps p A k B l A k ρA hA ρB hB ρA hA N M N hN hM hN f t hft g s hgs P Q hIP D F hact hD hproj;
  ∀ x : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P), ringHomTensorIdentityEquiv (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedMap p A k A k ρA hA ρA hA N N hN hN (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l A k ρA ρB ρA f t hft g s hgs)) (wittCharPRestrictedCompositeMap_identity p A k B l ρA hA ρB N hN f t hft g s hgs hgf) P (maps.1 x) =
    splitRingReductionTensorToModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN g s hgs) (wittCharPRestrictedMap_retraction p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf) P x := by
  exact wittCharPOriginalCanonicalSplitReduction_compare p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf P Q hIP D F hact hD

include hact hD in
theorem consumer_wittCharPOriginalCanonicalSplitReduction_zero_iff :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedMap p A k A k ρA hA ρA hA N N hN hN (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l A k ρA ρB ρA f t hft g s hgs)) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedMap p A k A k ρA hA ρA hA N N hN hN (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l A k ρA ρB ρA f t hft g s hgs)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedMap p A k A k ρA hA ρA hA N N hN hN (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l A k ρA ρB ρA f t hft g s hgs)) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedMap p A k A k ρA hA ρA hA N N hN hN (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l A k ρA ρB ρA f t hft g s hgs)) P;
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  let maps := wittCharPOriginalCanonicalTestMaps p A k B l A k ρA hA ρB hB ρA hA N M N hN hM hN f t hft g s hgs P Q hIP D F hact hD hproj;
  ∀ x : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P), maps.1 x = 0 ↔ splitRingReductionTensorToModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN g s hgs) (wittCharPRestrictedMap_retraction p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf) P x = 0 := by
  exact wittCharPOriginalCanonicalSplitReduction_zero_iff p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf P Q hIP D F hact hD

include hact hD in
theorem consumer_wittCharPOriginalCanonicalSplitReduction_kernel_operators :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedMap p A k A k ρA hA ρA hA N N hN hN (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l A k ρA ρB ρA f t hft g s hgs)) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedMap p A k A k ρA hA ρA hA N N hN hN (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l A k ρA ρB ρA f t hft g s hgs)) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedMap p A k A k ρA hA ρA hA N N hN hN (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l A k ρA ρB ρA f t hft g s hgs)) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedMap p A k A k ρA hA ρA hA N N hN hN (g.comp f) (s.comp t) (wittTestResidueSquare_comp A k B l A k ρA ρB ρA f t hft g s hgs)) P;
  letI := Module.compHom (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft);
  let maps := wittCharPOriginalCanonicalTestMaps p A k B l A k ρA hA ρB hB ρA hA N M N hN hM hN f t hft g s hgs P Q hIP D F hact hD hproj;
  let opB := wittCharPOriginalCanonicalTestOperators p A k B l ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj;
  (∀ x : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P), (splitRingReductionTensorToModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN g s hgs) (wittCharPRestrictedMap_retraction p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf) P) x = 0 → (splitRingReductionTensorToModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN g s hgs) (wittCharPRestrictedMap_retraction p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf) P) (opB.1 x) = 0) ∧
  (∀ q : ((LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM)) • (⊤ : Submodule (wittCharPRestrictedSubring p B l ρB hB M hM) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P))) : Submodule (wittCharPRestrictedSubring p B l ρB hB M hM) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P)), (splitRingReductionTensorToModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN g s hgs) (wittCharPRestrictedMap_retraction p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf) P) (q : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P)) = 0 → (splitRingReductionTensorToModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN g s hgs) (wittCharPRestrictedMap_retraction p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf) P) (opB.2 q) = 0) ∧
  (∀ q : ((LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) Q P Q.subtype) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p B l ρB hB M hM)) • (⊤ : Submodule (wittCharPRestrictedSubring p B l ρB hB M hM) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P))) : Submodule (wittCharPRestrictedSubring p B l ρB hB M hM) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P)), (splitRingReductionTensorToModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN g s hgs) (wittCharPRestrictedMap_retraction p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf) P) (q : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P)) = 0 → (splitRingReductionTensorToModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) (wittCharPRestrictedMap p B l A k ρB hB ρA hA M N hM hN g s hgs) (wittCharPRestrictedMap_retraction p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf) P) (opB.2 q - (q : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B l ρB hB M hM) (wittCharPRestrictedMap p A k B l ρA hA ρB hB N M hN hM f t hft) P))) = 0) := by
  exact wittCharPOriginalCanonicalSplitReduction_kernel_operators p A k B l ρA hA ρB hB N M hN hM f t hft g s hgs hgf P Q hIP D F hact hD

end VasiuICM
