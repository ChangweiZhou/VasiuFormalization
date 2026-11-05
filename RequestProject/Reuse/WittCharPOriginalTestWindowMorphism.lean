import RequestProject.Reuse.WittCharPOriginalCanonicalTestOperators
import RequestProject.Reuse.NormalTensorEnlargedOperatorMorphism
noncomputable section
namespace VasiuICM
universe uA uK uB uL uP uP2
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρA : A →+* k) (hA : Function.Surjective ρA)
  (N : ℕ) (hN : (RingHom.ker ρA)^N = ⊥)
variable (B : Type uB) [CommRing B] [CharP B p]
  (κ : Type uL) [Field κ] [CharP κ p] [PerfectRing κ p]
  (ρB : B →+* κ) (hB : Function.Surjective ρB)
  (M : ℕ) (hM : (RingHom.ker ρB)^M = ⊥)
  (f : A →+* B) (t : k →+* κ) (hft : ρB.comp f = t.comp ρA)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρA hA N hN) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρA hA N hN) P] [Module.Projective (wittCharPRestrictedSubring p A k ρA hA N hN) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρA hA N hN)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρA hA N hN) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρA hA N hN) (Set.range D) = ⊤)

variable (P2 : Type uP2) [AddCommGroup P2] [Module (wittCharPRestrictedSubring p A k ρA hA N hN) P2]
  [Module.Finite (wittCharPRestrictedSubring p A k ρA hA N hN) P2] [Module.Projective (wittCharPRestrictedSubring p A k ρA hA N hN) P2]
  (Q2 : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P2) (hIP2 : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρA hA N hN) P2) ≤ Q2)
  (D2 : Q2 →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P2) (F2 : P2 →ₛₗ[(wittCharPRestrictedFrobenius p A k ρA hA N hN)] P2)
  (hact2 : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (v : P2) (q : Q2), (q:P2) = (a:(wittCharPRestrictedSubring p A k ρA hA N hN)) • v → D2 q = (wittCharPRestrictedDividedFrobenius p A k ρA hA N hN) a • F2 v)
  (hD2 : Submodule.span (wittCharPRestrictedSubring p A k ρA hA N hN) (Set.range D2) = ⊤)

variable (a : P →ₗ[(wittCharPRestrictedSubring p A k ρA hA N hN)] P2) (ha : ∀ q : Q, a (q:P) ∈ Q2)
  (haF : ∀ v, a (F v) = F2 (a v))
  (haD : ∀ q : Q, a (D q) = D2 ⟨a (q:P), ha q⟩)

include hact hD hact2 hD2 haF haD in
theorem wittCharPOriginalCanonicalTestOperators_window_intertwine :
    letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
    letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P2 (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q2 hIP2
    ∀ (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) (hproj2 : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P2 ⧸ Q2)),
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q2
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P2
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q2
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P2
    (∀ v, (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P P2 a) ((wittCharPOriginalCanonicalTestOperators p A k B κ ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj).1 v) = (wittCharPOriginalCanonicalTestOperators p A k B κ ρA hA ρB hB N M hN hM f t hft P2 Q2 hIP2 D2 F2 hact2 hD2 hproj2).1 ((ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P P2 a) v)) ∧
    (∀ q, (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P P2 a) ((wittCharPOriginalCanonicalTestOperators p A k B κ ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj).2 q) = (wittCharPOriginalCanonicalTestOperators p A k B κ ρA hA ρB hB N M hN hM f t hft P2 Q2 hIP2 D2 F2 hact2 hD2 hproj2).2 ((normalTensorEnlargedHodgeMorphism (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) (RingHom.ker (wittCharPRestrictedConstantCoeff p B κ ρB hB M hM)) P P2 Q Q2 a ha) q)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P2 (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q2 hIP2
  intro hproj hproj2
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q2
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P2
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q2
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P2
  have hs := wittCharPOriginalCanonicalTestOperators_spec p A k B κ ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj
  have ht := wittCharPOriginalCanonicalTestOperators_spec p A k B κ ρA hA ρB hB N M hN hM f t hft P2 Q2 hIP2 D2 F2 hact2 hD2 hproj2
  exact normalTensorEnlargedOperators_intertwine (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) (RingHom.ker (wittCharPRestrictedConstantCoeff p B κ ρB hB M hM)) P P2 Q Q2 (wittCharPRestrictedFrobenius p A k ρA hA N hN) (wittCharPRestrictedFrobenius p B κ ρB hB M hM) a ha
    F F2 D D2 (wittCharPOriginalCanonicalTestOperators p A k B κ ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj).1 (wittCharPOriginalCanonicalTestOperators p A k B κ ρA hA ρB hB N M hN hM f t hft P2 Q2 hIP2 D2 F2 hact2 hD2 hproj2).1 (wittCharPOriginalCanonicalTestOperators p A k B κ ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj).2 (wittCharPOriginalCanonicalTestOperators p A k B κ ρA hA ρB hB N M hN hM f t hft P2 Q2 hIP2 D2 F2 hact2 hD2 hproj2).2 (wittCharPRestrictedDividedFrobenius p B κ ρB hB M hM)
    hs.1 ht.1 hs.2.1 ht.2.1 hs.2.2.1 ht.2.2.1 haF haD
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPOriginalCanonicalTestOperators_window_intertwine
#print axioms VasiuICM.wittCharPOriginalCanonicalTestOperators_window_intertwine
