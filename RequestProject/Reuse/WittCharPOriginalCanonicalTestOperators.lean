import RequestProject.Reuse.WittCharPOriginalTestUnique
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
def wittCharPOriginalCanonicalTestOperators :
    letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
    Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q) →
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
    (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P →ₛₗ[(wittCharPRestrictedFrobenius p B κ ρB hB M hM)] ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P) × (↥((LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q P Q.subtype) ⊔
      (RingHom.ker (wittCharPRestrictedConstantCoeff p B κ ρB hB M hM)) • (⊤ : Submodule (wittCharPRestrictedSubring p B κ ρB hB M hM) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P))) : Submodule (wittCharPRestrictedSubring p B κ ρB hB M hM) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P))
      →ₛₗ[(wittCharPRestrictedFrobenius p B κ ρB hB M hM)] ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
  exact Classical.choose (wittCharPOriginal_existsUnique_testOperators p A k B κ ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj).exists

include hact hD in
theorem wittCharPOriginalCanonicalTestOperators_spec :
    letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
    (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
    
    let op := wittCharPOriginalCanonicalTestOperators p A k B κ ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj;

      (∀ v : P, op.1 (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P 1 v) = ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P 1 (F v)) ∧
      (∀ q : Q, op.2 (normalTensorEnlargedHodgeGenerator (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) (RingHom.ker (wittCharPRestrictedConstantCoeff p B κ ρB hB M hM)) P Q q) =
        ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P 1 (D q)) ∧
      (∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p B κ ρB hB M hM))) (v : ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P) (q : ↥((LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q P Q.subtype) ⊔
      (RingHom.ker (wittCharPRestrictedConstantCoeff p B κ ρB hB M hM)) • (⊤ : Submodule (wittCharPRestrictedSubring p B κ ρB hB M hM) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P))) : Submodule (wittCharPRestrictedSubring p B κ ρB hB M hM) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P))),
        (q : ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P) = (a:(wittCharPRestrictedSubring p B κ ρB hB M hM)) • v → op.2 q = (wittCharPRestrictedDividedFrobenius p B κ ρB hB M hM) a • op.1 v) ∧
      Submodule.span (wittCharPRestrictedSubring p B κ ρB hB M hM) (Set.range op.2) = ⊤ := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
  exact Classical.choose_spec (wittCharPOriginal_existsUnique_testOperators p A k B κ ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj).exists

end VasiuICM
