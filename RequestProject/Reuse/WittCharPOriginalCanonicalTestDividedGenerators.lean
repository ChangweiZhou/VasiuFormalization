import RequestProject.Reuse.WittCharPOriginalCanonicalTestOperators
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
theorem wittCharPOriginalCanonicalTestDivided_hodge_tmul :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
  ∀ (z : (wittCharPRestrictedSubring p B κ ρB hB M hM)) (q : Q) (h : ↥((LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q P Q.subtype)) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p B κ ρB hB M hM)) • (⊤ : Submodule (wittCharPRestrictedSubring p B κ ρB hB M hM) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P)))), (h : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P)) = (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P z (q:P)) →
    (wittCharPOriginalCanonicalTestOperators p A k B κ ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj).2 h = (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P ((wittCharPRestrictedFrobenius p B κ ρB hB M hM) z) (D q)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
  intro z q h hh
  have hs := wittCharPOriginalCanonicalTestOperators_spec p A k B κ ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj
  have he : h = z • (normalTensorEnlargedHodgeGenerator (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) (RingHom.ker (wittCharPRestrictedConstantCoeff p B κ ρB hB M hM)) P Q q) := by
    apply Subtype.ext
    change (h : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P)) = z • (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P 1 (q:P))
    rw [hh]
    change (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P z (q:P)) = (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P (z * 1) (q:P))
    rw [mul_one]
  rw [he, map_smulₛₗ, hs.2.1]
  change (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P (((wittCharPRestrictedFrobenius p B κ ρB hB M hM) z) * 1) (D q)) = (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P ((wittCharPRestrictedFrobenius p B κ ρB hB M hM) z) (D q))
  rw [mul_one]

include hact hD in
theorem wittCharPOriginalCanonicalTestDivided_ideal_tmul :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρA hA N hN) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN))) (P ⧸ Q)) →
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
  ∀ (z : (RingHom.ker (wittCharPRestrictedConstantCoeff p B κ ρB hB M hM))) (v : P) (h : ↥((LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q P Q.subtype)) ⊔ (RingHom.ker (wittCharPRestrictedConstantCoeff p B κ ρB hB M hM)) • (⊤ : Submodule (wittCharPRestrictedSubring p B κ ρB hB M hM) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P)))), (h : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P)) = (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P (z : (wittCharPRestrictedSubring p B κ ρB hB M hM)) v) →
    (wittCharPOriginalCanonicalTestOperators p A k B κ ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj).2 h = (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P ((wittCharPRestrictedDividedFrobenius p B κ ρB hB M hM) z) (F v)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
  intro z v h hh
  have hs := wittCharPOriginalCanonicalTestOperators_spec p A k B κ ρA hA ρB hB N M hN hM f t hft P Q hIP D F hact hD hproj
  have he : (h : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P)) = (z : (wittCharPRestrictedSubring p B κ ρB hB M hM)) • (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P 1 v) := by
    rw [hh]
    change (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P (z : (wittCharPRestrictedSubring p B κ ρB hB M hM)) v) = (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P ((z : (wittCharPRestrictedSubring p B κ ρB hB M hM)) * 1) v)
    rw [mul_one]
  rw [hs.2.2.1 z (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P 1 v) h he, hs.1]
  change (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P (((wittCharPRestrictedDividedFrobenius p B κ ρB hB M hM) z) * 1) (F v)) = (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρA hA N hN) (wittCharPRestrictedSubring p B κ ρB hB M hM) (wittCharPRestrictedMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P ((wittCharPRestrictedDividedFrobenius p B κ ρB hB M hM) z) (F v))
  rw [mul_one]

end VasiuICM
