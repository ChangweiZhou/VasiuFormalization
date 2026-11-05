import RequestProject.Reuse.WittCharPOriginalNormalOperators
import RequestProject.Reuse.WittCharPFullTestCoefficientFrame
import RequestProject.Reuse.NormalTensorEnlargedOperatorSquares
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
theorem wittCharPOriginal_exists_fullTestOperators :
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
      Submodule.span (WittVector p B) (Set.range DT) = ⊤ := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρA hA N hN) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) P
  obtain ⟨r,s,e,hc,U,heD,heF⟩ :=
    wittCharPOriginal_exists_normalOperators p A k ρA hA N hN P Q hIP D F hact hD hproj
  have hIJ : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) ≤ Ideal.comap (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) (RingHom.ker (WittVector.constantCoeff : (WittVector p B) →+* B)) := by
    intro a ha
    exact ((wittCharPFullTestCoefficientKernelMap p A k B κ ρA hA ρB hB N M hN hM f t hft) ⟨a,ha⟩).property
  let FT := normalOriginalSourceTensorFrobenius (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) (Fin r) (Fin s) P e (WittVector.frobenius (p := p) (R := B)) (p:(WittVector p B)) U
  let DT := normalTensorEnlargedDivided (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) (RingHom.ker (WittVector.constantCoeff : (WittVector p B) →+* B)) (Fin r) (Fin s) P Q e hc hIJ (WittVector.frobenius (p := p) (R := B)) (wittKernelDividedFrobenius p B) U
  have hi : ∀ a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)), ((wittCharPFullTestCoefficientKernelMap p A k B κ ρA hA ρB hB N M hN hM f t hft) a : (WittVector p B)) = (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) (a:(wittCharPRestrictedSubring p A k ρA hA N hN)) := fun _ => rfl
  have hσ : ∀ a : (wittCharPRestrictedSubring p A k ρA hA N hN), (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) ((wittCharPRestrictedFrobenius p A k ρA hA N hN) a) = (WittVector.frobenius (p := p) (R := B)) ((wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) a) :=
    wittCharPFullTestCoefficientMap_frobenius p A k B κ ρA hA ρB hB N M hN hM f t hft
  have hδ : ∀ a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)), (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) ((wittCharPRestrictedDividedFrobenius p A k ρA hA N hN) a) = (wittKernelDividedFrobenius p B) ((wittCharPFullTestCoefficientKernelMap p A k B κ ρA hA ρB hB N M hN hM f t hft) a) :=
    wittCharPFullTestCoefficientMap_divided p A k B κ ρA hA ρB hB N M hN hM f t hft
  refine ⟨FT,DT,?_,?_,?_,?_⟩
  · intro v
    exact normalTensorArbitraryFrobenius_tmul_one (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) (Fin r) (Fin s) P e
      (wittCharPRestrictedFrobenius p A k ρA hA N hN) (WittVector.frobenius (p := p) (R := B)) (p:(wittCharPRestrictedSubring p A k ρA hA N hN)) (p:(WittVector p B)) U hσ (map_natCast (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) p) F heF v
  · intro q
    exact normalTensorEnlargedDivided_generator (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) (RingHom.ker (WittVector.constantCoeff : (WittVector p B) →+* B)) (Fin r) (Fin s) P Q e hc hIJ
      (wittCharPRestrictedFrobenius p A k ρA hA N hN) (WittVector.frobenius (p := p) (R := B)) (wittCharPRestrictedDividedFrobenius p A k ρA hA N hN) (wittKernelDividedFrobenius p B) U (wittCharPFullTestCoefficientKernelMap p A k B κ ρA hA ρB hB N M hN hM f t hft) hi hσ hδ D heD q
  · exact normalTensorEnlargedOperators_ideal_action (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) (RingHom.ker (WittVector.constantCoeff : (WittVector p B) →+* B)) (Fin r) (Fin s) P Q e hc hIJ
      (WittVector.frobenius (p := p) (R := B)) (wittKernelDividedFrobenius p B) (p:(WittVector p B)) U (wittFullKernelDivided_relation p B)
  · exact normalTensorEnlargedDivided_span (wittCharPRestrictedSubring p A k ρA hA N hN) (WittVector p B) (wittCharPFullTestCoefficientMap p A k B κ ρA hA ρB hB N M hN hM f t hft) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρA hA N hN)) (RingHom.ker (WittVector.constantCoeff : (WittVector p B) →+* B)) (Fin r) (Fin s) P Q e hc hIJ (WittVector.frobenius (p := p) (R := B)) (wittKernelDividedFrobenius p B) U
      (wittFullKernelVElement p B 1)
      (wittFullKernelDivided_VElement p B 1)

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPOriginal_exists_fullTestOperators
#print axioms VasiuICM.wittCharPOriginal_exists_fullTestOperators
