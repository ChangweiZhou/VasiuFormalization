import RequestProject.Reuse.WittCharPOriginalFullNormalOperators
import RequestProject.Reuse.RingHomTensorLinearEquiv
import RequestProject.Reuse.IdealNormalVerschiebungLinearization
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
theorem wittCharPOriginal_exists_fullWittVerschiebung :
    letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
    (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
    letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
    ∃ V : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) →ₗ[(WittVector p A)] (ringHomTensorCarrier (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)),
      (∀ (a : (WittVector p A)) (q : ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)))), V (a • (wittCharPOriginalFullWittOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj).2 q) = ringHomTensorTmul (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) a (q : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P))) ∧
      (∀ (a : (WittVector p A)) (x : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)), V (a • (wittCharPOriginalFullWittOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj).1 x) = (p : (WittVector p A)) • ringHomTensorTmul (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) a x) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  obtain ⟨r,s,c,cQ,U,hcoe,hFc,hDc⟩ :=
    wittCharPOriginalFullWittOperators_exists_normalCoordinates p A k ρ hρ n hn P Q hIP D F hact hD hproj
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) ((Fin r → (WittVector p A)) × (Fin s → (WittVector p A)))
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) ((Fin r → (WittVector p A)) × (Fin s → (WittVector p A)))
  let T := ringHomTensorLinearEquiv (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) ((Fin r → (WittVector p A)) × (Fin s → (WittVector p A))) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) c.symm
  let Vc := idealNormalVerschiebungLinearization (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (Fin r) (Fin s) (p : (WittVector p A)) U
  let V : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) →ₗ[(WittVector p A)] (ringHomTensorCarrier (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)) := T.toLinearMap.comp (Vc.comp c.toLinearMap)
  have hDcV : ∀ (a : (WittVector p A)) (q : (LinearMap.range (idealNormalInclusion (WittVector p A) (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) (Fin r) (Fin s)))),
      Vc (a • idealNormalSubmoduleDivided (WittVector p A) (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) (WittVector.frobenius (p := p) (R := A)) (wittKernelDividedFrobenius p A) (Fin r) (Fin s) U q) =
        ringHomTensorTmul (WittVector p A) (WittVector p A) (WittVector.frobenius (p := p) (R := A)) ((Fin r → (WittVector p A)) × (Fin s → (WittVector p A))) a (q : ((Fin r → (WittVector p A)) × (Fin s → (WittVector p A)))) := by
    intro a q
    obtain ⟨v, rfl⟩ := (idealNormalCoordinateEquiv (WittVector p A) (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) (Fin r) (Fin s)).surjective q
    rw [idealNormalSubmoduleDivided_coordinate]
    exact idealNormalVerschiebungLinearization_divided (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (Fin r) (Fin s) (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) (wittKernelDividedFrobenius p A)
      (p : (WittVector p A)) (wittFullKernelDivided_relation p A) U a v
  refine ⟨V, ?_, ?_⟩
  · intro a q
    dsimp only [V, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_ofClass]
    erw [c.map_smul, hDc, hDcV]
    erw [ringHomTensorLinearEquiv_tmul]
    congr 1
    rw [hcoe]
    exact c.symm_apply_apply _
  · intro a x
    dsimp only [V, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_ofClass]
    erw [c.map_smul, hFc]
    rw [idealNormalVerschiebungLinearization_frobenius]
    erw [T.map_smul, ringHomTensorLinearEquiv_tmul]
    rw [c.symm_apply_apply]
end VasiuICM
