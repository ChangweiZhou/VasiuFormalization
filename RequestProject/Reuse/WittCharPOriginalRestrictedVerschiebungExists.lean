import RequestProject.Reuse.WittCharPOriginalNormalOperators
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
theorem wittCharPOriginal_exists_restrictedVerschiebung :
    letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
    (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
    ∃ V : P →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P),
      (∀ (a : (wittCharPRestrictedSubring p A k ρ hρ n hn)) (q : Q), V (a • D q) = ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P a (q : P)) ∧
      (∀ (a : (wittCharPRestrictedSubring p A k ρ hρ n hn)) (x : P), V (a • F x) = (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P a x) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  obtain ⟨r,s,e,hc,U,heD,heF⟩ :=
    wittCharPOriginal_exists_normalOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) ((Fin r → (wittCharPRestrictedSubring p A k ρ hρ n hn)) × (Fin s → (wittCharPRestrictedSubring p A k ρ hρ n hn)))
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) ((Fin r → (wittCharPRestrictedSubring p A k ρ hρ n hn)) × (Fin s → (wittCharPRestrictedSubring p A k ρ hρ n hn)))
  let T := ringHomTensorLinearEquiv (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) ((Fin r → (wittCharPRestrictedSubring p A k ρ hρ n hn)) × (Fin s → (wittCharPRestrictedSubring p A k ρ hρ n hn))) P e
  let Vc := idealNormalVerschiebungLinearization (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (Fin r) (Fin s) (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) U
  let V : P →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) := T.toLinearMap.comp (Vc.comp e.symm.toLinearMap)
  have hDcV : ∀ (a : (wittCharPRestrictedSubring p A k ρ hρ n hn)) (q : (LinearMap.range (idealNormalInclusion (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (Fin r) (Fin s)))),
      Vc (a • idealNormalSubmoduleDivided (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) (Fin r) (Fin s) U q) =
        ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) ((Fin r → (wittCharPRestrictedSubring p A k ρ hρ n hn)) × (Fin s → (wittCharPRestrictedSubring p A k ρ hρ n hn))) a (q : ((Fin r → (wittCharPRestrictedSubring p A k ρ hρ n hn)) × (Fin s → (wittCharPRestrictedSubring p A k ρ hρ n hn)))) := by
    intro a q
    obtain ⟨v, rfl⟩ := (idealNormalCoordinateEquiv (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (Fin r) (Fin s)).surjective q
    rw [idealNormalSubmoduleDivided_coordinate]
    exact idealNormalVerschiebungLinearization_divided (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (Fin r) (Fin s) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)
      (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) (wittCharPRestrictedDividedFrobenius_relation p A k ρ hρ n hn) U a v
  refine ⟨V, ?_, ?_⟩
  · intro a q
    obtain ⟨q0, rfl⟩ := (normalCoordinateSubmoduleEquiv (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (Fin r) (Fin s) Q e hc).surjective q
    rw [← heD]
    dsimp only [V, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_ofClass]
    erw [e.symm.map_smul, e.symm_apply_apply, hDcV, ringHomTensorLinearEquiv_tmul]
    rw [normalCoordinateSubmoduleEquiv_coe]
  · intro a x
    obtain ⟨v, rfl⟩ := e.surjective x
    rw [← heF]
    dsimp only [V, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_ofClass]
    erw [e.symm.map_smul, e.symm_apply_apply]
    rw [idealNormalVerschiebungLinearization_frobenius]
    erw [T.map_smul, ringHomTensorLinearEquiv_tmul]
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPOriginal_exists_restrictedVerschiebung
#print axioms VasiuICM.wittCharPOriginal_exists_restrictedVerschiebung
