import RequestProject.Reuse.WittCharPRestrictedFrobeniusWindowIterationIdentification
import RequestProject.Reuse.WittCharPOriginalRestrictedVerschiebungPRange
import RequestProject.Reuse.ProjectiveScalarDivisibilityLift
noncomputable section
namespace VasiuICM
universe uA uK uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)))
theorem wittCharPRestrictedFrobeniusWindowNatTransIterate_exists_linear_p_factor :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  wittCharPOriginalRestrictedOptionalNilpotent p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective →
    ∃ j : ℕ, 0 < j ∧ ∃ gamma : X →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X),
      ((p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • (LinearMap.id : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X) →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X))).comp gamma = ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).app X).toLinearMap := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  intro hnil
  obtain ⟨j, hj, hrange⟩ := wittCharPOriginalRestrictedOptionalNilpotent_exists_p_range p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective hnil
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) j) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) j) X
  obtain ⟨h, hh⟩ := projectiveScalarDivisibilityLift_exists (wittCharPRestrictedSubring p A k ρ hρ n hn) X (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) j) X) (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) (wittCharPOriginalRestrictedVerschiebungIterate p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective j) hrange
  refine ⟨j, hj, (wittCharPRestrictedFrobeniusWindowIterationCarrierEquiv p A k ρ hρ n hn X j).symm.toLinearMap.comp h, ?_⟩
  apply LinearMap.ext
  intro x
  apply (wittCharPRestrictedFrobeniusWindowIterationCarrierEquiv p A k ρ hρ n hn X j).injective
  change (wittCharPRestrictedFrobeniusWindowIterationCarrierEquiv p A k ρ hρ n hn X j) ((p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • ((wittCharPRestrictedFrobeniusWindowIterationCarrierEquiv p A k ρ hρ n hn X j).symm (h x))) = (wittCharPRestrictedFrobeniusWindowIterationCarrierEquiv p A k ρ hρ n hn X j) (((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).app X).toLinearMap x)
  rw [map_smul, LinearEquiv.apply_symm_apply]
  have hhx : (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • h x = (wittCharPOriginalRestrictedVerschiebungIterate p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective j) x := DFunLike.congr_fun hh x
  exact hhx.trans (wittCharPRestrictedFrobeniusWindowNatTransIterate_carrier p A k ρ hρ n hn X j x).symm
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPRestrictedFrobeniusWindowNatTransIterate_exists_linear_p_factor
#print axioms VasiuICM.wittCharPRestrictedFrobeniusWindowNatTransIterate_exists_linear_p_factor
