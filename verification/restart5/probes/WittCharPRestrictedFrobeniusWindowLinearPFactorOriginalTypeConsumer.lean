import RequestProject.Reuse.WittCharPRestrictedFrobeniusWindowLinearPFactor
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uA uK uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)))
def consume_wittCharPRestrictedFrobeniusWindowNatTransIterate_exists_linear_p_factor :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  wittCharPOriginalRestrictedOptionalNilpotent p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective →
    ∃ j : ℕ, 0 < j ∧ ∃ gamma : X →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X),
      ((p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • (LinearMap.id : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X) →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X))).comp gamma = ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).app X).toLinearMap := wittCharPRestrictedFrobeniusWindowNatTransIterate_exists_linear_p_factor p A k ρ hρ n hn X
end VasiuICM
