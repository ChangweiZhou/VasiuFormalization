import RequestProject.Reuse.WittCharPRestrictedFrobeniusWindowPFactor
import RequestProject.Reuse.WittCharPRestrictedWindowNilFunctorNsmul
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uA uK uP uX
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)))
theorem wittCharPRestrictedWindowNilFunctor_optional_exists_p_factor :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  wittCharPOriginalRestrictedOptionalNilpotent p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective →
    ∃ N : ℕ, 0 < N ∧ ∃ Gamma : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X),
      (((p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • (LinearMap.id : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X) →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X))).comp Gamma.toLinearMap = (((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn N).app X) : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X)).toLinearMap) ∧
      ∀ T : AugmentationNilAlgebra.{uA,uX} A, (((wittCharPRestrictedWindowNilFunctor.{uA,uK,uX,max uA uP} p A k ρ hρ n hn).map (X := X) (Y := ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X)) (((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn N).app X) : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X))).app T).hom = p • (((wittCharPRestrictedWindowNilFunctor.{uA,uK,uX,max uA uP} p A k ρ hρ n hn).map Gamma).app T).hom := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  intro hnil
  obtain ⟨N, hN, Gamma, hfactor⟩ :=
    wittCharPRestrictedFrobeniusWindow_optional_exists_p_factor p A k ρ hρ n hn X hnil
  refine ⟨N, hN, Gamma, hfactor, ?_⟩
  intro T
  have hfg : (((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn N).app X) : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X)).toLinearMap = p • Gamma.toLinearMap := by
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul] using!
      (DFunLike.congr_fun hfactor x).symm
  exact wittCharPRestrictedWindowNilFunctor_map_app_nsmul_of_eq p A k ρ hρ n hn X ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X)
    Gamma (((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn N).app X) : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X)) p hfg T
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPRestrictedWindowNilFunctor_optional_exists_p_factor
#print axioms VasiuICM.wittCharPRestrictedWindowNilFunctor_optional_exists_p_factor
