import RequestProject.Reuse.WittCharPRestrictedWindowNilFunctorPFactor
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
def consume_wittCharPRestrictedWindowNilFunctor_optional_exists_p_factor :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  wittCharPOriginalRestrictedOptionalNilpotent p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective →
    ∃ N : ℕ, 0 < N ∧ ∃ Gamma : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X),
      (((p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • (LinearMap.id : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X) →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X))).comp Gamma.toLinearMap = (((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn N).app X) : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X)).toLinearMap) ∧
      ∀ T : AugmentationNilAlgebra.{uA,uX} A, (((wittCharPRestrictedWindowNilFunctor.{uA,uK,uX,max uA uP} p A k ρ hρ n hn).map (X := X) (Y := ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X)) (((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn N).app X) : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X))).app T).hom = p • (((wittCharPRestrictedWindowNilFunctor.{uA,uK,uX,max uA uP} p A k ρ hρ n hn).map Gamma).app T).hom := wittCharPRestrictedWindowNilFunctor_optional_exists_p_factor p A k ρ hρ n hn X
def reconstruct_factor_hom (N : ℕ) (Gamma : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X)) : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X) where
  toLinearMap := Gamma.toLinearMap
  preserves_hodge := Gamma.preserves_hodge
  frobenius_comm := Gamma.frobenius_comm
  divided_comm := Gamma.divided_comm
example (N : ℕ) (Gamma : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X)) :
  reconstruct_factor_hom p A k ρ hρ n hn X N Gamma = Gamma := rfl
example (N : ℕ) (Gamma : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X)) :
  (wittCharPRestrictedWindowNilFunctor.{uA,uK,uX,max uA uP} p A k ρ hρ n hn).map Gamma = ({
    app := fun T => ((wittCharPRestrictedWindowNilFunctor.{uA,uK,uX,max uA uP} p A k ρ hρ n hn).map Gamma).app T
    naturality := fun {_T _U} f => ((wittCharPRestrictedWindowNilFunctor.{uA,uK,uX,max uA uP} p A k ρ hρ n hn).map Gamma).naturality f } : (wittCharPRestrictedWindowNilFunctor.{uA,uK,uX,max uA uP} p A k ρ hρ n hn).obj X ⟶ (wittCharPRestrictedWindowNilFunctor.{uA,uK,uX,max uA uP} p A k ρ hρ n hn).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X)) := rfl
example (N : ℕ) (Gamma : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X)) (T : AugmentationNilAlgebra.{uA,uX} A)
  (h : (((wittCharPRestrictedWindowNilFunctor.{uA,uK,uX,max uA uP} p A k ρ hρ n hn).map (X := X) (Y := ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X)) (((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn N).app X) : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X))).app T).hom = p • (((wittCharPRestrictedWindowNilFunctor.{uA,uK,uX,max uA uP} p A k ρ hρ n hn).map Gamma).app T).hom) : (((wittCharPRestrictedWindowNilFunctor.{uA,uK,uX,max uA uP} p A k ρ hρ n hn).map (X := X) (Y := ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X)) (((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn N).app X) : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X))).app T).hom = p • (((wittCharPRestrictedWindowNilFunctor.{uA,uK,uX,max uA uP} p A k ρ hρ n hn).map Gamma).app T).hom := h
end VasiuICM
