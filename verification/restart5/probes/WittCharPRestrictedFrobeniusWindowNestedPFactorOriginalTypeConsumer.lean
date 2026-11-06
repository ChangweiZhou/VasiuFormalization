import RequestProject.Reuse.WittCharPRestrictedFrobeniusWindowNestedPFactor
set_option pp.universes true
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uA uK uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)))
def consume_wittCharPRestrictedFrobeniusWindow_optional_exists_nested_p_factor :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  wittCharPOriginalRestrictedOptionalNilpotent p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective →
    ∃ j m : ℕ, 0 < j ∧ 0 < m ∧ ∃ a : X →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X),
      ((p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • (LinearMap.id : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X) →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj X))).comp a = ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).app X).toLinearMap ∧
      ∃ gamma : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X))),
        gamma.toLinearMap = ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).map ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn m).app X))).toLinearMap.comp (((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn m).app X)).toLinearMap.comp a) ∧
        ((p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • (LinearMap.id : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X))) →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X))))).comp gamma.toLinearMap =
          (((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).app X) ≫ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn m).app X)) ≫ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).map ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn m).app X)))).toLinearMap := wittCharPRestrictedFrobeniusWindow_optional_exists_nested_p_factor p A k ρ hρ n hn X
def reconstruct_nested_factor_hom (j m : ℕ) (gamma : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X)))) : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X))) := {
  toLinearMap := gamma.toLinearMap
  preserves_hodge := gamma.preserves_hodge
  frobenius_comm := gamma.frobenius_comm
  divided_comm := gamma.divided_comm }

theorem consume_nested_factor_hom_body (j m : ℕ) (gamma : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X)))) :
  gamma = ({
    toLinearMap := gamma.toLinearMap
    preserves_hodge := gamma.preserves_hodge
    frobenius_comm := gamma.frobenius_comm
    divided_comm := gamma.divided_comm } : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X)))) := by
  rfl
end VasiuICM
