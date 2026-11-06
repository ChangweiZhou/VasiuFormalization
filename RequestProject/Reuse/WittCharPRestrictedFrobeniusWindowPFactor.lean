import RequestProject.Reuse.WittCharPRestrictedFrobeniusWindowNestedPFactor
import RequestProject.Reuse.CategoricalDependentIterationTripleBlock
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
theorem wittCharPRestrictedFrobeniusWindow_optional_exists_p_factor :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  wittCharPOriginalRestrictedOptionalNilpotent p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective →
    ∃ N : ℕ, 0 < N ∧ ∃ Gamma : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X),
      ((p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • (LinearMap.id : ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X) →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn N).obj X))).comp Gamma.toLinearMap =
        ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn N).app X).toLinearMap := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  intro hnil
  obtain ⟨j, m, hj, hm, a, ha, gamma, hlinear, hfactor⟩ :=
    wittCharPRestrictedFrobeniusWindow_optional_exists_nested_p_factor p A k ρ hρ n hn X hnil
  let E := dependentEndofunctorIterateTripleBlockIso (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn) m j X
  refine ⟨(m+m)+j, lt_of_lt_of_le hj (Nat.le_add_left j (m+m)), gamma ≫ E.inv, ?_⟩
  apply LinearMap.ext
  intro x
  have hx : (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • gamma.toLinearMap x = (((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).app X) ≫ (wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn m).app X) ≫ (wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).map ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn m).app X))).toLinearMap x :=
    DFunLike.congr_fun hfactor x
  change (p : (wittCharPRestrictedSubring p A k ρ hρ n hn)) • E.inv.toLinearMap (gamma.toLinearMap x) = ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn ((m+m)+j)).app X).toLinearMap x
  rw [← E.inv.toLinearMap.map_smul, hx]
  have he : ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn ((m+m)+j)).app X) = (((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn j).app X) ≫ (wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn m).app X) ≫ (wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn j).map ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).map ((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn m).app X))) ≫ E.inv :=
    dependentNatTransIterate_tripleBlock_app_inv (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn) (wittCharPRestrictedFrobeniusWindowNatTrans p A k ρ hρ n hn) m j X
  exact (congrArg (fun u : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn ((m+m)+j)).obj X) => u.toLinearMap x) he).symm
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPRestrictedFrobeniusWindow_optional_exists_p_factor
#print axioms VasiuICM.wittCharPRestrictedFrobeniusWindow_optional_exists_p_factor
