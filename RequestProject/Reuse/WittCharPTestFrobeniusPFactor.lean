import RequestProject.Reuse.WittCharPRestrictedWindowNilFunctorPFactor
import RequestProject.Reuse.WittCharPFrobeniusNilThetaIterationFrobenius
noncomputable section
namespace VasiuICM
open CategoryTheory TensorProduct
universe uA uK uT uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
theorem wittCharPTestFrobenius_optional_exists_p_factor (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  wittCharPOriginalRestrictedOptionalNilpotent p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective →
    ∃ j : ℕ, 0 < j ∧ ∃ Gamma : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate.{uA,uK,uP} p A k ρ hρ n hn j).obj X),
      ((((p : (wittCharPRestrictedSubring p A k ρ hρ n hn))) • (LinearMap.id : ((wittCharPRestrictedFrobeniusWindowFunctorIterate.{uA,uK,uP} p A k ρ hρ n hn j).obj X) →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] ((wittCharPRestrictedFrobeniusWindowFunctorIterate.{uA,uK,uP} p A k ρ hρ n hn j).obj X))).comp Gamma.toLinearMap = ((wittCharPRestrictedFrobeniusWindowNatTransIterate.{uA,uK,uP} p A k ρ hρ n hn j).app X).toLinearMap) ∧ ∃ beta : (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X ⟶ (dependentEndofunctorIterate (AugmentationNilAlgebra.{uA,uT} A) (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) j) ⋙ (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X,
        beta = (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).map (X := X) (Y := ((wittCharPRestrictedFrobeniusWindowFunctorIterate.{uA,uK,uP} p A k ρ hρ n hn j).obj X)) Gamma ≫ (wittCharPFrobeniusNilThetaIterateIso.{uA,uK,uT,uP} p A k ρ hρ n hn j X).inv ∧
        ∀ T : AugmentationNilAlgebra.{uA,uT} A, (((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X).map ((dependentNatTransIterate (AugmentationNilAlgebra.{uA,uT} A) (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) (VasiuFrobeniusNilTest.frobeniusNatTrans.{uA,uT} A p) j).app T)).hom = p • (beta.app T).hom := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  intro hnil
  obtain ⟨j, hj, Gamma, hlinear, hcomponent⟩ :=
    wittCharPRestrictedWindowNilFunctor_optional_exists_p_factor.{uA,uK,uP,uT} p A k ρ hρ n hn X hnil
  let beta : (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X ⟶ (dependentEndofunctorIterate (AugmentationNilAlgebra.{uA,uT} A) (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) j) ⋙ (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X := (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).map (X := X) (Y := ((wittCharPRestrictedFrobeniusWindowFunctorIterate.{uA,uK,uP} p A k ρ hρ n hn j).obj X)) Gamma ≫ (wittCharPFrobeniusNilThetaIterateIso.{uA,uK,uT,uP} p A k ρ hρ n hn j X).inv
  refine ⟨j, hj, Gamma, hlinear, beta, rfl, ?_⟩
  intro T
  apply AddMonoidHom.ext
  intro z
  have htransport := congrArg (fun f => f.hom z)
    (wittCharPFrobeniusNilThetaIterate_frobenius_app.{uA,uK,uT,uP} p A k ρ hρ n hn j X T)
  have hp := DFunLike.congr_fun (hcomponent T) z
  have hi := congrArg (fun f => f.hom ((((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X).map ((dependentNatTransIterate (AugmentationNilAlgebra.{uA,uT} A) (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) (VasiuFrobeniusNilTest.frobeniusNatTrans.{uA,uT} A p) j).app T)).hom z))
    (NatTrans.congr_app (wittCharPFrobeniusNilThetaIterateIso.{uA,uK,uT,uP} p A k ρ hρ n hn j X).hom_inv_id T)
  change ((wittCharPFrobeniusNilThetaIterateIso.{uA,uK,uT,uP} p A k ρ hρ n hn j X).inv.app T).hom (((wittCharPFrobeniusNilThetaIterateIso.{uA,uK,uT,uP} p A k ρ hρ n hn j X).hom.app T).hom ((((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X).map ((dependentNatTransIterate (AugmentationNilAlgebra.{uA,uT} A) (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) (VasiuFrobeniusNilTest.frobeniusNatTrans.{uA,uT} A p) j).app T)).hom z)) = (((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X).map ((dependentNatTransIterate (AugmentationNilAlgebra.{uA,uT} A) (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) (VasiuFrobeniusNilTest.frobeniusNatTrans.{uA,uT} A p) j).app T)).hom z at hi
  have hc := congrArg (fun y => ((wittCharPFrobeniusNilThetaIterateIso.{uA,uK,uT,uP} p A k ρ hρ n hn j X).inv.app T).hom y) (htransport.symm.trans hp)
  change (((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X).map ((dependentNatTransIterate (AugmentationNilAlgebra.{uA,uT} A) (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) (VasiuFrobeniusNilTest.frobeniusNatTrans.{uA,uT} A p) j).app T)).hom z = p • (((wittCharPFrobeniusNilThetaIterateIso.{uA,uK,uT,uP} p A k ρ hρ n hn j X).inv.app T).hom ((((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).map Gamma).app T).hom z))
  calc
    _ = ((wittCharPFrobeniusNilThetaIterateIso.{uA,uK,uT,uP} p A k ρ hρ n hn j X).inv.app T).hom (((wittCharPFrobeniusNilThetaIterateIso.{uA,uK,uT,uP} p A k ρ hρ n hn j X).hom.app T).hom ((((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X).map ((dependentNatTransIterate (AugmentationNilAlgebra.{uA,uT} A) (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) (VasiuFrobeniusNilTest.frobeniusNatTrans.{uA,uT} A p) j).app T)).hom z)) := hi.symm
    _ = ((wittCharPFrobeniusNilThetaIterateIso.{uA,uK,uT,uP} p A k ρ hρ n hn j X).inv.app T).hom (p • ((((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).map Gamma).app T).hom z)) := hc
    _ = _ := map_nsmul ((wittCharPFrobeniusNilThetaIterateIso.{uA,uK,uT,uP} p A k ρ hρ n hn j X).inv.app T).hom p _
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPTestFrobenius_optional_exists_p_factor
#print axioms VasiuICM.wittCharPTestFrobenius_optional_exists_p_factor
