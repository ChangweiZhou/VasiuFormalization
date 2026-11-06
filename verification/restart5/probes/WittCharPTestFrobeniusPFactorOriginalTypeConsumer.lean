import RequestProject.Reuse.WittCharPTestFrobeniusPFactor
noncomputable section
namespace VasiuICM
open CategoryTheory TensorProduct
universe uA uK uT uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
theorem consume_factor (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  wittCharPOriginalRestrictedOptionalNilpotent p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective →
    ∃ j : ℕ, 0 < j ∧ ∃ Gamma : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate.{uA,uK,uP} p A k ρ hρ n hn j).obj X),
      ((((p : (wittCharPRestrictedSubring p A k ρ hρ n hn))) • (LinearMap.id : ((wittCharPRestrictedFrobeniusWindowFunctorIterate.{uA,uK,uP} p A k ρ hρ n hn j).obj X) →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] ((wittCharPRestrictedFrobeniusWindowFunctorIterate.{uA,uK,uP} p A k ρ hρ n hn j).obj X))).comp Gamma.toLinearMap = ((wittCharPRestrictedFrobeniusWindowNatTransIterate.{uA,uK,uP} p A k ρ hρ n hn j).app X).toLinearMap) ∧ ∃ beta : (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X ⟶ (dependentEndofunctorIterate (AugmentationNilAlgebra.{uA,uT} A) (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) j) ⋙ (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X,
        beta = (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).map (X := X) (Y := ((wittCharPRestrictedFrobeniusWindowFunctorIterate.{uA,uK,uP} p A k ρ hρ n hn j).obj X)) Gamma ≫ (wittCharPFrobeniusNilThetaIterateIso.{uA,uK,uT,uP} p A k ρ hρ n hn j X).inv ∧
        ∀ T : AugmentationNilAlgebra.{uA,uT} A, (((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X).map ((dependentNatTransIterate (AugmentationNilAlgebra.{uA,uT} A) (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) (VasiuFrobeniusNilTest.frobeniusNatTrans.{uA,uT} A p) j).app T)).hom = p • (beta.app T).hom := wittCharPTestFrobenius_optional_exists_p_factor.{uA,uK,uT,uP} p A k ρ hρ n hn X
def consume_literalBeta (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (j : ℕ) (Gamma : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate.{uA,uK,uP} p A k ρ hρ n hn j).obj X)) : (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X ⟶ (dependentEndofunctorIterate (AugmentationNilAlgebra.{uA,uT} A) (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) j) ⋙ (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X := (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).map (X := X) (Y := ((wittCharPRestrictedFrobeniusWindowFunctorIterate.{uA,uK,uP} p A k ρ hρ n hn j).obj X)) Gamma ≫ (wittCharPFrobeniusNilThetaIterateIso.{uA,uK,uT,uP} p A k ρ hρ n hn j X).inv
example (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (j : ℕ) (Gamma : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate.{uA,uK,uP} p A k ρ hρ n hn j).obj X)) :
  consume_literalBeta.{uA,uK,uT,uP} p A k ρ hρ n hn X j Gamma = ({
    app := ((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).map (X := X) (Y := ((wittCharPRestrictedFrobeniusWindowFunctorIterate.{uA,uK,uP} p A k ρ hρ n hn j).obj X)) Gamma ≫ (wittCharPFrobeniusNilThetaIterateIso.{uA,uK,uT,uP} p A k ρ hρ n hn j X).inv).app
    naturality := ((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).map (X := X) (Y := ((wittCharPRestrictedFrobeniusWindowFunctorIterate.{uA,uK,uP} p A k ρ hρ n hn j).obj X)) Gamma ≫ (wittCharPFrobeniusNilThetaIterateIso.{uA,uK,uT,uP} p A k ρ hρ n hn j X).inv).naturality } : (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X ⟶ (dependentEndofunctorIterate (AugmentationNilAlgebra.{uA,uT} A) (VasiuFrobeniusNilTest.twistFunctor.{uA,uT} A p) j) ⋙ (wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).obj X) := rfl
example (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (j : ℕ) (Gamma : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate.{uA,uK,uP} p A k ρ hρ n hn j).obj X)) (T : AugmentationNilAlgebra.{uA,uT} A) :
  (consume_literalBeta.{uA,uK,uT,uP} p A k ρ hρ n hn X j Gamma).app T =
    ((wittCharPRestrictedWindowNilFunctor.{uA,uK,uT,max uA uP} p A k ρ hρ n hn).map Gamma).app T ≫ (wittCharPFrobeniusNilThetaIterateIso.{uA,uK,uT,uP} p A k ρ hρ n hn j X).inv.app T := rfl
example (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (j : ℕ) (Gamma : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate.{uA,uK,uP} p A k ρ hρ n hn j).obj X)) :
  Gamma = ({
    toLinearMap := Gamma.toLinearMap
    preserves_hodge := Gamma.preserves_hodge
    frobenius_comm := Gamma.frobenius_comm
    divided_comm := Gamma.divided_comm } : X ⟶ ((wittCharPRestrictedFrobeniusWindowFunctorIterate.{uA,uK,uP} p A k ρ hρ n hn j).obj X)) := rfl
end VasiuICM
