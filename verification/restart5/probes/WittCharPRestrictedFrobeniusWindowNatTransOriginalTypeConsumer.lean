import RequestProject.Reuse.WittCharPRestrictedFrobeniusWindowNatTrans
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
def consume_wittCharPRestrictedFrobeniusWindowNatTrans : 𝟭 (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) ⟶ (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn) := wittCharPRestrictedFrobeniusWindowNatTrans p A k ρ hρ n hn

def consume_wittCharPRestrictedFrobeniusWindowNatTrans_app (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) : (wittCharPRestrictedFrobeniusWindowNatTrans p A k ρ hρ n hn).app X = (wittCharPRestrictedFrobeniusWindowMorphism p A k ρ hρ n hn X) := wittCharPRestrictedFrobeniusWindowNatTrans_app p A k ρ hρ n hn X

def consume_wittCharPRestrictedFrobeniusWindowNatTrans_app_linear (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X.hodge
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X.hodge
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  ((wittCharPRestrictedFrobeniusWindowNatTrans p A k ρ hρ n hn).app X).toLinearMap = (wittCharPOriginalRestrictedVerschiebung p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective) := wittCharPRestrictedFrobeniusWindowNatTrans_app_linear p A k ρ hρ n hn X

def reconstruct_wittCharPRestrictedFrobeniusWindowNatTrans : 𝟭 (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) ⟶ (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn) := by
  exact {
    app := fun X => (wittCharPRestrictedFrobeniusWindowMorphism p A k ρ hρ n hn X)
    naturality := (wittCharPRestrictedFrobeniusWindowNatTrans p A k ρ hρ n hn).naturality }

theorem consume_wittCharPRestrictedFrobeniusWindowNatTrans_naturality (X Y : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (a : X ⟶ Y) :
  a ≫ (wittCharPRestrictedFrobeniusWindowNatTrans p A k ρ hρ n hn).app Y = (wittCharPRestrictedFrobeniusWindowNatTrans p A k ρ hρ n hn).app X ≫ (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn).map a := (wittCharPRestrictedFrobeniusWindowNatTrans p A k ρ hρ n hn).naturality a

theorem consume_wittCharPRestrictedFrobeniusWindowNatTrans_constructor_body :
  (wittCharPRestrictedFrobeniusWindowNatTrans p A k ρ hρ n hn) = ({
    app := fun X => (wittCharPRestrictedFrobeniusWindowMorphism p A k ρ hρ n hn X)
    naturality := (wittCharPRestrictedFrobeniusWindowNatTrans p A k ρ hρ n hn).naturality } : 𝟭 (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) ⟶ (wittCharPRestrictedFrobeniusWindowFunctor p A k ρ hρ n hn)) := by
  rfl
end VasiuICM
