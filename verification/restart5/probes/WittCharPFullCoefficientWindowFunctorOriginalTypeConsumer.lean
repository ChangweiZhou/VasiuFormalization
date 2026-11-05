import RequestProject.Reuse.WittCharPFullCoefficientWindowFunctor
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
def consume_wittCharPFullCoefficientWindowMap (X Y : (WeakFrameWindow.{uA,uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (a : X ⟶ Y) :
    (wittCharPFullCoefficientWindow p A k ρ hρ n hn X) ⟶ (wittCharPFullCoefficientWindow p A k ρ hρ n hn Y) := wittCharPFullCoefficientWindowMap p A k ρ hρ n hn X Y a

def consume_wittCharPFullCoefficientWindowFunctor  :
    (WeakFrameWindow.{uA,uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) ⥤ (WeakFrameWindow.{uA,max uA uP} (WittVector p A) (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) (WittVector.frobenius (p := p) (R := A)) (wittKernelDividedFrobenius p A)) := wittCharPFullCoefficientWindowFunctor p A k ρ hρ n hn

theorem consume_wittCharPFullCoefficientWindowFunctor_map_linear (X Y : (WeakFrameWindow.{uA,uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (a : X ⟶ Y) :
        letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) X.hodge
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) X
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Y.hodge
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Y
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) X.hodge
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) X
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Y.hodge
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Y
    ((wittCharPFullCoefficientWindowFunctor p A k ρ hρ n hn).map a).toLinearMap = ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) X Y a.toLinearMap := wittCharPFullCoefficientWindowFunctor_map_linear p A k ρ hρ n hn X Y a


variable (X Y Z : (WeakFrameWindow.{uA,uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)))
example : (wittCharPFullCoefficientWindowFunctor p A k ρ hρ n hn).obj X = (wittCharPFullCoefficientWindow p A k ρ hρ n hn X) := rfl
example : (wittCharPFullCoefficientWindowFunctor p A k ρ hρ n hn).map (𝟙 X) = 𝟙 ((wittCharPFullCoefficientWindowFunctor p A k ρ hρ n hn).obj X) := (wittCharPFullCoefficientWindowFunctor p A k ρ hρ n hn).map_id X
example (a : X ⟶ Y) (b : Y ⟶ Z) :
    (wittCharPFullCoefficientWindowFunctor p A k ρ hρ n hn).map (a ≫ b) = (wittCharPFullCoefficientWindowFunctor p A k ρ hρ n hn).map a ≫ (wittCharPFullCoefficientWindowFunctor p A k ρ hρ n hn).map b := (wittCharPFullCoefficientWindowFunctor p A k ρ hρ n hn).map_comp a b
end VasiuICM
