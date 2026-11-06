import RequestProject.Reuse.WeakFrameWindowCategory
import RequestProject.Reuse.WittCharPAugmentationNilWindowNatTrans
import RequestProject.Reuse.WittCharPUnitizationChosenWindowCokernelCoherence
import Mathlib.CategoryTheory.Functor.Category
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uA uk uX uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
def wittCharPRestrictedWindowNilFunctor : (WeakFrameWindow.{uA,uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) ⥤ (AugmentationNilAlgebra.{uA,uX} A ⥤ AddCommGrpCat.{max uA uX uP}) := by
  exact {
    obj := fun X => (letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge; wittCharPAugmentationNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective)
    map := fun {X Y} f => (letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge; letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Y.hodge Y.ideal_hodge; wittCharPAugmentationNilWindowNatTrans.{uA,uk,uX,uP} p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span Y Y.hodge Y.ideal_hodge Y.divided Y.frobenius Y.ideal_action Y.divided_span f.toLinearMap f.preserves_hodge f.frobenius_comm f.divided_comm X.quotient_projective Y.quotient_projective)
    map_id := by
      intro X
      apply NatTrans.ext
      funext N
      apply AddCommGrpCat.ext
      intro z
      letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
      exact congrArg (fun h => h z) (wittCharPUnitizationChosenWindowCokernelMap_id p A k ρ hρ n hn N N.nilpotent X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective)
    map_comp := by
      intro X Y Z f g
      apply NatTrans.ext
      funext N
      apply AddCommGrpCat.ext
      intro z
      letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
      letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Y.hodge Y.ideal_hodge
      letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) Z (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Z.hodge Z.ideal_hodge
      exact congrArg (fun h => h z) (wittCharPUnitizationChosenWindowCokernelMap_comp p A k ρ hρ n hn N N.nilpotent X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span Y Y.hodge Y.ideal_hodge Y.divided Y.frobenius Y.ideal_action Y.divided_span Z Z.hodge Z.ideal_hodge Z.divided Z.frobenius Z.ideal_action Z.divided_span f.toLinearMap f.preserves_hodge f.frobenius_comm f.divided_comm g.toLinearMap g.preserves_hodge g.frobenius_comm g.divided_comm X.quotient_projective Y.quotient_projective Z.quotient_projective) }

theorem wittCharPRestrictedWindowNilFunctor_obj (X : (WeakFrameWindow.{uA,uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  (wittCharPRestrictedWindowNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn).obj X = (letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge; wittCharPAugmentationNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective) := rfl

theorem wittCharPRestrictedWindowNilFunctor_map (X Y : (WeakFrameWindow.{uA,uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (f : X ⟶ Y) :
  (wittCharPRestrictedWindowNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn).map f = (letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge; letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Y.hodge Y.ideal_hodge; wittCharPAugmentationNilWindowNatTrans.{uA,uk,uX,uP} p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span Y Y.hodge Y.ideal_hodge Y.divided Y.frobenius Y.ideal_action Y.divided_span f.toLinearMap f.preserves_hodge f.frobenius_comm f.divided_comm X.quotient_projective Y.quotient_projective) := rfl
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPRestrictedWindowNilFunctor
#print axioms VasiuICM.wittCharPRestrictedWindowNilFunctor
#check @VasiuICM.wittCharPRestrictedWindowNilFunctor_obj
#print axioms VasiuICM.wittCharPRestrictedWindowNilFunctor_obj
#check @VasiuICM.wittCharPRestrictedWindowNilFunctor_map
#print axioms VasiuICM.wittCharPRestrictedWindowNilFunctor_map
