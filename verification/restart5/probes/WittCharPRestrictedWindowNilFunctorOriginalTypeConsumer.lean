import RequestProject.Reuse.WittCharPRestrictedWindowNilFunctor
noncomputable section
namespace VasiuICM
open CategoryTheory
universe uA uk uX uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
def consume_functor : (WeakFrameWindow.{uA,uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) ⥤ (AugmentationNilAlgebra.{uA,uX} A ⥤ AddCommGrpCat.{max uA uX uP}) := (wittCharPRestrictedWindowNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn)

def consume_obj (X : (WeakFrameWindow.{uA,uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
  (wittCharPRestrictedWindowNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn).obj X = (letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge; wittCharPAugmentationNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective) := wittCharPRestrictedWindowNilFunctor_obj p A k ρ hρ n hn X

def consume_map (X Y : (WeakFrameWindow.{uA,uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (f : X ⟶ Y) :
  (wittCharPRestrictedWindowNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn).map f = (letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge; letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Y.hodge Y.ideal_hodge; wittCharPAugmentationNilWindowNatTrans.{uA,uk,uX,uP} p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span Y Y.hodge Y.ideal_hodge Y.divided Y.frobenius Y.ideal_action Y.divided_span f.toLinearMap f.preserves_hodge f.frobenius_comm f.divided_comm X.quotient_projective Y.quotient_projective) := wittCharPRestrictedWindowNilFunctor_map p A k ρ hρ n hn X Y f

def reconstruct_functor : (WeakFrameWindow.{uA,uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)) ⥤ (AugmentationNilAlgebra.{uA,uX} A ⥤ AddCommGrpCat.{max uA uX uP}) where
  obj := fun X => (letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge; wittCharPAugmentationNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective)
  map := fun {X Y} f => (letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge; letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) Y (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Y.hodge Y.ideal_hodge; wittCharPAugmentationNilWindowNatTrans.{uA,uk,uX,uP} p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span Y Y.hodge Y.ideal_hodge Y.divided Y.frobenius Y.ideal_action Y.divided_span f.toLinearMap f.preserves_hodge f.frobenius_comm f.divided_comm X.quotient_projective Y.quotient_projective)
  map_id X := (wittCharPRestrictedWindowNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn).map_id X
  map_comp f g := (wittCharPRestrictedWindowNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn).map_comp f g
example : reconstruct_functor.{uA,uk,uX,uP} p A k ρ hρ n hn = (wittCharPRestrictedWindowNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn) := rfl
example (X : (WeakFrameWindow.{uA,uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) : (wittCharPRestrictedWindowNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn).map (𝟙 X) = 𝟙 ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn).obj X) := (wittCharPRestrictedWindowNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn).map_id X
example (X Y Z : (WeakFrameWindow.{uA,uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) (f : X ⟶ Y) (g : Y ⟶ Z) :
    (wittCharPRestrictedWindowNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn).map (f ≫ g) = (wittCharPRestrictedWindowNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn).map f ≫ (wittCharPRestrictedWindowNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn).map g := (wittCharPRestrictedWindowNilFunctor.{uA,uk,uX,uP} p A k ρ hρ n hn).map_comp f g
example (X : (WeakFrameWindow.{uA,uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))) :
    letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
    Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (X ⧸ X.hodge) := X.quotient_projective
end VasiuICM
