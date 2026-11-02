import RequestProject.Reuse.LiteralSchemeTargetLift
import RequestProject.Reuse.LiteralSchemeOverlapReadback

/-! Projection certificates for literal restriction and commuting original-source routes. -/
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem literalRestriction_readback {X B S T Z : Scheme}
    (p : X ⟶ B) (u : S ⟶ B) (v : T ⟶ B) (α : S ⟶ T) (h : α ≫ v = u)
    (q : Z ⟶ pullback p u) (q' : Z ⟶ pullback p v)
    (hx : q ≫ pullback.fst p u = q' ≫ pullback.fst p v)
    (hb : q ≫ pullback.snd p u ≫ α = q' ≫ pullback.snd p v) :
    q ≫ LiteralSchemeLift.restriction p u v α h = q' := by
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans
      ((congrArg (fun f => q ≫ f) (LiteralSchemeLift.restriction_fst p u v α h)).trans hx)
  · exact (Category.assoc _ _ _).trans
      ((congrArg (fun f => q ≫ f) (LiteralSchemeLift.restriction_snd p u v α h)).trans hb)

theorem originalRestriction_square {U S T T' V : Scheme}
    (A : CommGroupSchemeOver U) (u : S ⟶ U) (v : T ⟶ U)
    (v' : T' ⟶ U) (w : V ⟶ U)
    (a : S ⟶ T) (b : T ⟶ V) (c : S ⟶ T') (d : T' ⟶ V)
    (ha : a ≫ v = u) (hb : b ≫ w = v) (hc : c ≫ v' = u) (hd : d ≫ w = v')
    (hs : a ≫ b = c ≫ d) :
    TwoPatchGroupReflection.SameOriginalPatch.restrictionMap A u v a ha ≫
      TwoPatchGroupReflection.SameOriginalPatch.restrictionMap A v w b hb =
    TwoPatchGroupReflection.SameOriginalPatch.restrictionMap A u v' c hc ≫
      TwoPatchGroupReflection.SameOriginalPatch.restrictionMap A v' w d hd := by
  have hw : (c ≫ d) ≫ w = u := by rw [Category.assoc, hd, hc]
  exact (originalRestriction_comp A u v w a b (c ≫ d) ha hb hw hs).trans
    (originalRestriction_comp A u v' w c d (c ≫ d) hc hd hw rfl).symm

end VasiuICM
#print axioms VasiuICM.literalRestriction_readback
#print axioms VasiuICM.originalRestriction_square

namespace CategoryTheory
variable {C : Type*} [Category C]

theorem native_leg_of_readbacks {S S' V V' X X' Y Y' : C}
    (q : S ⟶ X) (q' : S' ⟶ X') (p : V ⟶ Y) (p' : V' ⟶ Y') [Epi q]
    (e : X ⟶ X') (l : X ⟶ Y) (l' : X' ⟶ Y') (t : Y ⟶ Y')
    (r : S ⟶ S') (v : S' ⟶ V') (w : S ⟶ V) (s : V ⟶ V')
    (he : q ≫ e = r ≫ q') (hl' : q' ≫ l' = v ≫ p')
    (hl : q ≫ l = w ≫ p) (ht : p ≫ t = s ≫ p')
    (hs : r ≫ v = w ≫ s) : e ≫ l' = l ≫ t := by
  apply (cancel_epi q).mp
  calc
    _ = (r ≫ q') ≫ l' := (Category.assoc _ _ _).symm.trans
      (congrArg (fun f => f ≫ l') he)
    _ = (r ≫ v) ≫ p' := by rw [Category.assoc, hl', ← Category.assoc]
    _ = (w ≫ s) ≫ p' := congrArg (fun f => f ≫ p') hs
    _ = w ≫ (p ≫ t) := (Category.assoc _ _ _).trans
      (congrArg (fun f => w ≫ f) ht.symm)
    _ = q ≫ (l ≫ t) := by rw [← Category.assoc, ← hl, Category.assoc]
end CategoryTheory
#print axioms CategoryTheory.native_leg_of_readbacks
