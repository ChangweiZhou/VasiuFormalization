import Mathlib.AlgebraicGeometry.Pullbacks
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

/-- Compare maps into the same patch pullback using its two projections.
The two outer base changes may be different actual overlap routes. -/
theorem literalDoublePullback_fst_eq
    {X B C T T' S : Scheme} (p : X ⟶ B) (b : C ⟶ B)
    (c : T ⟶ C) (c' : T' ⟶ C)
    (q : S ⟶ pullback (pullback.snd p b) c)
    (q' : S ⟶ pullback (pullback.snd p b) c')
    (hx : q ≫ pullback.fst (pullback.snd p b) c ≫ pullback.fst p b =
      q' ≫ pullback.fst (pullback.snd p b) c' ≫ pullback.fst p b)
    (hb : q ≫ pullback.snd (pullback.snd p b) c ≫ c =
      q' ≫ pullback.snd (pullback.snd p b) c' ≫ c') :
    q ≫ pullback.fst (pullback.snd p b) c =
      q' ≫ pullback.fst (pullback.snd p b) c' := by
  apply pullback.hom_ext
  · simpa only [Category.assoc] using! hx
  · simpa only [Category.assoc, pullback.condition] using! hb

end VasiuICM
#print axioms VasiuICM.literalDoublePullback_fst_eq
