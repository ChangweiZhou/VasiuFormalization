import RequestProject.Vasiu.ActualLocalizedRefinedGeometry
import Mathlib.CategoryTheory.Comma.Over.Basic

/-! Literal scheme pullbacks, compared in Over from the outset. No group
record, reconstructed carrier, or posthoc ground proof is involved. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.OriginalOverComparison

variable {C E K XG XH S : Scheme}
  (pG : XG ⟶ C) (pH : XH ⟶ C) (b : E ⟶ C)
  (v : K ⟶ E) (w : K ⟶ C) (h : v ≫ b = w)
  (a : S ⟶ K) (qG : S ⟶ XG) (qH : S ⟶ XH)
  (HG : IsPullback qG a pG w) (HH : IsPullback qH a pH w)

/-- The left literal iterated pullback, as an object over K. -/
def leftObject : Over K := Over.mk (pullback.snd (pullback.snd pG b) v)
def rightObject : Over K := Over.mk (pullback.snd (pullback.snd pH b) v)

/-- The existing associator is wrapped using its opaque ground lemma. -/
def leftOverIso : leftObject pG b v ≅ Over.mk a :=
  Over.isoMk (f := leftObject pG b v) (g := Over.mk (pullback.snd pG w))
    (localizedRefinedModelFullIso pG b v w h)
    (localizedRefinedModelFullIso_hom_snd pG b v w h) ≪≫
  (Over.isoMk (f := Over.mk a) (g := Over.mk (pullback.snd pG w))
    HG.isoPullback HG.isoPullback_hom_snd).symm

def rightOverIso : rightObject pH b v ≅ Over.mk a :=
  Over.isoMk (f := rightObject pH b v) (g := Over.mk (pullback.snd pH w))
    (localizedRefinedModelFullIso pH b v w h)
    (localizedRefinedModelFullIso_hom_snd pH b v w h) ≪≫
  (Over.isoMk (f := Over.mk a) (g := Over.mk (pullback.snd pH w))
    HH.isoPullback HH.isoPullback_hom_snd).symm

/-- Composition takes place in Over; the common original scheme is unchanged. -/
def overIso : leftObject pG b v ≅ rightObject pH b v :=
  leftOverIso pG b v w h a qG HG ≪≫ (rightOverIso pH b v w h a qH HH).symm

/-- Forget only after the complete comparison has been formed over K. -/
def schemeIso : pullback (pullback.snd pG b) v ≅ pullback (pullback.snd pH b) v :=
  (Over.forget K).mapIso (overIso pG pH b v w h a qG qH HG HH)

/-- The two original-S maps are the inverse legs of the produced Over isos. -/
def leftOriginalMap : S ⟶ pullback (pullback.snd pG b) v :=
  (leftOverIso pG b v w h a qG HG).inv.left

def rightOriginalMap : S ⟶ pullback (pullback.snd pH b) v :=
  (rightOverIso pH b v w h a qH HH).inv.left

/-- Explicit original-S readback, not a supplied comparison premise. -/
theorem leftOriginalMap_raw :
    leftOriginalMap pG b v w h a qG HG =
      HG.isoPullback.hom ≫ (localizedRefinedModelFullIso pG b v w h).inv := by
  rfl

theorem rightOriginalMap_raw :
    rightOriginalMap pH b v w h a qH HH =
      HH.isoPullback.hom ≫ (localizedRefinedModelFullIso pH b v w h).inv := by
  rfl

/-- The iterated-pullback maps still project to the literal original qG/qH. -/
theorem leftOriginalMap_fst :
    leftOriginalMap pG b v w h a qG HG ≫
      pullback.fst (pullback.snd pG b) v ≫ pullback.fst pG b = qG := by
  rw [leftOriginalMap_raw, Category.assoc,
    ← localizedRefinedModelFullIso_hom_fst pG b v w h,
    Iso.inv_hom_id_assoc, HG.isoPullback_hom_fst]

theorem rightOriginalMap_fst :
    rightOriginalMap pH b v w h a qH HH ≫
      pullback.fst (pullback.snd pH b) v ≫ pullback.fst pH b = qH := by
  rw [rightOriginalMap_raw, Category.assoc,
    ← localizedRefinedModelFullIso_hom_fst pH b v w h,
    Iso.inv_hom_id_assoc, HH.isoPullback_hom_fst]

theorem schemeIso_ground :
    (schemeIso pG pH b v w h a qG qH HG HH).hom ≫
      pullback.snd (pullback.snd pH b) v = pullback.snd (pullback.snd pG b) v :=
  Over.w (overIso pG pH b v w h a qG qH HG HH).hom

theorem leftOriginalMap_ground :
    leftOriginalMap pG b v w h a qG HG ≫ pullback.snd (pullback.snd pG b) v = a :=
  Over.w (leftOverIso pG b v w h a qG HG).inv

theorem rightOriginalMap_ground :
    rightOriginalMap pH b v w h a qH HH ≫ pullback.snd (pullback.snd pH b) v = a :=
  Over.w (rightOverIso pH b v w h a qH HH).inv

theorem hom_original_readback :
    leftOriginalMap pG b v w h a qG HG ≫
      (schemeIso pG pH b v w h a qG qH HG HH).hom =
      rightOriginalMap pH b v w h a qH HH := by
  exact congrArg (fun f : Over.mk a ⟶ rightObject pH b v => f.left)
    (Iso.inv_hom_id_assoc (leftOverIso pG b v w h a qG HG)
      (rightOverIso pH b v w h a qH HH).inv)

theorem inv_original_readback :
    rightOriginalMap pH b v w h a qH HH ≫
      (schemeIso pG pH b v w h a qG qH HG HH).inv =
      leftOriginalMap pG b v w h a qG HG := by
  exact congrArg (fun f : Over.mk a ⟶ leftObject pG b v => f.left)
    (Iso.inv_hom_id_assoc (rightOverIso pH b v w h a qH HH)
      (leftOverIso pG b v w h a qG HG).inv)

end VasiuICM.OriginalOverComparison
#print axioms VasiuICM.OriginalOverComparison.schemeIso_ground
#print axioms VasiuICM.OriginalOverComparison.hom_original_readback
#print axioms VasiuICM.OriginalOverComparison.inv_original_readback
#print axioms VasiuICM.OriginalOverComparison.leftOriginalMap_raw
#print axioms VasiuICM.OriginalOverComparison.rightOriginalMap_raw

#print axioms VasiuICM.OriginalOverComparison.leftOriginalMap_fst
#print axioms VasiuICM.OriginalOverComparison.rightOriginalMap_fst
