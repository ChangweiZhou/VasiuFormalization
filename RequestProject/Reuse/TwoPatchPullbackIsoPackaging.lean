import RequestProject.Reuse.TwoPatchIsoFromFullReadbacks
import Mathlib.AlgebraicGeometry.Pullbacks

/-! A pair of descended fixed-target maps gives an actual overlap iso once
its original full readbacks are known. Inverse laws are proved by epi descent. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {C E K X Y : Scheme}
variable (p : X ⟶ C) (q : Y ⟶ C) (b : E ⟶ C) (w : K ⟶ C) (v : K ⟶ E)
variable (PX : pullback p w ⟶ pullback p b) (PY : pullback q w ⟶ pullback q b)
variable [Epi PX] [Epi PY]
variable (hXfst : PX ≫ pullback.fst p b = pullback.fst p w)
  (hXsnd : PX ≫ pullback.snd p b = pullback.snd p w ≫ v)
  (hYfst : PY ≫ pullback.fst q b = pullback.fst q w)
  (hYsnd : PY ≫ pullback.snd q b = pullback.snd q w ≫ v)
variable (e : pullback p w ≅ pullback q w)
  (he : e.hom ≫ pullback.snd q w = pullback.snd p w)
variable (g : pullback p b ⟶ Y) (h : pullback q b ⟶ X)
  (hg : g ≫ q = pullback.fst p b ≫ p)
  (hh : h ≫ p = pullback.fst q b ≫ q)
  (hgr : PX ≫ g = e.hom ≫ pullback.fst q w)
  (hhr : PY ≫ h = e.inv ≫ pullback.fst p w)

def twoPatchLiftForward : pullback p b ⟶ pullback q b :=
  pullback.lift g (pullback.snd p b) (hg.trans pullback.condition)

def twoPatchLiftInverse : pullback q b ⟶ pullback p b :=
  pullback.lift h (pullback.snd q b) (hh.trans pullback.condition)

include hgr hXsnd hYfst hYsnd he in
theorem twoPatchLiftForward_full :
    PX ≫ twoPatchLiftForward p q b g hg = e.hom ≫ PY := by
  apply pullback.hom_ext
  · simpa only [twoPatchLiftForward, Category.assoc, pullback.lift_fst, hYfst] using! hgr
  · simp only [twoPatchLiftForward, Category.assoc, pullback.lift_snd, hYsnd]
    rw [hXsnd, ← Category.assoc, he]

include hhr hXfst hXsnd hYsnd he in
theorem twoPatchLiftInverse_full :
    PY ≫ twoPatchLiftInverse p q b h hh = e.inv ≫ PX := by
  have hei : e.inv ≫ pullback.snd p w = pullback.snd q w := by
    rw [← he, Iso.inv_hom_id_assoc]
  apply pullback.hom_ext
  · simpa only [twoPatchLiftInverse, Category.assoc, pullback.lift_fst, hXfst] using! hhr
  · simp only [twoPatchLiftInverse, Category.assoc, pullback.lift_snd, hXsnd]
    rw [hYsnd, ← Category.assoc, hei]

/-- The descended overlap iso, with no identities supplied by the caller. -/
def twoPatchPullbackIso : pullback p b ≅ pullback q b :=
  twoPatchIsoFromFullReadbacks PX PY e
    (twoPatchLiftForward p q b g hg) (twoPatchLiftInverse p q b h hh)
    (twoPatchLiftForward_full p q b w v PX PY hXsnd hYfst hYsnd e he g hg hgr)
    (twoPatchLiftInverse_full p q b w v PX PY hXfst hXsnd hYsnd e he h hh hhr)

end VasiuICM
#print axioms VasiuICM.twoPatchLiftForward_full
#print axioms VasiuICM.twoPatchLiftInverse_full
#print axioms VasiuICM.twoPatchPullbackIso
