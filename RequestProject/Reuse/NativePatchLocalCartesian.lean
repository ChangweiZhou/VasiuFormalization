import Mathlib.AlgebraicGeometry.Pullbacks
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {N Za Zb Z Ba Bb S : Scheme}
  (f : N ⟶ Za) (g : N ⟶ Zb) (v : N ⟶ Ba)
  (ia : Za ⟶ Z) (ib : Zb ⟶ Z) (p : Z ⟶ S)
  (pa : Za ⟶ Ba) (pb : Zb ⟶ Bb) (ka : Ba ⟶ S) (kb : Bb ⟶ S)
  [Mono ka]
  (hn : f ≫ ia = g ≫ ib)
  (ha : ia ≫ p = pa ≫ ka) (hb : ib ≫ p = pb ≫ kb)
  (hl : IsPullback g v (pb ≫ kb) ka)
include hn ha hb hl
 theorem nativePatchLocalCartesian : IsPullback g (f ≫ pa) (ib ≫ p) ka := by
  have hv : f ≫ pa = v := by
    apply (cancel_mono ka).mp
    calc
      (f ≫ pa) ≫ ka = (f ≫ ia) ≫ p := by rw [Category.assoc, ← ha, ← Category.assoc]
      _ = (g ≫ ib) ≫ p := congrArg (fun k => k ≫ p) hn
      _ = g ≫ (pb ≫ kb) := by rw [Category.assoc, hb]
      _ = v ≫ ka := hl.w
  rw [hv, hb]
  exact hl
end VasiuICM
