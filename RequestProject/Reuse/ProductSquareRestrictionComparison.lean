import Mathlib.AlgebraicGeometry.Pullbacks
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {R E P Z H A S T : Scheme}
 (h : H ⟶ S) (a : A ⟶ T) (q : H ⟶ A) (b : S ⟶ T)
 (hq : h ≫ b = q ≫ a) (inc : A ⟶ Z) [Mono inc]
 (r : R ⟶ E) (e : E ⟶ pullback a a) (t : R ⟶ pullback h h)
 (c : E ⟶ P) (c0 : R ⟶ P) (f g : P ⟶ Z)
 (hc : r ≫ c = c0)
 (hef : e ≫ pullback.fst a a ≫ inc = c ≫ f)
 (heg : e ≫ pullback.snd a a ≫ inc = c ≫ g)
 (htf : t ≫ pullback.fst h h ≫ q ≫ inc = c0 ≫ f)
 (htg : t ≫ pullback.snd h h ≫ q ≫ inc = c0 ≫ g)
include hc hef heg htf htg
 theorem productSquareRestrictionComparison :
   r ≫ e = t ≫ pullback.map h h a a q q b hq hq := by
  apply pullback.hom_ext
  · apply (cancel_mono inc).mp
    calc
      (r ≫ e) ≫ pullback.fst a a ≫ inc = r ≫ (e ≫ pullback.fst a a ≫ inc) := by simp only [Category.assoc]
      _ = r ≫ (c ≫ f) := congrArg (r ≫ ·) hef
      _ = c0 ≫ f := by rw [← Category.assoc, hc]
      _ = t ≫ pullback.fst h h ≫ q ≫ inc := htf.symm
      _ = (t ≫ pullback.map h h a a q q b hq hq) ≫ pullback.fst a a ≫ inc := by simp only [Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc]
  · apply (cancel_mono inc).mp
    calc
      (r ≫ e) ≫ pullback.snd a a ≫ inc = r ≫ (e ≫ pullback.snd a a ≫ inc) := by simp only [Category.assoc]
      _ = r ≫ (c ≫ g) := congrArg (r ≫ ·) heg
      _ = c0 ≫ g := by rw [← Category.assoc, hc]
      _ = t ≫ pullback.snd h h ≫ q ≫ inc := htg.symm
      _ = (t ≫ pullback.map h h a a q q b hq hq) ≫ pullback.snd a a ≫ inc := by simp only [Category.assoc, pullback.map, pullback.lift_snd, pullback.lift_snd_assoc]
end VasiuICM
