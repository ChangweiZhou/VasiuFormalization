import Mathlib.AlgebraicGeometry.Pullbacks

/-! Native open-cover Cartesian descent with explicitly identified chart
pullbacks. This only transports genuine supplied Cartesian squares to the
canonical domains expected by Scheme.isPullback_of_openCover. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem isPullback_opens_of_eq {X : Scheme.{u}} (U V W : X.Opens)
    (h : W = U ⊓ V) :
    IsPullback (X.homOfLE (h.le.trans inf_le_left))
      (X.homOfLE (h.le.trans inf_le_right)) U.ι V.ι := by
  subst W
  exact isPullback_opens_inf U V

theorem isPullback_of_openCover_charts {W X Y Z : Scheme.{u}}
    (fWX : W ⟶ X) (fWY : W ⟶ Y) (fXZ : X ⟶ Z) (fYZ : Y ⟶ Z)
    (C : X.OpenCover) (T : C.I₀ → Scheme)
    (a : ∀ i, T i ⟶ W) (b : ∀ i, T i ⟶ C.X i)
    (Hdom : ∀ i, IsPullback (a i) (b i) fWX (C.f i))
    (Houter : ∀ i, IsPullback (b i) (a i ≫ fWY) (C.f i ≫ fXZ) fYZ) :
    IsPullback fWX fWY fXZ fYZ := by
  apply Scheme.isPullback_of_openCover fWX fWY fXZ fYZ C
  intro i
  change IsPullback (pullback.snd fWX (C.f i))
    (pullback.fst fWX (C.f i) ≫ fWY) (C.f i ≫ fXZ) fYZ
  exact (Houter i).of_iso (Hdom i).isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

end VasiuICM
#print axioms VasiuICM.isPullback_of_openCover_charts
