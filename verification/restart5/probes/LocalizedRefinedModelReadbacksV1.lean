import RequestProject.Vasiu.ActualLocalizedRefinedGeometry

/-! Structural readback for the exact iterated-pullback comparison, proved
outside dependent actual-stage contexts. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem localizedRefinedModelFullIso_trans_over {C E K X Y : Scheme}
    (p : X ⟶ C) (b : E ⟶ C) (v : K ⟶ E) (w : K ⟶ C) (h : v ≫ b = w)
    (e : pullback p w ≅ Y) (a : Y ⟶ K) (he : e.inv ≫ pullback.snd p w = a) :
    ((localizedRefinedModelFullIso p b v w h) ≪≫ e).inv ≫
      pullback.snd (pullback.snd p b) v = a := by
  subst w
  simpa only [localizedRefinedModelFullIso,Iso.trans_inv,Category.assoc,
    pullbackLeftPullbackSndIso_inv_snd_snd] using he

end VasiuICM
#print axioms VasiuICM.localizedRefinedModelFullIso_trans_over
