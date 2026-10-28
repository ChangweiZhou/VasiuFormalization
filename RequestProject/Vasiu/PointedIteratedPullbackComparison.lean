import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-! Canonical iterated base change with both projection and pointed readbacks. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X S T V Y : Scheme.{u}} (p : X ⟶ S) (g : T ⟶ S) (q : V ⟶ T)
  (k : V ⟶ S) (hk : q ≫ g = k)

def iteratedPullbackComparison :
    pullback (pullback.snd p g) q ≅ pullback p k :=
  pullbackLeftPullbackSndIso p g q ≪≫ pullback.congrHom rfl hk

@[reassoc]
theorem iteratedPullbackComparison_hom_fst :
    (iteratedPullbackComparison p g q k hk).hom ≫ pullback.fst p k =
      pullback.fst _ _ ≫ pullback.fst p g := by
  simp [iteratedPullbackComparison]

@[reassoc]
theorem iteratedPullbackComparison_hom_snd :
    (iteratedPullbackComparison p g q k hk).hom ≫ pullback.snd p k =
      pullback.snd _ _ := by
  simp [iteratedPullbackComparison]

theorem iteratedPullbackComparison_pointed
    (e : pullback p k ≅ Y) (a : Y ⟶ V)
    (he : e.inv ≫ pullback.snd p k = a)
    (s : V ⟶ Y) (hs : s ≫ a = 𝟙 V)
    (sT : T ⟶ pullback p g) (hT : sT ≫ pullback.snd p g = 𝟙 T)
    (hread : q ≫ sT ≫ pullback.fst p g = s ≫ e.inv ≫ pullback.fst p k) :
    (pullback.lift (q ≫ sT) (𝟙 V) (by simp [Category.assoc,hT]) :
      V ⟶ pullback (pullback.snd p g) q) ≫
        (iteratedPullbackComparison p g q k hk ≪≫ e).hom = s := by
  apply (cancel_mono e.inv).mp
  simp only [Iso.trans_hom,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  apply pullback.hom_ext
  · simpa only [Category.assoc,iteratedPullbackComparison_hom_fst,
      pullback.lift_fst_assoc] using hread
  · simp only [Category.assoc,iteratedPullbackComparison_hom_snd,
      pullback.lift_snd,he,hs]

end VasiuICM
#print axioms VasiuICM.iteratedPullbackComparison
#print axioms VasiuICM.iteratedPullbackComparison_pointed
