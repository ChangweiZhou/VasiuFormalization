import RequestProject.Vasiu.SourceChartOverlapIso
import RequestProject.Vasiu.OriginalCartesianMapRestriction
import RequestProject.Vasiu.SectionBaseChangeCongrIso
import Mathlib.AlgebraicGeometry.Gluing

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X S U V W Y : Scheme.{u}} (p : X ⟶ S) (a : U ⟶ S) (b : V ⟶ S)

@[reassoc] theorem sectionBaseChangeCongrIso_fst {T : Scheme.{u}} {c d : T ⟶ S} (h : c = d) :
    (sectionBaseChangeCongrIso p h).hom ≫ pullback.fst p d = pullback.fst p c := by
  subst d
  simp [sectionBaseChangeCongrIso]

-- The left-associated base composite agrees with the literal domain used by
-- originalCartesianMapRestriction in the marked overlap theorem.
def sourceOverlapDirectChart (d : W ⟶ pullback a b) :
    pullback p ((d ≫ pullback.fst a b) ≫ a) ⟶
      pullback (pullback.fst p a) (pullback.fst p b) :=
  (sectionBaseChangeCongrIso p (Category.assoc d (pullback.fst a b) a)).hom ≫
    originalCartesianMapRestriction p (pullback.fst a b ≫ a) d
      (sourceChartOverlapIso p a b).inv

theorem sourceOverlapDirectChart_left (d : W ⟶ pullback a b) :
    sourceOverlapDirectChart p a b d ≫
      pullback.fst (pullback.fst p a) (pullback.fst p b) =
      (iteratedTargetPullbackIso p a (d ≫ pullback.fst a b)).inv ≫
        pullback.fst (pullback.snd p a) (d ≫ pullback.fst a b) := by
  apply pullback.hom_ext
  · simp [sourceOverlapDirectChart,originalCartesianMapRestriction,Category.assoc,
      sourceChartOverlapIso_inv_left_fst,iteratedTargetPullbackIso,
      sectionBaseChangeCongrIso_fst,sectionBaseChangeCongrIso_fst_assoc]
  · simp [sourceOverlapDirectChart,originalCartesianMapRestriction,Category.assoc,
      sourceChartOverlapIso_inv_left_snd,iteratedTargetPullbackIso,
      sectionBaseChangeCongrIso_over,sectionBaseChangeCongrIso_over_assoc]

theorem sourceOverlapDirectChart_right (d : W ⟶ pullback a b)
    (hbase : (d ≫ pullback.fst a b) ≫ a = (d ≫ pullback.snd a b) ≫ b) :
    sourceOverlapDirectChart p a b d ≫
      pullback.snd (pullback.fst p a) (pullback.fst p b) =
      (sectionBaseChangeCongrIso p hbase).hom ≫
        (iteratedTargetPullbackIso p b (d ≫ pullback.snd a b)).inv ≫
          pullback.fst (pullback.snd p b) (d ≫ pullback.snd a b) := by
  apply pullback.hom_ext
  · simp [sourceOverlapDirectChart,originalCartesianMapRestriction,Category.assoc,
      sourceChartOverlapIso_inv_right_fst,iteratedTargetPullbackIso,
      sectionBaseChangeCongrIso_fst,sectionBaseChangeCongrIso_fst_assoc]
  · simp [sourceOverlapDirectChart,originalCartesianMapRestriction,Category.assoc,
      sourceChartOverlapIso_inv_right_snd,iteratedTargetPullbackIso,
      sectionBaseChangeCongrIso_over,sectionBaseChangeCongrIso_over_assoc]

theorem sourceChartOverlap_hom_ext_of_direct_cover
    (C : Scheme.OpenCover.{u} (pullback a b))
    (f : pullback p a ⟶ Y) (g : pullback p b ⟶ Y)
    (hbase : ∀ i, (C.f i ≫ pullback.fst a b) ≫ a = (C.f i ≫ pullback.snd a b) ≫ b)
    (hfg : ∀ i,
      originalCartesianMapRestriction p a (C.f i ≫ pullback.fst a b) f =
        (sectionBaseChangeCongrIso p (hbase i)).hom ≫
          originalCartesianMapRestriction p b (C.f i ≫ pullback.snd a b) g) :
    pullback.fst (pullback.fst p a) (pullback.fst p b) ≫ f =
      pullback.snd (pullback.fst p a) (pullback.fst p b) ≫ g := by
  apply (cancel_epi (sourceChartOverlapIso p a b).inv).mp
  apply Scheme.Cover.hom_ext (C.pullback₁ (pullback.snd p (pullback.fst a b ≫ a)))
  intro i
  apply (cancel_epi (iteratedTargetPullbackIso p (pullback.fst a b ≫ a) (C.f i)).inv).mp
  apply (cancel_epi (sectionBaseChangeCongrIso p
    (Category.assoc (C.f i) (pullback.fst a b) a)).hom).mp
  have hh : sourceOverlapDirectChart p a b (C.f i) ≫
      (pullback.fst (pullback.fst p a) (pullback.fst p b) ≫ f) =
    sourceOverlapDirectChart p a b (C.f i) ≫
      (pullback.snd (pullback.fst p a) (pullback.fst p b) ≫ g) := by
    rw [← Category.assoc,sourceOverlapDirectChart_left,
      ← Category.assoc,sourceOverlapDirectChart_right p a b (C.f i) (hbase i)]
    simpa only [Category.assoc,originalCartesianMapRestriction] using! hfg i
  simpa only [sourceOverlapDirectChart,originalCartesianMapRestriction,Category.assoc] using! hh

end VasiuICM
#print axioms VasiuICM.sourceOverlapDirectChart_left
#print axioms VasiuICM.sourceOverlapDirectChart_right
#print axioms VasiuICM.sourceChartOverlap_hom_ext_of_direct_cover
