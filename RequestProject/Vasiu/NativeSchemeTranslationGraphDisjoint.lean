import RequestProject.Vasiu.NativeGroupTranslationCancellation
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Disjoint actual section ranges force disjoint native translation graphs.
The proof cancels on the actual graph pullback, not merely geometric points. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{u}} (G : CommGroupSchemeOver S)
variable (P Q : SchemeHomOver (𝟙 S) G.hom)

theorem sectionTranslation_cancel {T : Scheme.{u}} (f : T ⟶ G.carrier)
    (h : f ≫ (G.sectionTranslationIso P).hom = f ≫ (G.sectionTranslationIso Q).hom) :
    f ≫ G.hom ≫ P.val = f ≫ G.hom ≫ Q.val := by
  let k : Over.mk (f ≫ G.hom) ⟶ G.overObj := Over.homMk f rfl
  have hk : k ≫ (GrpObj.mulRight (schemeHomOverToOverHom P)).hom =
      k ≫ (GrpObj.mulRight (schemeHomOverToOverHom Q)).hom := by
    apply Over.OverMorphism.ext
    exact h
  have hc := native_mulRight_cancel_section
    (schemeHomOverToOverHom P) (schemeHomOverToOverHom Q) k hk
  simpa only [Category.assoc] using! congrArg
    (fun a : Over.mk (f ≫ G.hom) ⟶ G.overObj => a.left) hc

def sectionTranslationGraph : G.carrier ⟶ pullback G.hom G.hom :=
  pullback.lift (𝟙 _) (G.sectionTranslationIso P).hom
    (by rw [Category.id_comp, G.sectionTranslationIso_over])

@[reassoc] theorem sectionTranslationGraph_fst :
    G.sectionTranslationGraph P ≫ pullback.fst G.hom G.hom = 𝟙 _ :=
  pullback.lift_fst _ _ _
@[reassoc] theorem sectionTranslationGraph_snd :
    G.sectionTranslationGraph P ≫ pullback.snd G.hom G.hom =
      (G.sectionTranslationIso P).hom := pullback.lift_snd _ _ _

theorem sectionTranslationGraph_pullback_isEmpty
    (hd : Disjoint (Set.range P.val) (Set.range Q.val)) :
    IsEmpty (pullback (G.sectionTranslationGraph P) (G.sectionTranslationGraph Q) : Scheme.{u}) := by
  let f := pullback.fst (G.sectionTranslationGraph P) (G.sectionTranslationGraph Q)
  let g := pullback.snd (G.sectionTranslationGraph P) (G.sectionTranslationGraph Q)
  have hfg : f = g := by
    have h := congrArg (fun a => a ≫ pullback.fst G.hom G.hom)
      (pullback.condition (f := G.sectionTranslationGraph P)
        (g := G.sectionTranslationGraph Q))
    simpa only [Category.assoc, G.sectionTranslationGraph_fst, Category.comp_id] using! h
  have ht : f ≫ (G.sectionTranslationIso P).hom =
      f ≫ (G.sectionTranslationIso Q).hom := by
    have h := congrArg (fun a => a ≫ pullback.snd G.hom G.hom)
      (pullback.condition (f := G.sectionTranslationGraph P)
        (g := G.sectionTranslationGraph Q))
    have hh : f ≫ (G.sectionTranslationIso P).hom =
        g ≫ (G.sectionTranslationIso Q).hom := by
      simpa only [Category.assoc, G.sectionTranslationGraph_snd] using! h
    rwa [← hfg] at hh
  have hc := G.sectionTranslation_cancel P Q f ht
  refine ⟨fun z => ?_⟩
  exact Set.disjoint_iff_forall_ne.mp hd
    (Set.mem_range_self ((f ≫ G.hom) z))
    (Set.mem_range_self ((f ≫ G.hom) z))
    (congrArg (fun a => a z) hc)

theorem sectionTranslationGraph_ranges_disjoint
    (hd : Disjoint (Set.range P.val) (Set.range Q.val)) :
    Disjoint (Set.range (G.sectionTranslationGraph P))
      (Set.range (G.sectionTranslationGraph Q)) :=
  Scheme.isEmpty_pullback_iff.mp (G.sectionTranslationGraph_pullback_isEmpty P Q hd)

#print axioms sectionTranslation_cancel
#print axioms sectionTranslationGraph_pullback_isEmpty
#print axioms sectionTranslationGraph_ranges_disjoint
end VasiuICM.CommGroupSchemeOver
