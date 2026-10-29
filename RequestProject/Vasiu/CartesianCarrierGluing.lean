import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Gluing

/-! Glue the actual maps on pullbacks of a base open cover, retaining every
local map. Literal local Cartesian squares imply the global Cartesian square;
no global comparison is supplied as a premise. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X S Y Z : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ Z) (F : S ⟶ Z)
  (C : S.OpenCover)
  (f : ∀ i : C.I₀, pullback p (C.f i) ⟶ Y)
  (hf : ∀ i j, pullback.fst (pullback.fst p (C.f i)) (pullback.fst p (C.f j)) ≫ f i =
    pullback.snd (pullback.fst p (C.f i)) (pullback.fst p (C.f j)) ≫ f j)

def gluedCartesianCarrierMap : X ⟶ Y :=
  Scheme.Cover.glueMorphisms (C.pullback₁ p) f hf

@[reassoc] theorem gluedCartesianCarrierMap_chart (i : C.I₀) :
    pullback.fst p (C.f i) ≫ gluedCartesianCarrierMap p C f hf = f i :=
  Scheme.Cover.ι_glueMorphisms (C.pullback₁ p) f hf i

theorem gluedCartesianCarrierMap_isPullback
    (hcart : ∀ i, IsPullback (f i) (pullback.snd p (C.f i)) q (C.f i ≫ F)) :
    IsPullback (gluedCartesianCarrierMap p C f hf) p q F := by
  apply IsPullback.flip
  apply Scheme.isPullback_of_openCover p (gluedCartesianCarrierMap p C f hf) F q C
  intro i
  change IsPullback (pullback.snd p (C.f i))
    (pullback.fst p (C.f i) ≫ gluedCartesianCarrierMap p C f hf) (C.f i ≫ F) q
  rw [gluedCartesianCarrierMap_chart]
  exact (hcart i).flip

def gluedCartesianCarrierIso
    (hcart : ∀ i, IsPullback (f i) (pullback.snd p (C.f i)) q (C.f i ≫ F)) :
    X ≅ pullback q F :=
  (gluedCartesianCarrierMap_isPullback p q F C f hf hcart).isoPullback

@[reassoc] theorem gluedCartesianCarrierIso_hom_fst
    (hcart : ∀ i, IsPullback (f i) (pullback.snd p (C.f i)) q (C.f i ≫ F)) :
    (gluedCartesianCarrierIso p q F C f hf hcart).hom ≫ pullback.fst q F =
      gluedCartesianCarrierMap p C f hf :=
  (gluedCartesianCarrierMap_isPullback p q F C f hf hcart).isoPullback_hom_fst

@[reassoc] theorem gluedCartesianCarrierIso_hom_snd
    (hcart : ∀ i, IsPullback (f i) (pullback.snd p (C.f i)) q (C.f i ≫ F)) :
    (gluedCartesianCarrierIso p q F C f hf hcart).hom ≫ pullback.snd q F = p :=
  (gluedCartesianCarrierMap_isPullback p q F C f hf hcart).isoPullback_hom_snd

theorem gluedCartesianCarrierMap_section (s : S ⟶ X) (t : S ⟶ Y)
    (si : ∀ i, C.X i ⟶ pullback p (C.f i))
    (hsi : ∀ i, si i ≫ pullback.fst p (C.f i) = C.f i ≫ s)
    (hmark : ∀ i, si i ≫ f i = C.f i ≫ t) :
    s ≫ gluedCartesianCarrierMap p C f hf = t := by
  apply C.hom_ext
  intro i
  rw [← Category.assoc,← hsi i,Category.assoc,gluedCartesianCarrierMap_chart]
  exact hmark i

end VasiuICM
#print axioms VasiuICM.gluedCartesianCarrierMap
#print axioms VasiuICM.gluedCartesianCarrierMap_isPullback
#print axioms VasiuICM.gluedCartesianCarrierIso
#print axioms VasiuICM.gluedCartesianCarrierIso_hom_fst
#print axioms VasiuICM.gluedCartesianCarrierIso_hom_snd
#print axioms VasiuICM.gluedCartesianCarrierMap_section
