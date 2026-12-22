import RequestProject.Vasiu.OriginalPrescribedLimitRingRepresentatives
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Comma.Over.Pullback

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual base-changed stage diagram. Native pushouts retain the original
stage morphisms; filtered colimits and map/equality descent are produced by
existing categorical theorems, with no conditional colimit premise. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (C : CommRingCat)
variable (f : (originalPrescribedDrinfeldRingDiagram R).obj i ⟶ C)

def originalStageBaseChangeUnderDiagram : Under i ⥤ Under C :=
  Under.post (X := i) (originalPrescribedDrinfeldRingDiagram R) ⋙ Under.pushout f

def originalStageBaseChangeUnderCocone : Cocone (originalStageBaseChangeUnderDiagram R i C f) :=
  (Under.pushout f).mapCocone ((colimit.cocone (originalPrescribedDrinfeldRingDiagram R)).underPost i)

def originalStageBaseChangeUnderIsColimit :
    IsColimit (originalStageBaseChangeUnderCocone R i C f) :=
  isColimitOfPreserves (Under.pushout f)
    ((colimit.isColimit (originalPrescribedDrinfeldRingDiagram R)).underPost i)

def originalStageBaseChangeDiagram : Under i ⥤ CommRingCat :=
  originalStageBaseChangeUnderDiagram R i C f ⋙ Under.forget C

def originalStageBaseChangeCocone : Cocone (originalStageBaseChangeDiagram R i C f) :=
  (Under.forget C).mapCocone (originalStageBaseChangeUnderCocone R i C f)

def originalStageBaseChangeIsColimit :
    IsColimit (originalStageBaseChangeCocone R i C f) :=
  isColimitOfPreserves (Under.forget C) (originalStageBaseChangeUnderIsColimit R i C f)

def originalStageBaseChangeGround : (Functor.const (Under i)).obj C ⟶
    originalStageBaseChangeDiagram R i C f where
  app j := (originalStageBaseChangeUnderDiagram R i C f).obj j |>.hom
  naturality j k h := by
    simpa only [Category.id_comp] using! (Under.w ((originalStageBaseChangeUnderDiagram R i C f).map h)).symm

theorem originalStageBaseChange_map_descends
    (S : CommRingCat) (a : C ⟶ S) (ha : a.hom.FinitePresentation)
    (g : S ⟶ (originalStageBaseChangeCocone R i C f).pt)
    (hg : a ≫ g = (originalStageBaseChangeUnderCocone R i C f).pt.hom) :
    ∃ j : Under i, ∃ g0 : S ⟶ (originalStageBaseChangeDiagram R i C f).obj j,
      a ≫ g0 = (originalStageBaseChangeGround R i C f).app j ∧
      g = g0 ≫ (originalStageBaseChangeCocone R i C f).ι.app j := by
  apply RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit C
    (originalStageBaseChangeDiagram R i C f) (originalStageBaseChangeGround R i C f)
    a (originalStageBaseChangeCocone R i C f)
    (originalStageBaseChangeIsColimit R i C f) ha g
  intro j
  rw [hg]
  exact (Under.w ((originalStageBaseChangeUnderCocone R i C f).ι.app j)).symm

theorem originalStageBaseChange_maps_eventually_equal
    (S : CommRingCat) (a : C ⟶ S) (ha : a.hom.EssFiniteType)
    (j k : Under i)
    (u : S ⟶ (originalStageBaseChangeDiagram R i C f).obj j)
    (v : S ⟶ (originalStageBaseChangeDiagram R i C f).obj k)
    (hu : a ≫ u = (originalStageBaseChangeGround R i C f).app j)
    (hv : a ≫ v = (originalStageBaseChangeGround R i C f).app k)
    (he : u ≫ (originalStageBaseChangeCocone R i C f).ι.app j =
      v ≫ (originalStageBaseChangeCocone R i C f).ι.app k) :
    ∃ (l : Under i) (hj : j ⟶ l) (hk : k ⟶ l),
      u ≫ (originalStageBaseChangeDiagram R i C f).map hj =
        v ≫ (originalStageBaseChangeDiagram R i C f).map hk := by
  exact RingHom.EssFiniteType.exists_comp_map_eq_of_isColimit C
    (originalStageBaseChangeDiagram R i C f) (originalStageBaseChangeGround R i C f)
    a (originalStageBaseChangeCocone R i C f)
    (originalStageBaseChangeIsColimit R i C f) ha u hu v hv he

open scoped TensorProduct

def originalStageBaseChange_stageTensorIso (j : Under i) :
    letI hstage : Algebra ((originalPrescribedDrinfeldRingDiagram R).obj i)
      ((originalPrescribedDrinfeldRingDiagram R).obj j.right) :=
      ((originalPrescribedDrinfeldRingDiagram R).map j.hom).hom.toAlgebra
    letI hcoeff : Algebra ((originalPrescribedDrinfeldRingDiagram R).obj i) C := f.hom.toAlgebra
    (originalStageBaseChangeDiagram R i C f).obj j ≅
      CommRingCat.of (((originalPrescribedDrinfeldRingDiagram R).obj j.right) ⊗[
        (originalPrescribedDrinfeldRingDiagram R).obj i] C) := by
  letI hstage : Algebra ((originalPrescribedDrinfeldRingDiagram R).obj i)
      ((originalPrescribedDrinfeldRingDiagram R).obj j.right) :=
      ((originalPrescribedDrinfeldRingDiagram R).map j.hom).hom.toAlgebra
  letI hcoeff : Algebra ((originalPrescribedDrinfeldRingDiagram R).obj i) C := f.hom.toAlgebra
  exact (CommRingCat.isPushout_tensorProduct
    ((originalPrescribedDrinfeldRingDiagram R).obj i)
    ((originalPrescribedDrinfeldRingDiagram R).obj j.right) C).isoPushout.symm

def originalStageBaseChange_limitTensorIso :
    letI hfull : Algebra ((originalPrescribedDrinfeldRingDiagram R).obj i)
      (originalPrescribedDrinfeldLimitRing R) :=
      (originalPrescribedLevelToLimitRing R i).toAlgebra
    letI hcoeff : Algebra ((originalPrescribedDrinfeldRingDiagram R).obj i) C := f.hom.toAlgebra
    (originalStageBaseChangeCocone R i C f).pt ≅
      CommRingCat.of ((originalPrescribedDrinfeldLimitRing R) ⊗[
        (originalPrescribedDrinfeldRingDiagram R).obj i] C) := by
  letI hfull : Algebra ((originalPrescribedDrinfeldRingDiagram R).obj i)
      (originalPrescribedDrinfeldLimitRing R) :=
      (originalPrescribedLevelToLimitRing R i).toAlgebra
  letI hcoeff : Algebra ((originalPrescribedDrinfeldRingDiagram R).obj i) C := f.hom.toAlgebra
  exact (CommRingCat.isPushout_tensorProduct
    ((originalPrescribedDrinfeldRingDiagram R).obj i)
    (originalPrescribedDrinfeldLimitRing R) C).isoPushout.symm

theorem originalStageBaseChange_finite_maps_descend
    (t : ℕ) (S : Fin t → CommRingCat) (a : ∀ z, C ⟶ S z)
    (ha : ∀ z, (a z).hom.FinitePresentation)
    (g : ∀ z, S z ⟶ (originalStageBaseChangeCocone R i C f).pt)
    (hg : ∀ z, a z ≫ g z = (originalStageBaseChangeUnderCocone R i C f).pt.hom) :
    ∃ j : Under i, ∃ g0 : ∀ z, S z ⟶ (originalStageBaseChangeDiagram R i C f).obj j,
      (∀ z, a z ≫ g0 z = (originalStageBaseChangeGround R i C f).app j) ∧
      ∀ z, g z = g0 z ≫ (originalStageBaseChangeCocone R i C f).ι.app j := by
  classical
  choose j g0 hbase hcomp using fun z =>
    originalStageBaseChange_map_descends R i C f (S z) (a z) (ha z) (g z) (hg z)
  obtain ⟨k,hk⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
  let h (z : Fin t) : j z ⟶ k :=
    Classical.choice (hk (Finset.mem_image.mpr ⟨z,Finset.mem_univ z,rfl⟩))
  refine ⟨k,fun z => g0 z ≫ (originalStageBaseChangeDiagram R i C f).map (h z),?_,?_⟩
  · intro z
    rw [← Category.assoc,hbase z]
    exact Under.w ((originalStageBaseChangeUnderDiagram R i C f).map (h z))
  · intro z
    rw [Category.assoc,(originalStageBaseChangeCocone R i C f).w (h z)]
    exact hcomp z


theorem originalStageBaseChange_finite_equalities_descend
    (t : ℕ) (S : Fin t → CommRingCat) (a : ∀ z, C ⟶ S z)
    (ha : ∀ z, (a z).hom.EssFiniteType) (j k : Fin t → Under i)
    (u : ∀ z, S z ⟶ (originalStageBaseChangeDiagram R i C f).obj (j z))
    (v : ∀ z, S z ⟶ (originalStageBaseChangeDiagram R i C f).obj (k z))
    (hu : ∀ z, a z ≫ u z = (originalStageBaseChangeGround R i C f).app (j z))
    (hv : ∀ z, a z ≫ v z = (originalStageBaseChangeGround R i C f).app (k z))
    (he : ∀ z, u z ≫ (originalStageBaseChangeCocone R i C f).ι.app (j z) =
      v z ≫ (originalStageBaseChangeCocone R i C f).ι.app (k z)) :
    ∃ l : Under i, ∃ (hj : ∀ z, j z ⟶ l) (hk : ∀ z, k z ⟶ l),
      ∀ z, u z ≫ (originalStageBaseChangeDiagram R i C f).map (hj z) =
        v z ≫ (originalStageBaseChangeDiagram R i C f).map (hk z) := by
  classical
  choose l hj hk hl using fun z => originalStageBaseChange_maps_eventually_equal
    R i C f (S z) (a z) (ha z) (j z) (k z) (u z) (v z) (hu z) (hv z) (he z)
  obtain ⟨q,hq⟩ := IsFiltered.sup_objs_exists (Finset.univ.image l)
  let h (z : Fin t) : l z ⟶ q :=
    Classical.choice (hq (Finset.mem_image.mpr ⟨z,Finset.mem_univ z,rfl⟩))
  refine ⟨q,fun z => hj z ≫ h z,fun z => hk z ≫ h z,?_⟩
  intro z
  rw [Functor.map_comp,Functor.map_comp,← Category.assoc,← Category.assoc,hl z]


theorem originalStageBaseChange_stageTensorIso_ground (j : Under i) :
    letI hstage : Algebra ((originalPrescribedDrinfeldRingDiagram R).obj i)
      ((originalPrescribedDrinfeldRingDiagram R).obj j.right) :=
      ((originalPrescribedDrinfeldRingDiagram R).map j.hom).hom.toAlgebra
    letI hcoeff : Algebra ((originalPrescribedDrinfeldRingDiagram R).obj i) C := f.hom.toAlgebra
    (originalStageBaseChangeGround R i C f).app j ≫
      (originalStageBaseChange_stageTensorIso R i C f j).hom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : C →+*
        ((originalPrescribedDrinfeldRingDiagram R).obj j.right) ⊗[
          (originalPrescribedDrinfeldRingDiagram R).obj i] C) := by
  letI hstage : Algebra ((originalPrescribedDrinfeldRingDiagram R).obj i)
      ((originalPrescribedDrinfeldRingDiagram R).obj j.right) :=
      ((originalPrescribedDrinfeldRingDiagram R).map j.hom).hom.toAlgebra
  letI hcoeff : Algebra ((originalPrescribedDrinfeldRingDiagram R).obj i) C := f.hom.toAlgebra
  exact (CommRingCat.isPushout_tensorProduct
    ((originalPrescribedDrinfeldRingDiagram R).obj i)
    ((originalPrescribedDrinfeldRingDiagram R).obj j.right) C).inr_isoPushout_inv

theorem originalStageBaseChange_limitTensorIso_ground :
    letI hfull : Algebra ((originalPrescribedDrinfeldRingDiagram R).obj i)
      (originalPrescribedDrinfeldLimitRing R) := (originalPrescribedLevelToLimitRing R i).toAlgebra
    letI hcoeff : Algebra ((originalPrescribedDrinfeldRingDiagram R).obj i) C := f.hom.toAlgebra
    (originalStageBaseChangeUnderCocone R i C f).pt.hom ≫
      (originalStageBaseChange_limitTensorIso R i C f).hom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : C →+*
        (originalPrescribedDrinfeldLimitRing R) ⊗[
          (originalPrescribedDrinfeldRingDiagram R).obj i] C) := by
  letI hfull : Algebra ((originalPrescribedDrinfeldRingDiagram R).obj i)
      (originalPrescribedDrinfeldLimitRing R) := (originalPrescribedLevelToLimitRing R i).toAlgebra
  letI hcoeff : Algebra ((originalPrescribedDrinfeldRingDiagram R).obj i) C := f.hom.toAlgebra
  exact (CommRingCat.isPushout_tensorProduct
    ((originalPrescribedDrinfeldRingDiagram R).obj i)
    (originalPrescribedDrinfeldLimitRing R) C).inr_isoPushout_inv

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageBaseChange_map_descends
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageBaseChange_maps_eventually_equal

#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageBaseChange_finite_maps_descend

#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageBaseChange_finite_equalities_descend
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageBaseChange_stageTensorIso_ground
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalStageBaseChange_limitTensorIso_ground
