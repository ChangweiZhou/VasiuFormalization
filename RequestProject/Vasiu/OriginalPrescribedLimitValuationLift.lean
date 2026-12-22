import RequestProject.Vasiu.OriginalPrescribedStageValuationLift
import RequestProject.Vasiu.OriginalPrescribedDrinfeldAffineLimit

/-! A genuine point extension in the constructed affine inverse limit.
Every finite-stage lift is produced by properness. Their compatibility follows
from uniqueness, and the actual native limit universal property glues them.
Only the already constructed coefficient extension and its exact generic
readback are inputs; no infinite-level extension property is assumed. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R0 R K : Type) [CommRing R0] [CommRing R] [IsDomain R] [ValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
variable (b : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (CoordinateRing R0)))
  (h : Spec (CommRingCat.of K) ⟶ originalPrescribedDrinfeldLimitScheme R0)
  (hbase : h ≫ originalPrescribedDrinfeldLimitBase R0 =
    Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ b)

def originalPrescribedLimitStageExtension (r : ThreeDivisibleUnitDrinfeldLevel R0) : Spec (CommRingCat.of R) ⟶
    Spec (CommRingCat.of (originalPrescribedDrinfeldAlgebra R0 r.val r.property).carrier) :=
  Classical.choose (originalPrescribedStage_existsUnique_valuationLift R0 R K r b
    (h ≫ originalPrescribedDrinfeldLimitProjection R0 r) (by
      rw [Category.assoc,originalPrescribedDrinfeldLimitProjection_over]
      exact hbase))

theorem originalPrescribedLimitStageExtension_spec (r : ThreeDivisibleUnitDrinfeldLevel R0) :
    Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
      originalPrescribedLimitStageExtension R0 R K b h hbase r =
        h ≫ originalPrescribedDrinfeldLimitProjection R0 r ∧
    originalPrescribedLimitStageExtension R0 R K b h hbase r ≫
      (originalPrescribedDrinfeldAlgebra R0 r.val r.property).baseMap = b :=
  (Classical.choose_spec (originalPrescribedStage_existsUnique_valuationLift R0 R K r b
    (h ≫ originalPrescribedDrinfeldLimitProjection R0 r) (by
      rw [Category.assoc,originalPrescribedDrinfeldLimitProjection_over]
      exact hbase))).1

theorem originalPrescribedLimitStageExtension_unique (r : ThreeDivisibleUnitDrinfeldLevel R0)
    (s : Spec (CommRingCat.of R) ⟶
      Spec (CommRingCat.of (originalPrescribedDrinfeldAlgebra R0 r.val r.property).carrier))
    (hs : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s =
        h ≫ originalPrescribedDrinfeldLimitProjection R0 r ∧
      s ≫ (originalPrescribedDrinfeldAlgebra R0 r.val r.property).baseMap = b) :
    s = originalPrescribedLimitStageExtension R0 R K b h hbase r :=
  (Classical.choose_spec (originalPrescribedStage_existsUnique_valuationLift R0 R K r b
    (h ≫ originalPrescribedDrinfeldLimitProjection R0 r) (by
      rw [Category.assoc,originalPrescribedDrinfeldLimitProjection_over]
      exact hbase))).2 s hs

theorem originalPrescribedLimitStageExtension_compat {i j : ThreeDivisibleUnitDrinfeldLevel R0} (hij : i ≤ j) :
    originalPrescribedLimitStageExtension R0 R K b h hbase j ≫
      originalPrescribedDrinfeldTransitionMap R0 (show i.val ≤ j.val from hij) i.property (originalPrescribedDrinfeldAlgebra R0 i.val i.property) (originalPrescribedDrinfeldAlgebra R0 j.val j.property) =
    originalPrescribedLimitStageExtension R0 R K b h hbase i := by
  apply originalPrescribedLimitStageExtension_unique
  constructor
  · rw [← Category.assoc,(originalPrescribedLimitStageExtension_spec R0 R K b h hbase j).1,
      Category.assoc,originalPrescribedDrinfeldLimitProjection_compat R0 hij]
  · rw [Category.assoc,originalPrescribedDrinfeldTransitionMap_over]
    exact (originalPrescribedLimitStageExtension_spec R0 R K b h hbase j).2

def originalPrescribedLimitExtensionCone : Cone (originalPrescribedDrinfeldDiagram R0) where
  pt := Spec (CommRingCat.of R)
  π :=
    { app := fun i => originalPrescribedLimitStageExtension R0 R K b h hbase i.unop
      naturality := by
        intro i j f
        have hf : f = (homOfLE (leOfHom f.unop)).op := Subsingleton.elim _ _
        rw [hf, originalPrescribedDrinfeldDiagram_map]
        simpa only [Functor.const,Category.id_comp] using!
          (originalPrescribedLimitStageExtension_compat R0 R K b h hbase
            (leOfHom f.unop)).symm }


def originalPrescribedLimitValuationExtension : Spec (CommRingCat.of R) ⟶
    originalPrescribedDrinfeldLimitScheme R0 :=
  (originalPrescribedDrinfeldLimitCone_isLimit R0).lift
    (originalPrescribedLimitExtensionCone R0 R K b h hbase)

@[reassoc] theorem originalPrescribedLimitValuationExtension_projection (r : ThreeDivisibleUnitDrinfeldLevel R0) :
    originalPrescribedLimitValuationExtension R0 R K b h hbase ≫
      originalPrescribedDrinfeldLimitProjection R0 r =
      originalPrescribedLimitStageExtension R0 R K b h hbase r := by
  simpa only [originalPrescribedDrinfeldLimitCone_projection] using!
    (originalPrescribedDrinfeldLimitCone_isLimit R0).fac
      (originalPrescribedLimitExtensionCone R0 R K b h hbase) (op r)

theorem originalPrescribedLimitValuationExtension_generic :
    Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
      originalPrescribedLimitValuationExtension R0 R K b h hbase = h := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit R0).hom_ext
  intro j
  rw [originalPrescribedDrinfeldLimitCone_projection]
  rw [Category.assoc,originalPrescribedLimitValuationExtension_projection]
  exact (originalPrescribedLimitStageExtension_spec R0 R K b h hbase j.unop).1

theorem originalPrescribedLimitValuationExtension_over :
    originalPrescribedLimitValuationExtension R0 R K b h hbase ≫
      originalPrescribedDrinfeldLimitBase R0 = b := by
  rw [originalPrescribedDrinfeldLimitBase,← Category.assoc,
    originalPrescribedLimitValuationExtension_projection]
  exact (originalPrescribedLimitStageExtension_spec R0 R K b h hbase (originalUnitDrinfeldLevelThree R0)).2

theorem originalPrescribedLimitValuationExtension_unique
    (s : Spec (CommRingCat.of R) ⟶ originalPrescribedDrinfeldLimitScheme R0)
    (hs : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s = h ∧
      s ≫ originalPrescribedDrinfeldLimitBase R0 = b) :
    s = originalPrescribedLimitValuationExtension R0 R K b h hbase := by
  apply (originalPrescribedDrinfeldLimitCone_isLimit R0).hom_ext
  intro j
  rw [originalPrescribedDrinfeldLimitCone_projection,originalPrescribedLimitValuationExtension_projection]
  apply originalPrescribedLimitStageExtension_unique
  constructor
  · rw [← Category.assoc,hs.1]
  · rw [Category.assoc,originalPrescribedDrinfeldLimitProjection_over,hs.2]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLimitStageExtension_compat
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLimitValuationExtension_generic
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLimitValuationExtension_over
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedLimitValuationExtension_unique
