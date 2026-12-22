import RequestProject.Vasiu.UniversalPrescribedStageValuationLift
import RequestProject.Vasiu.UniversalPrescribedAffineLimit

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
  (h : Spec (CommRingCat.of K) ⟶ prescribedThreePowerLimitScheme R0)
  (hbase : h ≫ prescribedThreePowerLimitBase R0 =
    Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ b)

def prescribedLimitStageExtension (r : ℕ) : Spec (CommRingCat.of R) ⟶
    Spec (CommRingCat.of (prescribedThreePowerAlgebra R0 r).carrier) :=
  Classical.choose (prescribedThreePowerStage_existsUnique_valuationLift R0 R K r b
    (h ≫ prescribedThreePowerLimitProjection R0 r) (by
      rw [Category.assoc,prescribedThreePowerLimitProjection_over]
      exact hbase))

theorem prescribedLimitStageExtension_spec (r : ℕ) :
    Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
      prescribedLimitStageExtension R0 R K b h hbase r =
        h ≫ prescribedThreePowerLimitProjection R0 r ∧
    prescribedLimitStageExtension R0 R K b h hbase r ≫
      (prescribedThreePowerAlgebra R0 r).baseMap = b :=
  (Classical.choose_spec (prescribedThreePowerStage_existsUnique_valuationLift R0 R K r b
    (h ≫ prescribedThreePowerLimitProjection R0 r) (by
      rw [Category.assoc,prescribedThreePowerLimitProjection_over]
      exact hbase))).1

theorem prescribedLimitStageExtension_unique (r : ℕ)
    (s : Spec (CommRingCat.of R) ⟶
      Spec (CommRingCat.of (prescribedThreePowerAlgebra R0 r).carrier))
    (hs : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s =
        h ≫ prescribedThreePowerLimitProjection R0 r ∧
      s ≫ (prescribedThreePowerAlgebra R0 r).baseMap = b) :
    s = prescribedLimitStageExtension R0 R K b h hbase r :=
  (Classical.choose_spec (prescribedThreePowerStage_existsUnique_valuationLift R0 R K r b
    (h ≫ prescribedThreePowerLimitProjection R0 r) (by
      rw [Category.assoc,prescribedThreePowerLimitProjection_over]
      exact hbase))).2 s hs

theorem prescribedLimitStageExtension_compat {i j : ℕ} (hij : i ≤ j) :
    prescribedLimitStageExtension R0 R K b h hbase j ≫
      prescribedThreePowerTransitionLE R0 hij =
    prescribedLimitStageExtension R0 R K b h hbase i := by
  apply prescribedLimitStageExtension_unique
  constructor
  · rw [← Category.assoc,(prescribedLimitStageExtension_spec R0 R K b h hbase j).1,
      Category.assoc,prescribedThreePowerLimitProjection_compat]
  · rw [Category.assoc,prescribedThreePowerTransitionLE_over]
    exact (prescribedLimitStageExtension_spec R0 R K b h hbase j).2

def prescribedLimitExtensionCone : Cone (prescribedThreePowerDiagram R0) where
  pt := Spec (CommRingCat.of R)
  π := NatTrans.ofOpSequence (prescribedLimitStageExtension R0 R K b h hbase) (by
    intro i
    change 𝟙 _ ≫ prescribedLimitStageExtension R0 R K b h hbase i =
      prescribedLimitStageExtension R0 R K b h hbase (i+1) ≫
        prescribedThreePowerTransitionLE R0 (Nat.le_succ i)
    rw [Category.id_comp,prescribedLimitStageExtension_compat])

def prescribedLimitValuationExtension : Spec (CommRingCat.of R) ⟶
    prescribedThreePowerLimitScheme R0 :=
  (prescribedThreePowerLimitCone_isLimit R0).lift
    (prescribedLimitExtensionCone R0 R K b h hbase)

@[reassoc] theorem prescribedLimitValuationExtension_projection (r : ℕ) :
    prescribedLimitValuationExtension R0 R K b h hbase ≫
      prescribedThreePowerLimitProjection R0 r =
      prescribedLimitStageExtension R0 R K b h hbase r := by
  simpa only [prescribedThreePowerLimitCone_projection] using!
    (prescribedThreePowerLimitCone_isLimit R0).fac
      (prescribedLimitExtensionCone R0 R K b h hbase) (op r)

theorem prescribedLimitValuationExtension_generic :
    Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
      prescribedLimitValuationExtension R0 R K b h hbase = h := by
  apply (prescribedThreePowerLimitCone_isLimit R0).hom_ext
  intro j
  rw [prescribedThreePowerLimitCone_projection]
  rw [Category.assoc,prescribedLimitValuationExtension_projection]
  exact (prescribedLimitStageExtension_spec R0 R K b h hbase j.unop).1

theorem prescribedLimitValuationExtension_over :
    prescribedLimitValuationExtension R0 R K b h hbase ≫
      prescribedThreePowerLimitBase R0 = b := by
  rw [prescribedThreePowerLimitBase,← Category.assoc,
    prescribedLimitValuationExtension_projection]
  exact (prescribedLimitStageExtension_spec R0 R K b h hbase 0).2

theorem prescribedLimitValuationExtension_unique
    (s : Spec (CommRingCat.of R) ⟶ prescribedThreePowerLimitScheme R0)
    (hs : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s = h ∧
      s ≫ prescribedThreePowerLimitBase R0 = b) :
    s = prescribedLimitValuationExtension R0 R K b h hbase := by
  apply (prescribedThreePowerLimitCone_isLimit R0).hom_ext
  intro j
  rw [prescribedThreePowerLimitCone_projection,prescribedLimitValuationExtension_projection]
  apply prescribedLimitStageExtension_unique
  constructor
  · rw [← Category.assoc,hs.1]
  · rw [Category.assoc,prescribedThreePowerLimitProjection_over,hs.2]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitStageExtension_compat
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitValuationExtension_generic
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitValuationExtension_over
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedLimitValuationExtension_unique
