import RequestProject.Vasiu.AwayOriginalFullCompactOpenQuotient
import RequestProject.Vasiu.NoetherianAffineInvariantFinitePresentation
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Arithmetic finite-type / finite-presentation geometry
of arbitrary compact-open quotients. Their residual actions may be nonfree:
NO smoothness or étaleness of these arbitrary quotients is asserted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree FiniteLevel
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance fullGeometryTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
local instance fullGeometryTopologicalGroup : IsTopologicalGroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  awayRepresentedPoint_isTopologicalGroup p hp
local instance fullGeometryGroundNoetherian : IsNoetherianRing ((basePrime p hp).localRing) := by
  infer_instance
variable (U : CompactOpenSubgroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))
  (D : CompactOpenNormalCoreData U (generalLinearTwoAwayFromPPrincipalLevel p hp 3))
local instance geometryCoreNormal : D.subgroup.Normal := D.normal
local instance geometryCoreFinite : Finite (U.toSubgroup ⧸ D.subgroup) := D.quotient_finite
local instance geometryCoreAffine : IsAffine
    (awayCompactOpenOriginalQuotientScheme p hp hp5 D.ambient D.ambient_le) := by
  let b := awayCompactOpenOriginalQuotientBase p hp hp5 D.ambient D.ambient_le
  letI : IsFinite b :=
    (awayCompactOpenOriginalQuotientBase_finiteEtale_surjective p hp hp5 D.ambient D.ambient_le).1
  exact isAffine_of_isAffineHom b
local instance geometryCoreSmooth : Smooth
    (awayCompactOpenOriginalQuotientStructureMorphism p hp hp5 D.ambient D.ambient_le) :=
  awayCompactOpenOriginalQuotientStructureMorphism_smooth p hp hp5 D.ambient D.ambient_le

 def awayOriginalCoreFullQuotientStructure :
    awayOriginalCoreFullQuotientScheme p hp hp5 U D ⟶ Spec (.of ((basePrime p hp).localRing)) :=
  affineAutInvariantQuotientStructure
    (awayCompactOpenOriginalQuotientStructureMorphism p hp hp5 D.ambient D.ambient_le)
    (awayOriginalCompactOpenResidualAction p hp hp5 U D)

@[reassoc] theorem awayOriginalCoreFullQuotientMap_structure :
    awayOriginalCoreFullQuotientMap p hp hp5 U D ≫
      awayOriginalCoreFullQuotientStructure p hp hp5 U D =
    originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ((basePrime p hp).localRing)
        (CoordinateRing ((basePrime p hp).localRing)))) := by
  unfold awayOriginalCoreFullQuotientMap awayOriginalCoreResidualQuotientMap
    awayOriginalCoreFullQuotientStructure
  rw [Category.assoc, affineAutInvariantQuotientProjection_over,
    awayCompactOpenOriginalLimitQuotientMap_structureMorphism]

 theorem awayOriginalCoreFullQuotient_isAffine :
    IsAffine (awayOriginalCoreFullQuotientScheme p hp hp5 U D) := by
  unfold awayOriginalCoreFullQuotientScheme affineAutInvariantQuotient
  infer_instance

 theorem awayOriginalCoreFullQuotientStructure_locallyOfFinitePresentation :
    LocallyOfFinitePresentation (awayOriginalCoreFullQuotientStructure p hp hp5 U D) :=
  affineAutInvariantQuotientStructure_locallyOfFinitePresentation_noetherian _ _

 theorem awayOriginalCoreFullQuotientStructure_locallyOfFiniteType :
    LocallyOfFiniteType (awayOriginalCoreFullQuotientStructure p hp hp5 U D) :=
  affineAutInvariantQuotientStructure_locallyOfFiniteType_noetherian _ _

 theorem awayOriginalFullCompactOpenQuotient_structMor :
    (awayOriginalFullCompactOpenQuotient p hp hp5 U).structMor =
      awayOriginalCoreFullQuotientStructure p hp hp5 U
        (awayOriginalCompactOpenNormalCore p hp hp5 U) := by
  apply (awayOriginalFullCompactOpenQuotient p hp hp5 U).isQuotient.hom_ext
  exact (awayOriginalFullCompactOpenQuotient p hp hp5 U).proj_structMor.trans
    (awayOriginalCoreFullQuotientMap_structure p hp hp5 U
      (awayOriginalCompactOpenNormalCore p hp hp5 U)).symm

 theorem awayOriginalFullCompactOpenQuotient_isAffine :
    IsAffine (awayOriginalFullCompactOpenQuotient p hp hp5 U).Q :=
  awayOriginalCoreFullQuotient_isAffine p hp hp5 U (awayOriginalCompactOpenNormalCore p hp hp5 U)

 theorem awayOriginalFullCompactOpenQuotient_geometry :
    IsAffineHom (awayOriginalFullCompactOpenQuotient p hp hp5 U).structMor ∧
    IsSeparated (awayOriginalFullCompactOpenQuotient p hp hp5 U).structMor ∧
    LocallyOfFinitePresentation (awayOriginalFullCompactOpenQuotient p hp hp5 U).structMor ∧
    LocallyOfFiniteType (awayOriginalFullCompactOpenQuotient p hp hp5 U).structMor ∧
    QuasiCompact (awayOriginalFullCompactOpenQuotient p hp hp5 U).structMor := by
  letI := awayOriginalFullCompactOpenQuotient_isAffine p hp hp5 U
  have hfp : LocallyOfFinitePresentation (awayOriginalFullCompactOpenQuotient p hp hp5 U).structMor := by
    rw [awayOriginalFullCompactOpenQuotient_structMor]
    exact awayOriginalCoreFullQuotientStructure_locallyOfFinitePresentation p hp hp5 U _
  letI := hfp
  exact ⟨inferInstance, inferInstance, hfp, inferInstance, inferInstance⟩

end VasiuICM
#print axioms VasiuICM.awayOriginalFullCompactOpenQuotient_structMor
#print axioms VasiuICM.awayOriginalFullCompactOpenQuotient_geometry
