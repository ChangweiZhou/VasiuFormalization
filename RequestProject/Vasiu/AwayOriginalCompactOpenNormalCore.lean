import RequestProject.Vasiu.AwayRepresentedPointTopologicalGroup
import RequestProject.Vasiu.OriginalArithmeticDrinfeldPrincipalCofinality
import RequestProject.Vasiu.StandardModularGL2PrimeToPPrincipalLevel
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.GroupTheory.Index

/-! A finite-index normal subgroup INSIDE the given compact
open U, with actual ambient compact-open image contained in K(3). The existing
represented evaluation topology is retained. No scheme quotient is asserted. -/
noncomputable section
namespace VasiuICM
universe u
namespace FiniteLevel
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

structure CompactOpenNormalCoreData (U : CompactOpenSubgroup G) (K : Subgroup G) where
  subgroup : Subgroup U.toSubgroup
  normal : subgroup.Normal
  finiteIndex : subgroup.FiniteIndex
  ambient_isCompact : IsCompact ((subgroup.map U.toSubgroup.subtype : Subgroup G) : Set G)
  ambient_isOpen : IsOpen ((subgroup.map U.toSubgroup.subtype : Subgroup G) : Set G)
  ambient_le : subgroup.map U.toSubgroup.subtype ≤ K

 def compactOpenNormalCoreData (U : CompactOpenSubgroup G) (K : Subgroup G)
    (hK : IsOpen (K : Set G)) : CompactOpenNormalCoreData U K := by
  letI : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.mp U.isCompact'
  let H : Subgroup U.toSubgroup := K.subgroupOf U.toSubgroup
  have hH : IsOpen (H : Set U.toSubgroup) := hK.preimage continuous_subtype_val
  letI : Finite (U.toSubgroup ⧸ H) := H.quotient_finite_of_isOpen hH
  letI : H.FiniteIndex := H.finiteIndex_of_finite_quotient
  let N := H.normalCore
  have hNc : IsClosed (N : Set U.toSubgroup) :=
    H.normalCore_isClosed (H.isClosed_of_isOpen hH)
  have hNo : IsOpen (N : Set U.toSubgroup) :=
    N.isOpen_of_isClosed_of_finiteIndex hNc
  have himage : ((N.map U.toSubgroup.subtype : Subgroup G) : Set G) =
      Subtype.val '' (N : Set U.toSubgroup) := rfl
  refine {
    subgroup := N, normal := inferInstance, finiteIndex := inferInstance,
    ambient_isCompact := ?_, ambient_isOpen := ?_, ambient_le := ?_ }
  · rw [himage]
    exact hNc.isCompact.image continuous_subtype_val
  · rw [himage]
    exact U.isOpen'.isOpenEmbedding_subtypeVal.isOpenMap _ hNo
  · rintro x ⟨n, hn, rfl⟩
    exact H.normalCore_le hn

 def CompactOpenNormalCoreData.ambient
    {U : CompactOpenSubgroup G} {K : Subgroup G} (D : CompactOpenNormalCoreData U K) :
    CompactOpenSubgroup G where
  toSubgroup := D.subgroup.map U.toSubgroup.subtype
  isCompact' := D.ambient_isCompact
  isOpen' := D.ambient_isOpen

 theorem CompactOpenNormalCoreData.ambient_le_original
    {U : CompactOpenSubgroup G} {K : Subgroup G} (D : CompactOpenNormalCoreData U K) :
    D.ambient.toSubgroup ≤ U.toSubgroup := by
  rintro x ⟨n, hn, rfl⟩
  exact n.property

 theorem CompactOpenNormalCoreData.quotient_finite
    {U : CompactOpenSubgroup G} {K : Subgroup G} (D : CompactOpenNormalCoreData U K) :
    Finite (U.toSubgroup ⧸ D.subgroup) := by
  letI := D.finiteIndex
  infer_instance

end FiniteLevel
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance originalNormalCoreTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
local instance originalNormalCoreTopologicalGroup : IsTopologicalGroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  awayRepresentedPoint_isTopologicalGroup p hp

 def awayOriginalCompactOpenNormalCore
    (U : FiniteLevel.CompactOpenSubgroup
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))) :
    FiniteLevel.CompactOpenNormalCoreData U (generalLinearTwoAwayFromPPrincipalLevel p hp 3) := by
  apply Classical.choice
  obtain ⟨i, hi3, hicop, hiU, hiK⟩ := originalArithmeticDrinfeld_principal_cofinal p hp hp5 U
  have hi0 : i.val ≠ 0 := by have := i.two_le; omega
  let D := FiniteLevel.compactOpenNormalCoreData U
    (generalLinearTwoAwayFromPPrincipalLevel p hp i.val)
    (generalLinearTwoAwayFromPPrincipalLevel_isCompactOpen p hp i.val hi0).2
  exact ⟨{
    subgroup := D.subgroup, normal := D.normal, finiteIndex := D.finiteIndex,
    ambient_isCompact := D.ambient_isCompact, ambient_isOpen := D.ambient_isOpen,
    ambient_le := D.ambient_le.trans hiK }⟩

end VasiuICM
#print axioms VasiuICM.FiniteLevel.compactOpenNormalCoreData
#print axioms VasiuICM.awayOriginalCompactOpenNormalCore
