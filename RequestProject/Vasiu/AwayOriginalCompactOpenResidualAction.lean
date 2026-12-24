import RequestProject.Vasiu.AwayOriginalCompactOpenNormalCore
import RequestProject.Vasiu.AwayOriginalFullActionBelowThreeQuotient
import RequestProject.Vasiu.FiniteLevelNormalizerQuotientAction

/-! Actual finite residual U/N action on the SAME original
below-K(3) quotient, over its original arithmetic ground. N is normal only in
U. No freeness or existence of the further quotient is claimed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
namespace FiniteLevel
universe u v
 theorem isFiniteLevelQuotient_subgroupImage
    {G : Type v} [Group G] {S X Q : Scheme.{u}} {f : X ⟶ S}
    (ρ : HeckeAction G f) (U : Subgroup G) (N : Subgroup U)
    {π : X ⟶ Q} (hπ : IsFiniteLevelQuotient ρ (N.map U.subtype) π) :
    IsFiniteLevelQuotient (ρ.comp U.subtype) N π where
  invariant := by
    intro n hn
    exact hπ.invariant n.val ⟨n, hn, rfl⟩
  universal := by
    intro Z g hg
    apply hπ.universal g
    rintro x ⟨n, hn, rfl⟩
    exact hg n hn
end FiniteLevel

open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree FiniteLevel
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance residualOriginalTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
local instance residualOriginalTopologicalGroup : IsTopologicalGroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  awayRepresentedPoint_isTopologicalGroup p hp
variable (U : CompactOpenSubgroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))
  (D : CompactOpenNormalCoreData U (generalLinearTwoAwayFromPPrincipalLevel p hp 3))
local instance residualCoreNormal : D.subgroup.Normal := D.normal
local instance residualCoreFinite : Finite (U.toSubgroup ⧸ D.subgroup) := D.quotient_finite

 def awayOriginalCoreRestrictedQuotient :
    IsFiniteLevelQuotient
      ((awayOriginalRepresentedLimitAction p hp hp5).comp U.toSubgroup.subtype)
      D.subgroup
      (awayCompactOpenOriginalLimitQuotientMap p hp hp5 D.ambient D.ambient_le) :=
  isFiniteLevelQuotient_subgroupImage (awayOriginalRepresentedLimitAction p hp hp5)
    U.toSubgroup D.subgroup
    (awayOriginalFullActionBelowThree_isQuotient p hp hp5 D.ambient D.ambient_le)

 theorem awayOriginalCoreRestrictedQuotient_structure :
    (awayOriginalCoreRestrictedQuotient p hp hp5 U D).structMor =
      awayCompactOpenOriginalQuotientStructureMorphism p hp hp5 D.ambient D.ambient_le := by
  apply (awayOriginalCoreRestrictedQuotient p hp hp5 U D).hom_ext
  exact (awayOriginalCoreRestrictedQuotient p hp hp5 U D).proj_structMor.trans
    (awayCompactOpenOriginalLimitQuotientMap_structureMorphism p hp hp5 D.ambient D.ambient_le).symm

 def awayOriginalCoreResidualDerivedAction :
    HeckeAction (U.toSubgroup ⧸ D.subgroup)
      (awayOriginalCoreRestrictedQuotient p hp hp5 U D).structMor :=
  normalQuotientResidualAction
    ((awayOriginalRepresentedLimitAction p hp hp5).comp U.toSubgroup.subtype)
    D.subgroup (awayOriginalCoreRestrictedQuotient p hp hp5 U D)

/-- The same scheme maps, now explicitly typed over the original arithmetic map. -/
 def awayOriginalCompactOpenResidualAction :
    HeckeAction (U.toSubgroup ⧸ D.subgroup)
      (awayCompactOpenOriginalQuotientStructureMorphism p hp hp5 D.ambient D.ambient_le) :=
  groundActionOfContravariantMaps _
    (fun g => (awayOriginalCoreResidualDerivedAction p hp hp5 U D g).toHom)
    (by (try dsimp only); rw [map_one, AutOver.toHom_one])
    (by intro g h; (try dsimp only); rw [map_mul, AutOver.toHom_mul])
    (by
      intro g
      rw [← awayOriginalCoreRestrictedQuotient_structure p hp hp5 U D]
      exact AutOver.toHom_over (awayOriginalCoreResidualDerivedAction p hp hp5 U D g))

@[reassoc] theorem awayOriginalCompactOpenResidualAction_projection (g : U.toSubgroup) :
    awayCompactOpenOriginalLimitQuotientMap p hp hp5 D.ambient D.ambient_le ≫
      (awayOriginalCompactOpenResidualAction p hp hp5 U D (QuotientGroup.mk g)).toHom =
    (awayOriginalRepresentedLimitAction p hp hp5 g.val).asIso.hom.left ≫
      awayCompactOpenOriginalLimitQuotientMap p hp hp5 D.ambient D.ambient_le :=
  normalQuotientResidualAction_projection
    ((awayOriginalRepresentedLimitAction p hp hp5).comp U.toSubgroup.subtype)
    D.subgroup (awayOriginalCoreRestrictedQuotient p hp hp5 U D) g

/-- The finite group is actual U/N; no replacement by a residual matrix image. -/
 theorem awayOriginalCompactOpenResidualGroup_finite :
    Finite (U.toSubgroup ⧸ D.subgroup) := D.quotient_finite

end VasiuICM
#print axioms VasiuICM.awayOriginalCompactOpenResidualAction
#print axioms VasiuICM.awayOriginalCompactOpenResidualAction_projection
