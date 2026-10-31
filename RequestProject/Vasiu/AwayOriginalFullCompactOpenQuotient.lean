import RequestProject.Vasiu.AwayOriginalCompactOpenResidualAction
import RequestProject.Vasiu.AffineAutInvariantQuotientNonfreeDescent
import RequestProject.Vasiu.FiniteLevelResidualQuotientComposition

/-! actual quotients of the unchanged original limit for EVERY
compact open of the existing represented away group. The finite normal core,
residual action and further invariant quotient are constructed; no quotient,
freeness, flatness, or limit-existence assumption is supplied.
This does not claim continuity or smoothness of
arbitrary nonfree finite quotients. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
namespace FiniteLevel
universe u v

/-- A quotient by all of the restricted U-action is exactly the quotient by
U for the original ambient action. -/
theorem isFiniteLevelQuotient_of_restriction_top
    {G : Type v} [Group G] {S X Q : Scheme.{u}} {f : X ⟶ S}
    (ρ : HeckeAction G f) (U : Subgroup G) {π : X ⟶ Q}
    (hπ : IsFiniteLevelQuotient (ρ.comp U.subtype) (⊤ : Subgroup U) π) :
    IsFiniteLevelQuotient ρ U π where
  invariant := by
    intro g hg
    exact hπ.invariant ⟨g,hg⟩ (Subgroup.mem_top _)
  universal := by
    intro Z a ha
    apply hπ.universal a
    intro u hu
    exact ha u.val u.property

end FiniteLevel
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree FiniteLevel
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance fullCompactOpenQuotientTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
local instance fullCompactOpenQuotientTopologicalGroup : IsTopologicalGroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  awayRepresentedPoint_isTopologicalGroup p hp
variable (U : CompactOpenSubgroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))
  (D : CompactOpenNormalCoreData U (generalLinearTwoAwayFromPPrincipalLevel p hp 3))
local instance fullCoreNormal : D.subgroup.Normal := D.normal
local instance fullCoreFinite : Finite (U.toSubgroup ⧸ D.subgroup) := D.quotient_finite

/-- Affineness comes from the checked finite coefficient-base morphism of
the SAME below-K(3) quotient. -/
local instance fullCoreQuotientAffine : IsAffine
    (awayCompactOpenOriginalQuotientScheme p hp hp5 D.ambient D.ambient_le) := by
  let b := awayCompactOpenOriginalQuotientBase p hp hp5 D.ambient D.ambient_le
  letI : IsFinite b :=
    (awayCompactOpenOriginalQuotientBase_finiteEtale_surjective p hp hp5 D.ambient D.ambient_le).1
  exact isAffine_of_isAffineHom b

/-- The actual second quotient of the unchanged core-level affine scheme. -/
def awayOriginalCoreFullQuotientScheme : Scheme :=
  affineAutInvariantQuotient
    (awayCompactOpenOriginalQuotientStructureMorphism p hp hp5 D.ambient D.ambient_le)
    (awayOriginalCompactOpenResidualAction p hp hp5 U D)

def awayOriginalCoreResidualQuotientMap :
    awayCompactOpenOriginalQuotientScheme p hp hp5 D.ambient D.ambient_le ⟶
      awayOriginalCoreFullQuotientScheme p hp hp5 U D :=
  affineAutInvariantQuotientProjection
    (awayCompactOpenOriginalQuotientStructureMorphism p hp hp5 D.ambient D.ambient_le)
    (awayOriginalCompactOpenResidualAction p hp hp5 U D)

def awayOriginalCoreFullQuotientMap :
    originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing) ⟶
      awayOriginalCoreFullQuotientScheme p hp hp5 U D :=
  awayCompactOpenOriginalLimitQuotientMap p hp hp5 D.ambient D.ambient_le ≫
    awayOriginalCoreResidualQuotientMap p hp hp5 U D

/-- Repackaging over the original arithmetic map does not alter ANY
residual-action scheme map. -/
theorem awayOriginalResidualAction_toHom_derived (g : U.toSubgroup ⧸ D.subgroup) :
    (awayOriginalCompactOpenResidualAction p hp hp5 U D g).toHom =
      (awayOriginalCoreResidualDerivedAction p hp hp5 U D g).toHom := rfl

/-- This is the genuine second universal property, produced by nonfree
finite invariant descent, not assumed from the first quotient. -/
theorem awayOriginalCoreResidual_isQuotient :
    IsFiniteLevelQuotient
      (normalQuotientResidualAction
        ((awayOriginalRepresentedLimitAction p hp hp5).comp U.toSubgroup.subtype)
        D.subgroup (awayOriginalCoreRestrictedQuotient p hp hp5 U D))
      (⊤ : Subgroup (U.toSubgroup ⧸ D.subgroup))
      (awayOriginalCoreResidualQuotientMap p hp hp5 U D) where
  invariant := by
    intro g hg
    change (awayOriginalCoreResidualDerivedAction p hp hp5 U D g).toHom ≫ _ = _
    rw [←awayOriginalResidualAction_toHom_derived p hp hp5 U D g]
    exact affineAutInvariantQuotientProjection_invariant
      (awayCompactOpenOriginalQuotientStructureMorphism p hp hp5 D.ambient D.ambient_le)
      (awayOriginalCompactOpenResidualAction p hp hp5 U D) g
  universal := by
    intro Z a ha
    apply affineAutInvariantQuotient_nonfree_descent
      (awayCompactOpenOriginalQuotientStructureMorphism p hp hp5 D.ambient D.ambient_le)
      (awayOriginalCompactOpenResidualAction p hp hp5 U D) a
    intro g
    change (awayOriginalCompactOpenResidualAction p hp hp5 U D g).toHom ≫ a = a
    rw [awayOriginalResidualAction_toHom_derived p hp hp5 U D g]
    exact ha g (Subgroup.mem_top _)

theorem awayOriginalCoreFull_isQuotient :
    IsFiniteLevelQuotient (awayOriginalRepresentedLimitAction p hp hp5) U.toSubgroup
      (awayOriginalCoreFullQuotientMap p hp hp5 U D) := by
  apply isFiniteLevelQuotient_of_restriction_top
    (awayOriginalRepresentedLimitAction p hp hp5) U.toSubgroup
  exact residualQuotient_composite_isQuotient
    ((awayOriginalRepresentedLimitAction p hp hp5).comp U.toSubgroup.subtype)
    D.subgroup (awayOriginalCoreRestrictedQuotient p hp hp5 U D)
    (awayOriginalCoreResidual_isQuotient p hp hp5 U D)

/-- The core is chosen by the checked producer INSIDE U. No extra normality
of U in the ambient group is requested. -/
def awayOriginalFullCompactOpenQuotient :
    FiniteLevelQuotient (awayOriginalRepresentedLimitAction p hp hp5) U.toSubgroup where
  Q := awayOriginalCoreFullQuotientScheme p hp hp5 U
    (awayOriginalCompactOpenNormalCore p hp hp5 U)
  proj := awayOriginalCoreFullQuotientMap p hp hp5 U
    (awayOriginalCompactOpenNormalCore p hp hp5 U)
  isQuotient := awayOriginalCoreFull_isQuotient p hp hp5 U
    (awayOriginalCompactOpenNormalCore p hp hp5 U)

@[simp] theorem awayOriginalFullCompactOpenQuotient_projection :
    (awayOriginalFullCompactOpenQuotient p hp hp5 U).proj =
      awayCompactOpenOriginalLimitQuotientMap p hp hp5
        (awayOriginalCompactOpenNormalCore p hp hp5 U).ambient
        (awayOriginalCompactOpenNormalCore p hp hp5 U).ambient_le ≫
      awayOriginalCoreResidualQuotientMap p hp hp5 U
        (awayOriginalCompactOpenNormalCore p hp hp5 U) := rfl

/-- Actual full compact-open finite-level system for the existing
represented group and its checked action on the original limit. -/
def awayOriginalFullFiniteLevelSystem :
    FiniteLevelSystem (awayOriginalRepresentedLimitAction p hp hp5) :=
  fun U => awayOriginalFullCompactOpenQuotient p hp hp5 U

end VasiuICM
#print axioms VasiuICM.awayOriginalCoreResidual_isQuotient
#print axioms VasiuICM.awayOriginalCoreFull_isQuotient
#print axioms VasiuICM.awayOriginalFullCompactOpenQuotient
#print axioms VasiuICM.awayOriginalFullFiniteLevelSystem
