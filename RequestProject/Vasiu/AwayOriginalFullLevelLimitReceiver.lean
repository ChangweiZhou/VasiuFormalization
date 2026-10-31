import RequestProject.Vasiu.AwayOriginalFullActionBelowThreeQuotient
import RequestProject.Vasiu.AwayBelowThreeOriginalLimit

/-! Any genuine full finite-level quotient system for the
produced action has the SAME original limit. All comparisons are produced
from quotient uniqueness. Existence of the full system is not asserted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve FiniteLevel
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local instance fullLevelReceiverTopology : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology
variable (D : FiniteLevelSystem (awayOriginalRepresentedLimitAction p hp hp5))

 def awayFullLevelBelowComparison (U : AwayBelowThreeCompactOpenLevel p hp) :
    (D U.val).Q ≅ awayBelowThreeLevelScheme p hp hp5 U :=
  FiniteLevelQuotient.comparisonIso (D U.val)
    (awayOriginalFullActionBelowThreeQuotient p hp hp5 U.val U.property)

@[reassoc] theorem awayFullLevelBelowComparison_projection
    (U : AwayBelowThreeCompactOpenLevel p hp) :
    (D U.val).proj ≫ (awayFullLevelBelowComparison p hp hp5 D U).hom =
      awayBelowThreeLevelProjection p hp hp5 U :=
  FiniteLevelQuotient.proj_comparison _ _

 theorem awayFullLevelBelowComparison_transition
    {U V : AwayBelowThreeCompactOpenLevel p hp} (h : U ≤ V) :
    D.transition h ≫ (awayFullLevelBelowComparison p hp hp5 D U).hom =
      (awayFullLevelBelowComparison p hp hp5 D V).hom ≫
        awayBelowThreeLevelTransition p hp hp5 h := by
  apply (D V.val).isQuotient.hom_ext
  calc
    (D V.val).proj ≫ (D.transition h ≫ (awayFullLevelBelowComparison p hp hp5 D U).hom) =
        awayBelowThreeLevelProjection p hp hp5 U := by
      rw [← Category.assoc, D.proj_transition, awayFullLevelBelowComparison_projection]
    _ = (D V.val).proj ≫ ((awayFullLevelBelowComparison p hp hp5 D V).hom ≫
        awayBelowThreeLevelTransition p hp hp5 h) := by
      rw [← Category.assoc, awayFullLevelBelowComparison_projection,
        awayBelowThreeLevelTransition_projection]

variable {Z : Scheme}
  (g : ∀ U : CompactOpenSubgroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)), Z ⟶ (D U).Q)
  (hg : ∀ {U V : CompactOpenSubgroup
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))}
    (h : U.toSubgroup ≤ V.toSubgroup), g U ≫ D.transition h = g V)

include hg in
 theorem awayFullLevelBelowLegs_compatible :
    ∀ {U V : AwayBelowThreeCompactOpenLevel p hp} (h : U ≤ V),
      (g V.val ≫ (awayFullLevelBelowComparison p hp hp5 D V).hom) ≫
        awayBelowThreeLevelTransition p hp hp5 h =
      g U.val ≫ (awayFullLevelBelowComparison p hp hp5 D U).hom := by
  intro U V h
  rw [Category.assoc, ← awayFullLevelBelowComparison_transition, ← Category.assoc, hg]

 def awayFullLevelOriginalLift :
    Z ⟶ originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing) :=
  awayBelowThreeOriginalLimitLift p hp hp5
    (fun U => g U.val ≫ (awayFullLevelBelowComparison p hp hp5 D U).hom)
    (awayFullLevelBelowLegs_compatible p hp hp5 D g hg)

 theorem awayFullLevelOriginalLift_below
    (U : AwayBelowThreeCompactOpenLevel p hp) :
    awayFullLevelOriginalLift p hp hp5 D g hg ≫ (D U.val).proj = g U.val := by
  apply (cancel_mono (awayFullLevelBelowComparison p hp hp5 D U).hom).mp
  rw [Category.assoc, awayFullLevelBelowComparison_projection]
  exact awayBelowThreeOriginalLimitLift_projection p hp hp5
    (fun U => g U.val ≫ (awayFullLevelBelowComparison p hp hp5 D U).hom)
    (awayFullLevelBelowLegs_compatible p hp hp5 D g hg) U

 theorem awayFullLevelOriginalLift_projection
    (U : CompactOpenSubgroup
      (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))) :
    awayFullLevelOriginalLift p hp hp5 D g hg ≫ (D U).proj = g U := by
  let i := awayCompactOpenOriginalQuotientIndex p hp hp5 U
  let V := awayOriginalPrincipalCompactLevel p hp i
  have hVU : V.val.toSubgroup ≤ U.toSubgroup :=
    awayCompactOpenOriginalQuotientIndex_le p hp hp5 U
  calc
    awayFullLevelOriginalLift p hp hp5 D g hg ≫ (D U).proj =
        awayFullLevelOriginalLift p hp hp5 D g hg ≫
          ((D V.val).proj ≫ D.transition hVU) := by rw [D.proj_transition]
    _ = g V.val ≫ D.transition hVU := by
      rw [← Category.assoc, awayFullLevelOriginalLift_below]
    _ = g U := hg hVU

 theorem awayFullLevelOriginalLift_unique
    (v : Z ⟶ originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing))
    (hv : ∀ U, v ≫ (D U).proj = g U) :
    v = awayFullLevelOriginalLift p hp hp5 D g hg := by
  apply awayBelowThreeOriginalLimitLift_unique p hp hp5
    (fun U => g U.val ≫ (awayFullLevelBelowComparison p hp hp5 D U).hom)
    (awayFullLevelBelowLegs_compatible p hp hp5 D g hg) v
  intro U
  rw [← awayFullLevelBelowComparison_projection p hp hp5 D U, ← Category.assoc, hv]

include hg in
 theorem awayOriginalFullLevel_isLimitOfLevels :
    ∃! v : Z ⟶ originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing),
      ∀ U, v ≫ (D U).proj = g U :=
  ⟨awayFullLevelOriginalLift p hp hp5 D g hg,
    awayFullLevelOriginalLift_projection p hp hp5 D g hg,
    fun v hv => awayFullLevelOriginalLift_unique p hp hp5 D g hg v hv⟩

/-- Index wrapper only: its order is ordinary subgroup inclusion, so arrows
already have the quotient-transition direction. The schemes are not replaced. -/
def AwayFullQuotientIndex := CompactOpenSubgroup
  (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp))

instance awayFullQuotientIndexPreorder : Preorder (AwayFullQuotientIndex p hp) where
  le U V := U.toSubgroup ≤ V.toSubgroup
  le_refl _ := le_rfl
  le_trans _ _ _ h h' := h.trans h'

 def awayFullQuotientDiagram : AwayFullQuotientIndex p hp ⥤ Scheme where
  obj U := (D U).Q
  map f := D.transition (leOfHom f)
  map_id U := D.transition_refl U
  map_comp f g := (D.transition_comp (leOfHom f) (leOfHom g)).symm

 def awayFullOriginalLimitCone : Cone (awayFullQuotientDiagram p hp hp5 D) where
  pt := originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing)
  π := { app := fun U => (D U).proj
         naturality := by
           intro U V f
           exact (D.proj_transition (leOfHom f)).symm }

 def awayFullOriginalLimitCone_isLimit :
    IsLimit (awayFullOriginalLimitCone p hp hp5 D) where
  lift c := awayFullLevelOriginalLift p hp hp5 D (fun U => c.π.app U) (by
    intro U V h
    exact (c.w (homOfLE h)))
  fac c U := awayFullLevelOriginalLift_projection p hp hp5 D
    (fun U => c.π.app U) (by intro U V h; exact c.w (homOfLE h)) U
  uniq c m hm := by
    apply awayFullLevelOriginalLift_unique p hp hp5 D
      (fun U => c.π.app U) (by intro U V h; exact c.w (homOfLE h)) m
    intro U
    exact hm U

end VasiuICM
#print axioms VasiuICM.awayFullLevelBelowComparison_transition
#print axioms VasiuICM.awayOriginalFullLevel_isLimitOfLevels

#print axioms VasiuICM.awayFullOriginalLimitCone_isLimit
