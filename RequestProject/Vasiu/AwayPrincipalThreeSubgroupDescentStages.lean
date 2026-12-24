import RequestProject.Vasiu.AwayPrincipalThreeSubgroupOriginalQuotient
import RequestProject.Vasiu.AwayPrincipalLevelOriginalLimitQuotientDescent

/-! Actual transitive descent: the original limit modulo U≤K3 is the literal
finite invariant quotient at any original level K(i)≤U. The K(i) quotient is
proved by the imported producer, never supplied as a hypothesis. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
  (U : Subgroup (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))
  (hU : U ≤ generalLinearTwoAwayFromPPrincipalLevel p hp 3)
  (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))


variable {Z : Scheme}

theorem awaySubgroupOriginal_restrict_invariance
    (hKi : generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val ≤ U)
    (f : originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing) ⟶ Z)
    (hf : ∀ u : U,
      (awayPrincipalThreeOriginalLimitAction p hp hp5 (Subgroup.inclusion hU u)).asIso.hom.left ≫ f = f) :
    ∀ g : generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val,
      (awayPrincipalThreeOriginalLimitAction p hp hp5
        (awayPrincipalLevelToThree p hp i.val.val i.property g)).asIso.hom.left ≫ f = f := by
  intro g
  have he : awayPrincipalLevelToThree p hp i.val.val i.property g =
      Subgroup.inclusion hU ⟨g.val,hKi g.property⟩ := by
    apply Subtype.ext
    rfl
  rw [he]
  exact hf ⟨g.val,hKi g.property⟩

theorem awaySubgroupOriginal_stage_invariance
    (f : originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing) ⟶ Z)
    (hf : ∀ u : U,
      (awayPrincipalThreeOriginalLimitAction p hp hp5 (Subgroup.inclusion hU u)).asIso.hom.left ≫ f = f)
    (g : Spec (CommRingCat.of
      (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) ⟶ Z)
    (hg : originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i ≫ g = f) :
    ∀ C : awaySubgroupOriginalResidualImage p hp hp5 U hU i,
      originalReductionKernelMap ((basePrime p hp).localRing)
        (i := (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val)
        (j := i.val) i.property (dvd_refl 3)
        (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property) C.val ≫ g = g := by
  let π := originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i
  have hπ := originalPrescribedDrinfeldLimitProjection_flat_surjective ((basePrime p hp).localRing) i
  letI : Flat π := hπ.1
  letI : Surjective π := hπ.2
  letI : Epi π := Flat.epi_of_flat_of_surjective π
  intro C
  obtain ⟨u,hu⟩ := C.property
  change awayPrincipalThreeOriginalIndexResidue p hp hp5 i (Subgroup.inclusion hU u) = C.val at hu
  have ha := awayPrincipalThreeOriginalLimitAction_projection p hp hp5
    ((Subgroup.inclusion hU u)⁻¹) i
  rw [inv_inv,hu] at ha
  apply (cancel_epi π).mp
  dsimp only [π]
  rw [← Category.assoc, ← ha, Category.assoc, hg]
  simpa only [map_inv] using! hf (u⁻¹)

theorem awaySubgroupOriginal_stage_quotient_descent
    (g : Spec (CommRingCat.of
      (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) ⟶ Z)
    (hg : ∀ C : awaySubgroupOriginalResidualImage p hp hp5 U hU i,
      originalReductionKernelMap ((basePrime p hp).localRing)
        (i := (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val)
        (j := i.val) i.property (dvd_refl 3)
        (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property) C.val ≫ g = g) :
    ∃! k : awaySubgroupOriginalQuotientScheme p hp hp5 U hU i ⟶ Z,
      awaySubgroupOriginalStageQuotientMap p hp hp5 U hU i ≫ k = g := by
  exact originalPrescribedDrinfeld_subgroup_quotient_descent
    ((basePrime p hp).localRing)
    (i := (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val)
    (j := i.val) i.property (dvd_refl 3)
    (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing)
      (originalUnitDrinfeldLevelThree ((basePrime p hp).localRing)).val (dvd_refl 3))
    (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property)
    (awaySubgroupOriginalResidualImage p hp hp5 U hU i) g hg

end VasiuICM
#print axioms VasiuICM.awaySubgroupOriginal_restrict_invariance
#print axioms VasiuICM.awaySubgroupOriginal_stage_invariance
#print axioms VasiuICM.awaySubgroupOriginal_stage_quotient_descent
