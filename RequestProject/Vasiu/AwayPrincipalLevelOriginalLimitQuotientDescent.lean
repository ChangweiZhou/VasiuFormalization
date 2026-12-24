import RequestProject.Vasiu.AwayPrincipalLevelOriginalLimitGraphCover
import RequestProject.Vasiu.OriginalPrescribedLimitProjectionFaithfullyFlat
import RequestProject.Verified.FpqcMorphismDescentGeneral

/-! The literal original level D_i is the categorical quotient of the literal
original affine limit by ORIGINAL away-from-p K(i). The action, flat graph
cover, and fpqc projection are produced, not supplied. The target is an
arbitrary scheme; no separatedness or reducedness shortcut is used. This is
not an assertion about the full adelic action or healthy-regular extension. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))

theorem awayPrincipalLevelOriginalLimit_quotient_descent {Z : Scheme}
    (f : originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing) ⟶ Z)
    (hf : ∀ g : generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val,
      (awayPrincipalThreeOriginalLimitAction p hp hp5
        (awayPrincipalLevelToThree p hp i.val.val i.property g)).asIso.hom.left ≫ f = f) :
    ∃! h : Spec (CommRingCat.of
        (originalPrescribedDrinfeldAlgebra ((basePrime p hp).localRing) i.val i.property).carrier) ⟶ Z,
      originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i ≫ h = f := by
  let q := originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i
  have hq := originalPrescribedDrinfeldLimitProjection_flat_surjective
    ((basePrime p hp).localRing) i
  letI : IsAffineHom q := by
    change IsAffineHom (Spec.map (colimit.ι
      (originalPrescribedDrinfeldRingDiagram ((basePrime p hp).localRing)) i))
    infer_instance
  letI : Flat q := hq.1
  letI : Surjective q := hq.2
  letI : Epi (awayPrincipalLevelOriginalLimitGraphCover p hp hp5 i) :=
    awayPrincipalLevelOriginalLimitGraphCover_epi p hp hp5 i
  apply FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target q f
  apply (cancel_epi (awayPrincipalLevelOriginalLimitGraphCover p hp hp5 i)).mp
  apply Sigma.hom_ext
  intro g
  dsimp only [q,awayPrincipalLevelOriginalLimitGraphCover]
  simp only [← Category.assoc,Sigma.ι_desc,
    awayPrincipalLevelOriginalLimitGraph_fst,awayPrincipalLevelOriginalLimitGraph_snd,
    Category.id_comp,hf]

end VasiuICM
#print axioms VasiuICM.awayPrincipalLevelOriginalLimit_quotient_descent
