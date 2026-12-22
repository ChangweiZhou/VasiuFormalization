import RequestProject.Vasiu.AwayPrincipalLevelOriginalLimitGraphs
import RequestProject.Vasiu.AwayPrincipalLevelOriginalLimitGeometricOrbit
import RequestProject.Vasiu.SurjectiveOfAlgebraicClosedAffineSpecializations

/-! The ACTUAL K(i) graphs jointly cover the original projection self-product.
Their coproduct is flat and surjective, hence an actual scheme epimorphism.
This retains nonreduced structure; geometric coverage alone is not used as
morphism extensionality. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularIntegralLevelThree
open StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing))

def awayPrincipalLevelOriginalLimitGraphCover :
    (∐ fun _ : generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val =>
      originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing)) ⟶
      pullback (originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i)
        (originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i) :=
  Sigma.desc (awayPrincipalLevelOriginalLimitGraph p hp hp5 i)

theorem awayPrincipalLevelOriginalLimitGraphCover_flat :
    Flat (awayPrincipalLevelOriginalLimitGraphCover p hp hp5 i) := by
  letI (g : generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val) :
      Flat (awayPrincipalLevelOriginalLimitGraph p hp hp5 i g) :=
    awayPrincipalLevelOriginalLimitGraph_flat p hp hp5 i g
  unfold awayPrincipalLevelOriginalLimitGraphCover
  infer_instance

theorem awayPrincipalLevelOriginalLimitGraphCover_surjective :
    Surjective (awayPrincipalLevelOriginalLimitGraphCover p hp hp5 i) := by
  let q := originalPrescribedDrinfeldLimitProjection ((basePrime p hp).localRing) i
  let b := originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing)
  apply surjective_of_algClosed_relativeSpecializations
    (awayPrincipalLevelOriginalLimitGraphCover p hp hp5 i) (pullback.fst q q ≫ b)
  intro K hK hclosed hscalar w hw
  let u := w ≫ pullback.fst q q
  let v := w ≫ pullback.snd q q
  have hu : u ≫ b = Spec.map (CommRingCat.ofHom
      (algebraMap (CoordinateRing ((basePrime p hp).localRing)) K)) := by
    simpa only [u,Category.assoc] using! hw
  have hi : u ≫ q = v ≫ q := by
    simp only [u,v,Category.assoc,pullback.condition]
  have hv : v ≫ b = Spec.map (CommRingCat.ofHom
      (algebraMap (CoordinateRing ((basePrime p hp).localRing)) K)) := by
    rw [← hu]
    change v ≫ originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing) =
      u ≫ originalPrescribedDrinfeldLimitBase ((basePrime p hp).localRing)
    rw [← originalPrescribedDrinfeldLimitProjection_over ((basePrime p hp).localRing) i,
      ← Category.assoc,← Category.assoc]
    exact congrArg (fun f => f ≫ _) hi.symm
  obtain ⟨g,hg⟩ := awayPrincipalLevelOriginalLimit_geometric_orbit p hp hp5 K i u v hu hv hi
  refine ⟨u ≫ Sigma.ι (fun _ : generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val =>
    originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing)) g,?_⟩
  change (u ≫ Sigma.ι (fun _ : generalLinearTwoAwayFromPPrincipalLevel p hp i.val.val =>
    originalPrescribedDrinfeldLimitScheme ((basePrime p hp).localRing)) g) ≫ Sigma.desc _ = w
  rw [Category.assoc,Sigma.ι_desc]
  apply pullback.hom_ext
  · rw [Category.assoc,awayPrincipalLevelOriginalLimitGraph_fst,Category.comp_id]
  · rw [Category.assoc,awayPrincipalLevelOriginalLimitGraph_snd]
    exact hg

theorem awayPrincipalLevelOriginalLimitGraphCover_epi :
    Epi (awayPrincipalLevelOriginalLimitGraphCover p hp hp5 i) := by
  letI := awayPrincipalLevelOriginalLimitGraphCover_flat p hp hp5 i
  letI := awayPrincipalLevelOriginalLimitGraphCover_surjective p hp hp5 i
  exact Flat.epi_of_flat_of_surjective _

end VasiuICM
#print axioms VasiuICM.awayPrincipalLevelOriginalLimitGraphCover_flat
#print axioms VasiuICM.awayPrincipalLevelOriginalLimitGraphCover_surjective
#print axioms VasiuICM.awayPrincipalLevelOriginalLimitGraphCover_epi
