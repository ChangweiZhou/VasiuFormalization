import RequestProject.Vasiu.OriginalPrescribedDrinfeldSubgroupGraphs
import RequestProject.Vasiu.OriginalPrescribedDrinfeldGeometricSubgroupOrbit
import RequestProject.Vasiu.EtaleSectionsGeometricUniqueCover

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual kernel-graph coproduct IS the original transition fibre product.
The two projections are literal identity/action maps. The comparison is an
isomorphism of schemes, not merely a bijection of geometric points. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
  (H : Subgroup (drinfeldReductionKernel hij))

theorem originalKernelSubgroupGraphs_isIso :
    IsIso (Sigma.desc (originalKernelSubgroupGraph R hij hthree D E H)) := by
  let f := originalKernelSubgroupQuotientProj R hij hthree D E H
  letI : Etale f := (originalKernelSubgroupQuotientProj_finiteEtale_surjective R hij hthree D E H).2.1
  apply etaleSections_geometricUnique_isIso (pullback.fst f f) E.baseMap
    (originalKernelSubgroupGraph R hij hthree D E H)
    (originalKernelSubgroupGraph_fst R hij hthree D E H)
  intro K _ _ _ u hu v hv
  let w := v ≫ pullback.snd f f
  have he : u ≫ f = w ≫ f := by
    rw [← hv,Category.assoc,pullback.condition,← Category.assoc]
  have hw : w ≫ E.baseMap =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)) := by
    rw [← originalKernelSubgroupQuotientProj_base R hij hthree D E H,
      ← Category.assoc,← he,Category.assoc,originalKernelSubgroupQuotientProj_base]
    exact hu
  obtain ⟨C,hC,hunique⟩ := originalPrescribedDrinfeld_geometric_unique_subgroup_orbit
    R K hij hthree D E H u w hu hw he
  refine ⟨C,?_,?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc,originalKernelSubgroupGraph_fst,Category.comp_id]
      exact hv.symm
    · rw [Category.assoc,originalKernelSubgroupGraph_snd]
      exact hC
  · intro C' hC'
    apply hunique C'
    have hh := congrArg (fun z => z ≫ pullback.snd f f) hC'
    dsimp only [f,w] at hh ⊢
    simpa only [Category.assoc,originalKernelSubgroupGraph_snd] using! hh

def originalKernelSubgroupGraphsIso :
    (∐ fun _ : H => Spec (CommRingCat.of E.carrier)) ≅
      pullback (originalKernelSubgroupQuotientProj R hij hthree D E H)
        (originalKernelSubgroupQuotientProj R hij hthree D E H) := by
  letI := originalKernelSubgroupGraphs_isIso R hij hthree D E H
  exact asIso (Sigma.desc (originalKernelSubgroupGraph R hij hthree D E H))

@[reassoc] theorem originalKernelSubgroupGraphsIso_component (C : H) :
    Sigma.ι (fun _ : H => Spec (CommRingCat.of E.carrier)) C ≫
      (originalKernelSubgroupGraphsIso R hij hthree D E H).hom =
        originalKernelSubgroupGraph R hij hthree D E H C := by
  simp only [originalKernelSubgroupGraphsIso,asIso_hom,Sigma.ι_desc]

@[reassoc] theorem originalKernelSubgroupGraphsIso_fst :
    (originalKernelSubgroupGraphsIso R hij hthree D E H).hom ≫ pullback.fst _ _ =
      Sigma.desc (fun _ : H => 𝟙 (Spec (CommRingCat.of E.carrier))) := by
  apply Sigma.hom_ext
  intro C
  rw [← Category.assoc,originalKernelSubgroupGraphsIso_component,
    originalKernelSubgroupGraph_fst,Sigma.ι_desc]

@[reassoc] theorem originalKernelSubgroupGraphsIso_snd :
    (originalKernelSubgroupGraphsIso R hij hthree D E H).hom ≫ pullback.snd _ _ =
      Sigma.desc (fun C : H => originalReductionKernelMap R hij hthree E C.val) := by
  apply Sigma.hom_ext
  intro C
  rw [← Category.assoc,originalKernelSubgroupGraphsIso_component,
    originalKernelSubgroupGraph_snd,Sigma.ι_desc]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalKernelSubgroupGraphs_isIso
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalKernelSubgroupGraphsIso_fst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalKernelSubgroupGraphsIso_snd
