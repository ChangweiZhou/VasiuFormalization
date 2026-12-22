import RequestProject.Vasiu.OriginalPrescribedDrinfeldKernelGraphs
import RequestProject.Vasiu.OriginalPrescribedDrinfeldGeometricKernelOrbit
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

theorem originalReductionKernelGraphs_isIso :
    IsIso (Sigma.desc (originalReductionKernelGraph R hij hthree D E)) := by
  let f := originalPrescribedDrinfeldTransitionMap R hij hthree D E
  letI : Etale f := (originalPrescribedDrinfeldTransitionMap_finiteEtale R hij hthree D E).2
  apply etaleSections_geometricUnique_isIso (pullback.fst f f) E.baseMap
    (originalReductionKernelGraph R hij hthree D E)
    (originalReductionKernelGraph_fst R hij hthree D E)
  intro K _ _ _ u hu v hv
  let w := v ≫ pullback.snd f f
  have he : u ≫ f = w ≫ f := by
    rw [← hv,Category.assoc,pullback.condition,← Category.assoc]
  have hw : w ≫ E.baseMap =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)) := by
    rw [← originalPrescribedDrinfeldTransitionMap_over R hij hthree D E,
      ← Category.assoc,← he,Category.assoc,originalPrescribedDrinfeldTransitionMap_over]
    exact hu
  obtain ⟨C,hC,hunique⟩ := originalPrescribedDrinfeld_geometric_unique_kernel_orbit
    R K hij hthree D E u w hu hw he
  refine ⟨C,?_,?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc,originalReductionKernelGraph_fst,Category.comp_id]
      exact hv.symm
    · rw [Category.assoc,originalReductionKernelGraph_snd]
      exact hC
  · intro C' hC'
    apply hunique C'
    have hh := congrArg (fun z => z ≫ pullback.snd f f) hC'
    dsimp only [f,w] at hh ⊢
    simpa only [Category.assoc,originalReductionKernelGraph_snd] using! hh

def originalReductionKernelGraphsIso :
    (∐ fun _ : drinfeldReductionKernel hij => Spec (CommRingCat.of E.carrier)) ≅
      pullback (originalPrescribedDrinfeldTransitionMap R hij hthree D E)
        (originalPrescribedDrinfeldTransitionMap R hij hthree D E) := by
  letI := originalReductionKernelGraphs_isIso R hij hthree D E
  exact asIso (Sigma.desc (originalReductionKernelGraph R hij hthree D E))

@[reassoc] theorem originalReductionKernelGraphsIso_component (C : drinfeldReductionKernel hij) :
    Sigma.ι (fun _ : drinfeldReductionKernel hij => Spec (CommRingCat.of E.carrier)) C ≫
      (originalReductionKernelGraphsIso R hij hthree D E).hom =
        originalReductionKernelGraph R hij hthree D E C := by
  simp only [originalReductionKernelGraphsIso,asIso_hom,Sigma.ι_desc]

@[reassoc] theorem originalReductionKernelGraphsIso_fst :
    (originalReductionKernelGraphsIso R hij hthree D E).hom ≫ pullback.fst _ _ =
      Sigma.desc (fun _ : drinfeldReductionKernel hij => 𝟙 (Spec (CommRingCat.of E.carrier))) := by
  apply Sigma.hom_ext
  intro C
  rw [← Category.assoc,originalReductionKernelGraphsIso_component,
    originalReductionKernelGraph_fst,Sigma.ι_desc]

@[reassoc] theorem originalReductionKernelGraphsIso_snd :
    (originalReductionKernelGraphsIso R hij hthree D E).hom ≫ pullback.snd _ _ =
      Sigma.desc (originalReductionKernelMap R hij hthree E) := by
  apply Sigma.hom_ext
  intro C
  rw [← Category.assoc,originalReductionKernelGraphsIso_component,
    originalReductionKernelGraph_snd,Sigma.ι_desc]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalReductionKernelGraphs_isIso
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalReductionKernelGraphsIso_fst
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalReductionKernelGraphsIso_snd
