import RequestProject.Vasiu.OriginalPrescribedDrinfeldSubgroupGraphs
import RequestProject.Vasiu.OriginalPrescribedDrinfeldFiniteEtale
import RequestProject.Vasiu.OriginalPrescribedDrinfeldSurjective

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The literal subgroup quotient is finite étale and surjective over the
original coefficient scheme. This is not smoothness of the arithmetic
coefficient scheme itself, nor an identification with a Shimura model. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
  (H : Subgroup (drinfeldReductionKernel hij))

theorem originalKernelSubgroupQuotientBase_finiteEtale_surjective :
    IsFinite (originalKernelSubgroupQuotientBase R hij hthree D E H) ∧
      Etale (originalKernelSubgroupQuotientBase R hij hthree D E H) ∧
      Surjective (originalKernelSubgroupQuotientBase R hij hthree D E H) := by
  letI := (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.toAlgebra
  let B := originalKernelSubgroupInvariantAlgebra R hij hthree D E H
  have hB := originalKernelSubgroupInvariantAlgebra_finite_etale R hij hthree D E H
  letI : Module.Finite D.carrier B := hB.1
  letI : Algebra.Etale D.carrier B := hB.2
  let t := Spec.map (CommRingCat.ofHom (algebraMap D.carrier B))
  letI : IsFinite t := (IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
  letI : Etale t := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  letI : IsFinite D.baseMap := (D.baseMap_finiteEtale hthree).1
  letI : Etale D.baseMap := (D.baseMap_finiteEtale hthree).2
  have hfinite : IsFinite (originalKernelSubgroupQuotientBase R hij hthree D E H) := by
    change IsFinite (t ≫ D.baseMap)
    infer_instance
  have hetale : Etale (originalKernelSubgroupQuotientBase R hij hthree D E H) := by
    change Etale (t ≫ D.baseMap)
    infer_instance
  refine ⟨hfinite,hetale,?_⟩
  let q := originalKernelSubgroupQuotientProj R hij hthree D E H
  let b := originalKernelSubgroupQuotientBase R hij hthree D E H
  letI : Surjective (q ≫ b) := by
    dsimp only [q,b]
    rw [originalKernelSubgroupQuotientProj_base]
    exact originalPrescribedDrinfeld_baseMap_surjective R (hthree.trans hij) E
  exact Surjective.of_comp q b

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalKernelSubgroupQuotientBase_finiteEtale_surjective
