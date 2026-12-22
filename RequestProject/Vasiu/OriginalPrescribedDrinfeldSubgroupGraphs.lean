import RequestProject.Vasiu.OriginalPrescribedDrinfeldSubgroupQuotientProjection
import RequestProject.Vasiu.EtaleFibreGraphOpenImmersion

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual subgroup action graphs over the literal invariant quotient. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
  (H : Subgroup (drinfeldReductionKernel hij))

def originalKernelSubgroupQuotientBase :
    letI := (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.toAlgebra
    Spec (CommRingCat.of (originalKernelSubgroupInvariantAlgebra R hij hthree D E H)) ⟶
      Spec (CommRingCat.of (CoordinateRing R)) := by
  letI := (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.toAlgebra
  exact Spec.map (CommRingCat.ofHom (algebraMap D.carrier
    (originalKernelSubgroupInvariantAlgebra R hij hthree D E H))) ≫ D.baseMap

@[reassoc] theorem originalKernelSubgroupQuotientProj_base :
    originalKernelSubgroupQuotientProj R hij hthree D E H ≫
      originalKernelSubgroupQuotientBase R hij hthree D E H = E.baseMap := by
  unfold originalKernelSubgroupQuotientBase
  rw [← Category.assoc, originalKernelSubgroupQuotientProj_over,
    originalPrescribedDrinfeldTransitionMap_over]

theorem originalKernelSubgroupQuotientProj_invariant (C : H) :
    originalReductionKernelMap R hij hthree E C.val ≫
      originalKernelSubgroupQuotientProj R hij hthree D E H =
        originalKernelSubgroupQuotientProj R hij hthree D E H := by
  letI := (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom.toAlgebra
  letI := originalReductionKernelRingAction R hij hthree E
  letI := originalReductionKernelTransitionSMulCommClass R hij hthree D E
  letI : SMul H E.carrier := ⟨fun h a => (h : drinfeldReductionKernel hij) • a⟩
  letI : SMulCommClass H D.carrier E.carrier :=
    ⟨fun h r a => smul_comm (h : drinfeldReductionKernel hij) r a⟩
  rw [← originalReductionKernelRingMap_spec R hij hthree E C.val]
  unfold originalKernelSubgroupQuotientProj
  rw [← Spec.map_comp]
  congr 1
  ext b
  exact b.property C

def originalKernelSubgroupGraph (C : H) :
    Spec (CommRingCat.of E.carrier) ⟶
      pullback (originalKernelSubgroupQuotientProj R hij hthree D E H)
        (originalKernelSubgroupQuotientProj R hij hthree D E H) :=
  pullback.lift (𝟙 _) (originalReductionKernelMap R hij hthree E C.val)
    (by simpa only [Category.id_comp] using!
      (originalKernelSubgroupQuotientProj_invariant R hij hthree D E H C).symm)

@[reassoc] theorem originalKernelSubgroupGraph_fst (C : H) :
    originalKernelSubgroupGraph R hij hthree D E H C ≫ pullback.fst _ _ = 𝟙 _ :=
  pullback.lift_fst _ _ _

@[reassoc] theorem originalKernelSubgroupGraph_snd (C : H) :
    originalKernelSubgroupGraph R hij hthree D E H C ≫ pullback.snd _ _ =
      originalReductionKernelMap R hij hthree E C.val := pullback.lift_snd _ _ _

theorem originalKernelSubgroupGraph_isOpenImmersion (C : H) :
    IsOpenImmersion (originalKernelSubgroupGraph R hij hthree D E H C) := by
  letI : Etale (originalKernelSubgroupQuotientProj R hij hthree D E H) :=
    (originalKernelSubgroupQuotientProj_finiteEtale_surjective R hij hthree D E H).2.1
  exact etaleFibreGraph_isOpenImmersion _ _
    (originalKernelSubgroupQuotientProj_invariant R hij hthree D E H C)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalKernelSubgroupQuotientProj_invariant
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalKernelSubgroupGraph_isOpenImmersion
