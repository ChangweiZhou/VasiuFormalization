import RequestProject.Vasiu.OriginalLimitGeometricStageOrbits

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The finite unique orbit matrices of actual geometric limit points form an
ACTUAL coherent residual element. The same limit universal property gives its
orbit equation; equality at a level forces the corresponding residue to one. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K]

theorem originalLimit_geometric_exists_coherent_orbit
    (u v : Spec (CommRingCat.of K) ⟶ originalPrescribedDrinfeldLimitScheme R)
    (hu : u ≫ originalPrescribedDrinfeldLimitBase R =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)))
    (hv : v ≫ originalPrescribedDrinfeldLimitBase R =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)))
    (h3 : u ≫ originalPrescribedDrinfeldLimitProjection R (originalUnitDrinfeldLevelThree R) =
      v ≫ originalPrescribedDrinfeldLimitProjection R (originalUnitDrinfeldLevelThree R)) :
    ∃ c : OriginalCompatibleThreeKernelGroup R,
      u ≫ originalCompatibleKernelLimitMap R c = v ∧
      ∀ i : ThreeDivisibleUnitDrinfeldLevel R,
        u ≫ originalPrescribedDrinfeldLimitProjection R i =
          v ≫ originalPrescribedDrinfeldLimitProjection R i →
        originalCompatibleThreeKernelEval R i c = 1 := by
  have H := originalLimit_geometric_stage_unique_orbit R K u v hu hv h3
  choose C hC using fun j => (H j).exists
  have hc : ∀ {i j : ThreeDivisibleUnitDrinfeldLevel R} (h : i ≤ j),
      originalThreeKernelReduce R h (C j) = C i := by
    intro i j h
    apply (H i).unique ?_ (hC i)
    have he := originalReductionKernelMap_transition_equivariant R h i.property
      (originalPrescribedDrinfeldAlgebra R i.val i.property)
      (originalPrescribedDrinfeldAlgebra R j.val j.property)
      (originalThreeKernelReduce R h (C j)) (C j) rfl
    have hij := originalPrescribedDrinfeldLimitProjection_compat R h
    let t := originalPrescribedDrinfeldTransitionMap R h i.property
      (originalPrescribedDrinfeldAlgebra R i.val i.property)
      (originalPrescribedDrinfeldAlgebra R j.val j.property)
    let a := originalReductionKernelMap R (i := (originalUnitDrinfeldLevelThree R).val)
      i.property (dvd_refl 3) (originalPrescribedDrinfeldAlgebra R i.val i.property)
      (originalThreeKernelReduce R h (C j))
    calc
      (u ≫ originalPrescribedDrinfeldLimitProjection R i) ≫ a =
          ((u ≫ originalPrescribedDrinfeldLimitProjection R j) ≫ t) ≫ a := by
        simpa only [t,Category.assoc] using!
          congrArg (fun f => (u ≫ f) ≫ a) hij.symm
      _ = ((u ≫ originalPrescribedDrinfeldLimitProjection R j) ≫
          originalReductionKernelMap R (i := (originalUnitDrinfeldLevelThree R).val)
            j.property (dvd_refl 3) (originalPrescribedDrinfeldAlgebra R j.val j.property) (C j)) ≫ t := by
        simpa only [Category.assoc] using! congrArg
          (fun f => (u ≫ originalPrescribedDrinfeldLimitProjection R j) ≫ f) he.symm
      _ = (v ≫ originalPrescribedDrinfeldLimitProjection R j) ≫ t := by rw [hC j]
      _ = v ≫ originalPrescribedDrinfeldLimitProjection R i := by
        simp only [t,Category.assoc]
        rw [hij]
  let c : OriginalCompatibleThreeKernelGroup R := ⟨C,hc⟩
  refine ⟨c,?_,?_⟩
  · apply (originalPrescribedDrinfeldLimitCone_isLimit R).hom_ext
    intro i
    change (u ≫ originalCompatibleKernelLimitMap R c) ≫
      originalPrescribedDrinfeldLimitProjection R i.unop = v ≫ originalPrescribedDrinfeldLimitProjection R i.unop
    rw [Category.assoc,originalCompatibleKernelLimitMap_projection,← Category.assoc]
    exact hC i.unop
  · intro i hi
    apply (H i).unique (hC i)
    rw [originalReductionKernelMap_one,Category.comp_id]
    exact hi

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalLimit_geometric_exists_coherent_orbit
