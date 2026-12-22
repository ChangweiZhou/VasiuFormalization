import RequestProject.Vasiu.OriginalPrescribedDrinfeldSubgroupQuotientDescent
import RequestProject.Vasiu.OriginalPrescribedDrinfeldKernelTransitionEquivariance
import RequestProject.Vasiu.OriginalThreeKernelReduction

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual finite subgroup-quotient transition maps, with literal squares.
Only reduction-containment is used; no preimage equality or comparison
isomorphism is asserted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
  {i j : ThreeDivisibleUnitDrinfeldLevel R} (hij : i ≤ j)
  (D0 : OriginalPrescribedDrinfeldAlgebra R (originalUnitDrinfeldLevelThree R).val)
  (Di : OriginalPrescribedDrinfeldAlgebra R i.val)
  (Dj : OriginalPrescribedDrinfeldAlgebra R j.val)
  (Hi : Subgroup (OriginalThreeKernel R i)) (Hj : Subgroup (OriginalThreeKernel R j))
  (hH : ∀ C : Hj, originalThreeKernelReduce R hij C.val ∈ Hi)

include hH in
theorem originalSubgroupQuotientTransition_existsUnique :
    ∃! f : Spec (CommRingCat.of
        (originalKernelSubgroupInvariantAlgebra R j.property (dvd_refl 3) D0 Dj Hj)) ⟶
      Spec (CommRingCat.of
        (originalKernelSubgroupInvariantAlgebra R i.property (dvd_refl 3) D0 Di Hi)),
      originalKernelSubgroupQuotientProj R j.property (dvd_refl 3) D0 Dj Hj ≫ f =
        originalPrescribedDrinfeldTransitionMap R hij i.property Di Dj ≫
          originalKernelSubgroupQuotientProj R i.property (dvd_refl 3) D0 Di Hi := by
  apply originalPrescribedDrinfeld_subgroup_quotient_descent
    R j.property (dvd_refl 3) D0 Dj Hj
  intro C
  have he := originalReductionKernelMap_transition_equivariant R hij i.property Di Dj
    (originalThreeKernelReduce R hij C.val) C.val rfl
  rw [← Category.assoc, he, Category.assoc]
  exact congrArg (fun f => originalPrescribedDrinfeldTransitionMap R hij i.property Di Dj ≫ f)
    (originalKernelSubgroupQuotientProj_invariant R i.property (dvd_refl 3)
      D0 Di Hi ⟨originalThreeKernelReduce R hij C.val,hH C⟩)

def originalSubgroupQuotientTransition :
    Spec (CommRingCat.of
        (originalKernelSubgroupInvariantAlgebra R j.property (dvd_refl 3) D0 Dj Hj)) ⟶
      Spec (CommRingCat.of
        (originalKernelSubgroupInvariantAlgebra R i.property (dvd_refl 3) D0 Di Hi)) :=
  Classical.choose (originalSubgroupQuotientTransition_existsUnique R hij D0 Di Dj Hi Hj hH)

@[reassoc] theorem originalSubgroupQuotientTransition_square :
    originalKernelSubgroupQuotientProj R j.property (dvd_refl 3) D0 Dj Hj ≫
      originalSubgroupQuotientTransition R hij D0 Di Dj Hi Hj hH =
    originalPrescribedDrinfeldTransitionMap R hij i.property Di Dj ≫
      originalKernelSubgroupQuotientProj R i.property (dvd_refl 3) D0 Di Hi :=
  (Classical.choose_spec
    (originalSubgroupQuotientTransition_existsUnique R hij D0 Di Dj Hi Hj hH)).1

theorem originalSubgroupQuotientTransition_unique
    (f : Spec (CommRingCat.of
        (originalKernelSubgroupInvariantAlgebra R j.property (dvd_refl 3) D0 Dj Hj)) ⟶
      Spec (CommRingCat.of
        (originalKernelSubgroupInvariantAlgebra R i.property (dvd_refl 3) D0 Di Hi)))
    (hf : originalKernelSubgroupQuotientProj R j.property (dvd_refl 3) D0 Dj Hj ≫ f =
      originalPrescribedDrinfeldTransitionMap R hij i.property Di Dj ≫
        originalKernelSubgroupQuotientProj R i.property (dvd_refl 3) D0 Di Hi) :
    f = originalSubgroupQuotientTransition R hij D0 Di Dj Hi Hj hH :=
  (Classical.choose_spec
    (originalSubgroupQuotientTransition_existsUnique R hij D0 Di Dj Hi Hj hH)).2 f hf

@[reassoc] theorem originalSubgroupQuotientTransition_base :
    originalSubgroupQuotientTransition R hij D0 Di Dj Hi Hj hH ≫
      originalKernelSubgroupQuotientBase R i.property (dvd_refl 3) D0 Di Hi =
    originalKernelSubgroupQuotientBase R j.property (dvd_refl 3) D0 Dj Hj := by
  let q := originalKernelSubgroupQuotientProj R j.property (dvd_refl 3) D0 Dj Hj
  letI : Etale q := (originalKernelSubgroupQuotientProj_finiteEtale_surjective
    R j.property (dvd_refl 3) D0 Dj Hj).2.1
  letI : Surjective q := (originalKernelSubgroupQuotientProj_finiteEtale_surjective
    R j.property (dvd_refl 3) D0 Dj Hj).2.2
  letI : Epi q := Flat.epi_of_flat_of_surjective q
  apply (cancel_epi q).mp
  dsimp only [q]
  rw [← Category.assoc, originalSubgroupQuotientTransition_square, Category.assoc,
    originalKernelSubgroupQuotientProj_base, originalPrescribedDrinfeldTransitionMap_over,
    originalKernelSubgroupQuotientProj_base]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalSubgroupQuotientTransition_existsUnique
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalSubgroupQuotientTransition_square
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalSubgroupQuotientTransition_base
