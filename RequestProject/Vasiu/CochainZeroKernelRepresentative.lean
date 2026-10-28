import RequestProject.Vasiu.FirstZeroHomologyInclusion
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! The literal native sc' zero-degree kernel model has the canonical
first-zero homology inclusion. This isolates homology-choice isomorphisms. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable {R : Type u} [CommRing R]

theorem cochainZeroKernelRepresentative
    (K : CochainComplex (ModuleCat.{u} R) ℕ)
    (hf : (K.sc' 0 0 1).f = 0) (hf0 : (K.sc 0).f = 0) :
    (K.homologyIsoSc' 0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0) ≪≫
      ((K.sc' 0 0 1).asIsoHomologyπ hf).symm ≪≫
      (K.sc' 0 0 1).moduleCatCyclesIso).hom ≫
        (K.sc' 0 0 1).moduleCatLeftHomologyData.i =
      firstZeroHomologyInclusion (K.sc 0) hf0 := by
  apply (cancel_epi (K.homologyπ 0)).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [HomologicalComplex.π_homologyIsoSc'_hom_assoc,
    ShortComplex.homologyπ_comp_asIsoHomologyπ_inv_assoc,
    ShortComplex.moduleCatCyclesIso_hom_i,
    HomologicalComplex.cyclesIsoSc'_hom_iCycles]
  exact (firstZeroHomologyInclusion_π (K.sc 0) hf0).symm

end VasiuICM
#print axioms VasiuICM.cochainZeroKernelRepresentative
