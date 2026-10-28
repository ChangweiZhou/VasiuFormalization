import RequestProject.Vasiu.CochainZeroKernelFinite
import RequestProject.Vasiu.FirstZeroHomologyInclusion

noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable {R : Type u} [CommRing R]

theorem cochainZeroHomologyKernelIso_inclusion
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (hf : (C.sc 0).f = 0) :
    (cochainZeroHomologyKernelIso C).hom ≫
      ModuleCat.ofHom (LinearMap.ker (C.d 0 1).hom).subtype =
    firstZeroHomologyInclusion (C.sc 0) hf := by
  apply (cancel_epi (C.homologyπ 0)).mp
  dsimp only [cochainZeroHomologyKernelIso, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc]
  change C.homologyπ 0 ≫ C.isoHomologyπ₀.inv ≫
    (C.cyclesIsoSc' 0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)).hom ≫
    (C.sc' 0 0 1).moduleCatCyclesIso.hom ≫ (C.sc' 0 0 1).moduleCatLeftHomologyData.i = _
  rw [HomologicalComplex.isoHomologyπ_hom_inv_id_assoc,
    ShortComplex.moduleCatCyclesIso_hom_i, HomologicalComplex.cyclesIsoSc'_hom_iCycles]
  exact (firstZeroHomologyInclusion_π (C.sc 0) hf).symm

end VasiuICM
#print axioms VasiuICM.cochainZeroHomologyKernelIso_inclusion
