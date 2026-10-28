import RequestProject.Vasiu.ModuleCatConcreteHomologyFinite
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! At degree zero of an actual natural-number cochain complex there are
no incoming boundaries. Native comparisons identify H0 with the literal kernel. -/
noncomputable section
universe u v
open CategoryTheory
namespace VasiuICM
variable {R : Type u} [CommRing R]

def cochainZeroHomologyKernelIso (K : CochainComplex (ModuleCat.{v} R) ℕ) :
    K.homology 0 ≅ ModuleCat.of R (LinearMap.ker (K.d 0 1).hom) :=
  K.isoHomologyπ₀.symm ≪≫
    K.cyclesIsoSc' 0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0) ≪≫
    (K.sc' 0 0 1).moduleCatCyclesIso

theorem cochainZeroKernel_finite (K : CochainComplex (ModuleCat.{v} R) ℕ)
    [Module.Finite R (K.homology 0)] :
    Module.Finite R (LinearMap.ker (K.d 0 1).hom) :=
  Module.Finite.of_surjective (cochainZeroHomologyKernelIso K).hom.hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

end VasiuICM
#print axioms VasiuICM.cochainZeroHomologyKernelIso
#print axioms VasiuICM.cochainZeroKernel_finite
