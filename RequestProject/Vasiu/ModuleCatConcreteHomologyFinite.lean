import RequestProject.Vasiu.ModuleCatExactFiniteMiddle

/-! Native short-complex homology finiteness from the actual kernel or
actual cokernel, with no replacement homology comparison assumption. -/
noncomputable section
universe u v
open CategoryTheory
namespace VasiuICM
variable {R : Type u} [CommRing R]

theorem moduleCat_homology_finite_of_kernel
    (S : ShortComplex (ModuleCat.{v} R))
    [Module.Finite R (LinearMap.ker S.g.hom)] : Module.Finite R S.homology := by
  letI : Module.Finite R S.moduleCatLeftHomologyData.H := by
    change Module.Finite R (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles)
    infer_instance
  exact Module.Finite.of_surjective S.moduleCatHomologyIso.inv.hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

theorem moduleCat_homology_finite_of_cokernel
    (S : ShortComplex (ModuleCat.{v} R)) (hg : S.g = 0)
    [Module.Finite R (S.X₂ ⧸ LinearMap.range S.f.hom)] :
    Module.Finite R S.homology := by
  let e := S.asIsoHomologyι hg ≪≫ S.moduleCatOpcyclesIso
  exact Module.Finite.of_surjective e.inv.hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

theorem moduleCat_homology_finite_of_exact
    (S : ShortComplex (ModuleCat.{v} R)) (hS : S.Exact) :
    Module.Finite R S.homology := by
  letI : Subsingleton S.homology := ModuleCat.subsingleton_of_isZero
    ((ShortComplex.exact_iff_isZero_homology S).mp hS)
  infer_instance

end VasiuICM
#print axioms VasiuICM.moduleCat_homology_finite_of_kernel
#print axioms VasiuICM.moduleCat_homology_finite_of_cokernel
#print axioms VasiuICM.moduleCat_homology_finite_of_exact
