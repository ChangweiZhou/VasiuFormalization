import RequestProject.Vasiu.OrderedLaurentWeightCochainComplex
import RequestProject.Vasiu.ModuleCatConcreteHomologyFinite
import RequestProject.Vasiu.OrderedLaurentH0KernelFinite
import RequestProject.Vasiu.OrderedLaurentTopQuotientFinite
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! Native homology of the actual ordered Laurent cochain complex is finite.
Degree zero, the top degree, and the empty terms are treated separately. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] {N : ℕ} (n : ℤ)

theorem orderedLaurentWeightHomology_zero_finite (hN : 0 < N) :
    Module.Finite R ((orderedLaurentWeightCochainComplex R N n).homology 0) := by
  let K := orderedLaurentWeightCochainComplex R N n
  let S := K.sc' 0 0 1
  let e := K.homologyIsoSc' 0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)
  have hg : S.g.hom = orderedLaurentWeightDifferential R N 1 n := by
    exact congrArg ModuleCat.Hom.hom (orderedLaurentWeightCochainComplex_d R N n 0)
  letI : Module.Finite R (LinearMap.ker S.g.hom) := by
    rw [hg]
    exact orderedLaurentH0Kernel_finite R hN n
  letI : Module.Finite R S.homology := moduleCat_homology_finite_of_kernel S
  exact Module.Finite.of_surjective e.inv.hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

theorem orderedLaurentWeightHomology_succ_finite (q : ℕ) :
    Module.Finite R ((orderedLaurentWeightCochainComplex R N n).homology (q+1)) := by
  let K := orderedLaurentWeightCochainComplex R N n
  let S := K.sc' q (q+1) (q+2)
  let e := K.homologyIsoSc' q (q+1) (q+2)
    (CochainComplex.prev_nat_succ q) (CochainComplex.next ℕ (q+1))
  have hf : S.f.hom = orderedLaurentWeightDifferential R N (q+1) n := by
    exact congrArg ModuleCat.Hom.hom (orderedLaurentWeightCochainComplex_d R N n q)
  have hg : S.g.hom = orderedLaurentWeightDifferential R N (q+2) n := by
    exact congrArg ModuleCat.Hom.hom (orderedLaurentWeightCochainComplex_d R N n (q+1))
  have hfinite : Module.Finite R S.homology := by
    rcases lt_trichotomy (q+2) N with hlt | heq | hgt
    · apply moduleCat_homology_finite_of_exact S
      rw [ShortComplex.moduleCat_exact_iff_range_eq_ker,hf,hg]
      exact orderedLaurentWeightDifferential_range_eq_ker R hlt n
    · subst N
      have hgzero : S.g = 0 := by
        apply ModuleCat.hom_ext
        rw [hg]
        exact orderedLaurentWeightDifferential_top_zero R (q+2) n
      letI : Module.Finite R (S.X₂ ⧸ LinearMap.range S.f.hom) := by
        rw [hf]
        exact orderedLaurentTopQuotient_finite R (q+1) n
      exact moduleCat_homology_finite_of_cokernel S hgzero
    · letI : Subsingleton S.X₂ := ⟨fun x y => by
        have hx := orderedLaurentWeightTerm_eq_zero_of_lt R hgt n x
        have hy := orderedLaurentWeightTerm_eq_zero_of_lt R hgt n y
        exact hx.trans hy.symm⟩
      letI : Module.Finite R (LinearMap.ker S.g.hom) := inferInstance
      exact moduleCat_homology_finite_of_kernel S
  letI := hfinite
  exact Module.Finite.of_surjective e.inv.hom
    ((ModuleCat.epi_iff_surjective _).mp inferInstance)

theorem orderedLaurentWeightHomology_finite (hN : 0 < N) (q : ℕ) :
    Module.Finite R ((orderedLaurentWeightCochainComplex R N n).homology q) := by
  cases q with
  | zero => exact orderedLaurentWeightHomology_zero_finite R n hN
  | succ q => exact orderedLaurentWeightHomology_succ_finite R n q

end VasiuICM
#print axioms VasiuICM.orderedLaurentWeightHomology_zero_finite
#print axioms VasiuICM.orderedLaurentWeightHomology_succ_finite
#print axioms VasiuICM.orderedLaurentWeightHomology_finite
