import RequestProject.Vasiu.ProjectiveFormalFreeH0Augmentation
import RequestProject.Vasiu.OrderedLaurentWeightHomologyFinite
import Mathlib.LinearAlgebra.StdBasis

/-! Native H0 is free as well as finite. N=1 is handled by its zero outgoing
differential, NOT by augmentation surjectivity. The Laurent terms used here
are free but are not asserted to be finite. No canonical coefficient
naturality or completion comparison is inferred from freeness. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R]

theorem orderedLaurentWeightTerm_free (N m : ℕ) (n : ℤ) :
    Module.Free R (OrderedLaurentWeightTerm R N m n) := by
  letI (S : OrderedLaurentIndex N m) :
      Module.Free R (partialLaurentWeightComponent N (orderedLaurentCoordinateSet S) R n) :=
    Module.Free.of_equiv (partialLaurentWeightComponentEquiv N (orderedLaurentCoordinateSet S) R n).symm
  exact Module.Free.pi R _

def orderedLaurentNativeH0KernelEquiv (N : ℕ) (n : ℤ) :
    (orderedLaurentWeightCochainComplex R N n).homology 0 ≃ₗ[R]
      LinearMap.ker (orderedLaurentWeightDifferential R N 1 n) := by
  let K := orderedLaurentWeightCochainComplex R N n
  let S := K.sc' 0 0 1
  let e := K.homologyIsoSc' 0 0 1 CochainComplex.prev_nat_zero (CochainComplex.next ℕ 0)
  have hfzero : S.f = 0 := by
    exact K.shape 0 0 (by simp)
  have hg : S.g.hom = orderedLaurentWeightDifferential R N 1 n := by
    exact congrArg ModuleCat.Hom.hom (orderedLaurentWeightCochainComplex_d R N n 0)
  have e' : K.homology 0 ≃ₗ[R] LinearMap.ker S.g.hom :=
    (e ≪≫ (S.asIsoHomologyπ hfzero).symm ≪≫ S.moduleCatCyclesIso).toLinearEquiv
  simpa only [hg] using! e'

theorem orderedLaurentNativeH0_free {N : ℕ} (hN : 0 < N) (n : ℤ) :
    Module.Free R ((orderedLaurentWeightCochainComplex R N n).homology 0) := by
  have hker : Module.Free R (LinearMap.ker (orderedLaurentWeightDifferential R N 1 n)) := by
    by_cases h : N = 1
    · subst N
      have hd : orderedLaurentWeightDifferential R 1 1 n = 0 :=
        orderedLaurentWeightDifferential_top_zero R 1 n
      rw [hd,LinearMap.ker_zero]
      letI := orderedLaurentWeightTerm_free R 1 1 n
      exact Module.Free.of_equiv (Submodule.topEquiv).symm
    · letI := orderedLaurentWeightTerm_free R N 0 n
      exact Module.Free.of_equiv (orderedLaurentH0AugmentationEquiv R n (by omega))
  letI := hker
  exact Module.Free.of_equiv (orderedLaurentNativeH0KernelEquiv R N n).symm

theorem orderedLaurentNativeH0_finite_free {N : ℕ} (hN : 0 < N) (n : ℤ) :
    Module.Finite R ((orderedLaurentWeightCochainComplex R N n).homology 0) ∧
      Module.Free R ((orderedLaurentWeightCochainComplex R N n).homology 0) :=
  ⟨orderedLaurentWeightHomology_zero_finite R n hN,orderedLaurentNativeH0_free R hN n⟩

end VasiuICM
#print axioms VasiuICM.orderedLaurentNativeH0KernelEquiv
#print axioms VasiuICM.orderedLaurentNativeH0_finite_free
