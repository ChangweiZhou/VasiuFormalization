import RequestProject.Vasiu.OrderedLaurentWeightDifferentialLinear
import RequestProject.Vasiu.OrderedLaurentCocycleBoundary

/-! Finiteness of the ACTUAL fixed-weight ordered H0 kernel. For N>1 it is
a quotient of the produced finite augmentation term. N=1 is handled directly:
the next ordered term is empty and the sole Laurent weight term is finite. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R]

def orderedLaurentH0Augmentation (N : ℕ) (n : ℤ) :
    OrderedLaurentWeightTerm R N 0 n →ₗ[R]
      LinearMap.ker (orderedLaurentWeightDifferential R N 1 n) :=
  (orderedLaurentWeightDifferential R N 0 n).codRestrict
    (LinearMap.ker (orderedLaurentWeightDifferential R N 1 n))
    (fun s => orderedLaurentWeightDifferential_sq R N 0 n s)

theorem orderedLaurentH0Augmentation_surjective {N : ℕ} (hN : 1 < N) (n : ℤ) :
    Function.Surjective (orderedLaurentH0Augmentation R N n) := by
  intro z
  have hz : ∀ S, orderedLaurentDifferential R (fun T => (z.val T).val) S = 0 := by
    intro S
    exact congrArg (fun t : OrderedLaurentWeightTerm R N 2 n => (t S).val) z.property
  obtain ⟨b,hb,hw⟩ := exists_orderedLaurent_homogeneous_cocycle_boundary R
    (m := 0) hN (fun T => (z.val T).val) n (fun T => (z.val T).property) hz
  refine ⟨fun S => ⟨b S,hw S⟩,?_⟩
  apply Subtype.ext
  funext S
  apply Subtype.ext
  exact hb S

theorem orderedLaurentH0Kernel_finite_of_one_lt {N : ℕ} (hN : 1 < N) (n : ℤ) :
    Module.Finite R (LinearMap.ker (orderedLaurentWeightDifferential R N 1 n)) := by
  letI := orderedLaurentWeightTerm_zero_finite R N n
  exact Module.Finite.of_surjective (orderedLaurentH0Augmentation R N n)
    (orderedLaurentH0Augmentation_surjective R hN n)

theorem orderedLaurentH0Kernel_one_finite (n : ℤ) :
    Module.Finite R (LinearMap.ker (orderedLaurentWeightDifferential R 1 1 n)) := by
  have hd : orderedLaurentWeightDifferential R 1 1 n = 0 := by
    apply LinearMap.ext
    intro s
    funext S
    have hcard := Finset.card_le_univ S.val
    have hs := S.property
    change S.val.card = 2 at hs
    simp only [Fintype.card_fin] at hcard
    omega
  rw [hd,LinearMap.ker_zero]
  letI := orderedLaurentWeightTerm_oneVariable_finite R n
  infer_instance

theorem orderedLaurentH0Kernel_finite {N : ℕ} (hN : 0 < N) (n : ℤ) :
    Module.Finite R (LinearMap.ker (orderedLaurentWeightDifferential R N 1 n)) := by
  by_cases h : N = 1
  · subst N
    exact orderedLaurentH0Kernel_one_finite R n
  · exact orderedLaurentH0Kernel_finite_of_one_lt R (by omega) n

end VasiuICM
#print axioms VasiuICM.orderedLaurentH0Augmentation_surjective
#print axioms VasiuICM.orderedLaurentH0Kernel_finite
