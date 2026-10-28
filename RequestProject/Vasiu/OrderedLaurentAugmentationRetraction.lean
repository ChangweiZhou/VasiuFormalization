import RequestProject.Vasiu.OrderedLaurentWeightInsertionHomotopy
import RequestProject.Vasiu.ProjectiveFormalFreeH0Augmentation

/-! For N>1 the ACTUAL linear insertion retracts the polynomial augmentation.
This uses its proved injectivity and the augmented contraction identity, not
a claim that native H0 vanishes. N=1 is deliberately excluded. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ) (n : ℤ)

theorem orderedLaurentWeightAugmentation_injective (hN : 0 < N) :
    Function.Injective (orderedLaurentWeightDifferential R N 0 n) := by
  intro a b hab
  apply orderedLaurentH0Augmentation_injective R n hN
  apply Subtype.ext
  exact hab

theorem orderedLaurentWeightInsertion_augmentation_retraction (hN : 1 < N) :
    (orderedLaurentWeightInsertion R N 0 n).comp
      (orderedLaurentWeightDifferential R N 0 n) = LinearMap.id := by
  apply LinearMap.ext
  intro a
  apply orderedLaurentWeightAugmentation_injective R N n (by omega)
  have h := LinearMap.congr_fun (orderedLaurentWeightInsertion_homotopy R N 0 hN n)
    (orderedLaurentWeightDifferential R N 0 n a)
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    orderedLaurentWeightDifferential_sq, map_zero, zero_add] using h

end VasiuICM
#print axioms VasiuICM.orderedLaurentWeightInsertion_augmentation_retraction
