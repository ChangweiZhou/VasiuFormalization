import RequestProject.Vasiu.OrderedLaurentH0KernelFinite

/-! Honest injectivity of augmentation from one actual singleton chart.
Surjectivity, and hence the equivalence, is asserted only for N>1.
For N=1 the augmentation is injective but need not be surjective. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] {N : ℕ} (n : ℤ)

theorem orderedLaurentH0Augmentation_injective (hN : 0 < N) :
    Function.Injective (orderedLaurentH0Augmentation R N n) := by
  classical
  let i : Fin N := ⟨0,hN⟩
  let S : OrderedLaurentIndex N 1 := ⟨{i},by simp⟩
  intro s t h
  have hS : orderedLaurentDifferential R (fun T => (s T).val) S =
      orderedLaurentDifferential R (fun T => (t T).val) S :=
    congrArg (fun z : LinearMap.ker (orderedLaurentWeightDifferential R N 1 n) =>
      (z.val S).val) h
  have hface : (s (orderedLaurentFace S 0)).val = (t (orderedLaurentFace S 0)).val := by
    apply partialLaurentCoordinateRestriction_injective R
      (orderedLaurentCoordinateSet_face_subset S 0)
    simpa [orderedLaurentDifferential] using! hS
  funext T
  have hT : T = orderedLaurentFace S 0 := by
    apply Subtype.ext
    have ht : T.val = ∅ := Finset.card_eq_zero.mp T.property
    have hf : (orderedLaurentFace S 0).val = ∅ :=
      Finset.card_eq_zero.mp (orderedLaurentFace S 0).property
    exact ht.trans hf.symm
  subst T
  exact Subtype.ext hface

def orderedLaurentH0AugmentationEquiv (hN : 1 < N) :
    OrderedLaurentWeightTerm R N 0 n ≃ₗ[R]
      LinearMap.ker (orderedLaurentWeightDifferential R N 1 n) :=
  LinearEquiv.ofBijective (orderedLaurentH0Augmentation R N n)
    ⟨orderedLaurentH0Augmentation_injective R n (by omega),
      orderedLaurentH0Augmentation_surjective R hN n⟩

end VasiuICM
#print axioms VasiuICM.orderedLaurentH0Augmentation_injective
#print axioms VasiuICM.orderedLaurentH0AugmentationEquiv
