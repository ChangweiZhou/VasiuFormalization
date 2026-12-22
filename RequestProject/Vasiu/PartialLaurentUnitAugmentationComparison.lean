import RequestProject.Vasiu.PolynomialHomogeneousIdealAugmentation
import RequestProject.Vasiu.PartialLaurentHomogeneousAugmentationRange

/-! The actual one-coordinate polynomial augmentation matrix localizes to
the previously constructed scalar augmentation, with the same R-action. -/
noncomputable section
universe u
namespace VasiuICM
variable (R : Type u) [CommRing R] (N : ℕ) (J : Finset (Fin N))

def partialLaurentUnitShiftedWeightEquiv (n : ℤ) :
    partialLaurentShiftedWeight N J R (fun _ : Unit => 0) n ≃ₗ[R]
      partialLaurentWeightComponent N J R n where
  toFun x := ⟨x.val (),by simpa only [sub_zero] using! x.property ()⟩
  invFun x := ⟨fun _ => x.val,by intro j; simpa only [sub_zero] using! x.property⟩
  left_inv x := by apply Subtype.ext; funext j; cases j; rfl
  right_inv x := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem partialLaurentUnitAugmentationMatrix_apply (m : ℕ)
    (F : Fin m → MvPolynomial (Fin N) R)
    (x : Fin m → PartialLaurentRing N J R) :
    finiteMatrixCoefficientMap (MvPolynomial (Fin N) R) (PartialLaurentRing N J R)
      (polynomialFiniteAugmentationMatrix R N m F) x () =
      partialLaurentHomogeneousAugmentation N J R F x := by
  classical
  rw [finiteMatrixCoefficientMap_apply]
  change (∑ j, x j * algebraMap (MvPolynomial (Fin N) R) (PartialLaurentRing N J R)
    (Fintype.linearCombination (MvPolynomial (Fin N) R) F
      (Pi.basisFun (MvPolynomial (Fin N) R) (Fin m) j))) = _
  simp only [Pi.basisFun_apply,Fintype.linearCombination_apply_single,one_smul]
  rfl

theorem partialLaurentUnitAugmentationDegree_comparison (m : ℕ)
    (d : Fin m → ℤ) (F : Fin m → MvPolynomial (Fin N) R)
    (hF : ∀ j, F j ∈ polynomialIntegralPiece (Fin N) R (d j)) (n : ℤ) :
    (partialLaurentUnitShiftedWeightEquiv R N J n).toLinearMap.comp
      (partialLaurentShiftedMatrixDegreeMap N J R d (fun _ : Unit => 0)
        (polynomialFiniteAugmentationMatrix R N m F)
        (polynomialFiniteAugmentationMatrix_homogeneous R N m d F hF) n) =
      partialLaurentAugmentationDegreeMap N J R d F hF n := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact partialLaurentUnitAugmentationMatrix_apply R N J m F x.val

end VasiuICM
#print axioms VasiuICM.partialLaurentUnitAugmentationDegree_comparison
