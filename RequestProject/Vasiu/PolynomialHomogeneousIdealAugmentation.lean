import RequestProject.Vasiu.PolynomialHomogeneousMatrixFinSyzygy
import RequestProject.Vasiu.PolynomialHomogeneousIdealIntegralCompatibility

/-! The original homogeneous ideal produces a finite, small-indexed
augmentation matrix with one target coordinate in shift zero. -/
noncomputable section
universe u
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra
variable (R : Type u) [CommRing R] (N m : ℕ)

def polynomialFiniteAugmentationMatrix
    (F : Fin m → MvPolynomial (Fin N) R) :
    (Fin m → MvPolynomial (Fin N) R) →ₗ[MvPolynomial (Fin N) R]
      (Unit → MvPolynomial (Fin N) R) :=
  LinearMap.pi (fun _ => Fintype.linearCombination (MvPolynomial (Fin N) R) F)

@[simp] theorem polynomialFiniteAugmentationMatrix_apply
    (F : Fin m → MvPolynomial (Fin N) R)
    (x : Fin m → MvPolynomial (Fin N) R) (j : Unit) :
    polynomialFiniteAugmentationMatrix R N m F x j =
      Fintype.linearCombination (MvPolynomial (Fin N) R) F x := rfl

theorem polynomialFiniteAugmentationMatrix_homogeneous
    (d : Fin m → ℤ) (F : Fin m → MvPolynomial (Fin N) R)
    (hF : ∀ j, F j ∈ polynomialIntegralPiece (Fin N) R (d j))
    (n : ℤ) (x : Fin m → MvPolynomial (Fin N) R)
    (hx : x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n) :
    polynomialFiniteAugmentationMatrix R N m F x ∈
      shiftedFreePiece (polynomialIntegralPiece (Fin N) R) (fun _ : Unit => 0) n := by
  letI : SetLike.GradedSMul (polynomialIntegralPiece (Fin N) R)
      (polynomialIntegralPiece (Fin N) R) := by
    constructor
    intro i j ai bj ha hb
    exact SetLike.GradedMul.mul_mem ha hb
  intro j
  simpa only [sub_zero,polynomialFiniteAugmentationMatrix_apply] using!
    shiftedFreeGeneratingMap_homogeneous (polynomialIntegralPiece (Fin N) R)
      (polynomialIntegralPiece (Fin N) R) d F hF n x hx

variable [IsNoetherianRing R]
theorem polynomialHomogeneousIdeal_exists_fin_augmentation
    (I : Ideal (MvPolynomial (Fin N) R))
    (hI : Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin N) R) I) :
    ∃ (m : ℕ) (d : Fin m → ℤ) (F : Fin m → MvPolynomial (Fin N) R),
      (∀ j, F j ∈ polynomialIntegralPiece (Fin N) R (d j)) ∧
      Submodule.span (MvPolynomial (Fin N) R) (Set.range F) = I ∧
      LinearMap.range (Fintype.linearCombination (MvPolynomial (Fin N) R) F) = I ∧
      (∀ n x, x ∈ shiftedFreePiece (polynomialIntegralPiece (Fin N) R) d n →
        polynomialFiniteAugmentationMatrix R N m F x ∈
          shiftedFreePiece (polynomialIntegralPiece (Fin N) R) (fun _ : Unit => 0) n) := by
  classical
  obtain ⟨s,hs,hsh⟩ := homogeneousSubmodule_exists_finset_generators
    (polynomialIntegralPiece (Fin N) R) I
    (polynomial_homogeneousIdeal_integral_compatibility (Fin N) R I hI)
    (IsNoetherian.noetherian I)
  choose a ha using (fun j : s => hsh j.val j.property)
  let E := Fintype.equivFin s
  let F : Fin (Fintype.card s) → MvPolynomial (Fin N) R := fun j => (E.symm j).val
  let d : Fin (Fintype.card s) → ℤ := fun j => a (E.symm j)
  have hF : ∀ j, F j ∈ polynomialIntegralPiece (Fin N) R (d j) :=
    fun j => ha (E.symm j)
  have hr : Set.range F = (s : Set (MvPolynomial (Fin N) R)) := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact (E.symm j).property
    · intro hx
      refine ⟨E ⟨x,hx⟩,?_⟩
      change (E.symm (E ⟨x,hx⟩)).val = x
      rw [E.symm_apply_apply]
  have hspan : Submodule.span (MvPolynomial (Fin N) R) (Set.range F) = I := by
    rw [hr]
    exact hs
  refine ⟨Fintype.card s,d,F,hF,hspan,?_,?_⟩
  · rw [Fintype.range_linearCombination]
    exact hspan
  · exact polynomialFiniteAugmentationMatrix_homogeneous R N _ d F hF

end VasiuICM
#print axioms VasiuICM.polynomialHomogeneousIdeal_exists_fin_augmentation
